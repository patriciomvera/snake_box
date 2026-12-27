import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s30710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855446045267516456984) (lf 57349) (lf 57349)) (node (lf 34637904994319) (lf 1062947929356861476) (lf 34637904994319) (lf 34637904994319)) (node (lf 14967070931) (lf 1062946276330831886) (lf 14967070931) (lf 14967070931)) (node (lf 141304224768221) (lf 8707800041680603316260) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 29139004497941) (lf 8855301933377975222302) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564839) (lf 129750358917208) (lf 1564839) (lf 1564839)) (node (lf 1013431976714698912) (lf 765693306419363860) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162371) (lf 9445579739234849751088) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 9150485886046581620800) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575611) (lf 8191075019440519381000) (lf 12953575611) (lf 12953575611)) (node (lf 1639378441600868452) (lf 7305676349792728727578) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3178813) (lf 1071965570348023878) (lf 3178813) (lf 3178813))) (node (node (lf 55528088969251) (lf 135799618306062) (lf 55528088969251) (lf 55528088969251)) (node (lf 16040730831) (lf 9445795890026731372552) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 792721501253402656) (lf 2056439) (lf 2056439)) (lf 711652306021744664))) (node (node (node (lf 4764803079) (lf 783718697226534940) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446953) (lf 936847140595564592) (lf 62126769446953) (lf 62126769446953)) (node (lf 1826911) (lf 1153030364848504846) (lf 1826911) (lf 1826911)) (node (lf 70927023726687) (lf 9445804912619148918820) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 5838659603) (lf 9371783751342576058408) (lf 5838659603) (lf 5838659603)) (node (lf 16711622837) (lf 666607512983814152) (lf 16711622837) (lf 16711622837)) (node (lf 15369789605) (lf 846758099712180244) (lf 15369789605) (lf 15369789605)) (node (lf 3293455) (lf 1062946276331159600) (lf 3293455) (lf 3293455))) (node (node (lf 52229017165839) (lf 9150548940839411433544) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197744817) (lf 765686709349597192) (lf 141300197744817) (lf 141300197744817)) (node (lf 1648386740300070958) (lf 7305757414586021543962) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3244369) (lf 9445723872015111913552) (lf 3244369) (lf 3244369))) (node (node (lf 11745419427) (lf 122057803939854) (lf 11745419427) (lf 11745419427)) (node (lf 14295916691) (lf 738675003700232206) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 8117504229121800667168) (lf 7852564533) (lf 7852564533)) (lf 6641539518842936737816))) (node (node (node (lf 9740205152083657170950) (lf 864790088797028380) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1974449) (lf 936852084572684348) (lf 1974449) (lf 1974449)) (node (lf 9371954918371161129118) (lf 1062971565098647566) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841393) (lf 891806190613872682) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 48930482233365) (lf 9298023799943902789678) (lf 48930482233365) (lf 48930482233365)) (node (lf 9224227824150620029098) (lf 6051198663690790535176) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 131407143526599) (lf 8781587009179482718228) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178785) (lf 8707755018878469062716) (lf 3178785) (lf 3178785))) (node (node (lf 999903581552459926) (lf 9372081019704308629600) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1468220762355195910) (lf 7674692286165279014920) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 70926084202605) (lf 9445669799132769419290) (lf 70926084202605) (lf 70926084202605)) (node (lf 3408231) (lf 8707863122861712195676) (lf 3408231) (lf 3408231))) (node (node (lf 163831125229611) (lf 98416223518740) (lf 163831125229611) (lf 163831125229611)) (node (lf 103367511432038389123694614) (lf 990879885126008846) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089207) (lf 6494019616045590200356) (lf 2089207) (lf 2089207)) (lf 9150341748868272947224))) (node (node (node (lf 1712289) (lf 1080981565829988380) (lf 1712289) (lf 1712289)) (node (lf 103916265447573) (lf 1112519963132674118) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332555735073) (lf 8191075026037589147668) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304359002305) (lf 8191345254109859774506) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 828746454143238280) (lf 8265042163909842763828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11658900736126696767516) (lf 6936669400828223897608) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1117024664420122824) (lf 7305631313796454940698) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3326251) (lf 8781641074365243818044) (lf 3326251) (lf 3326251))) (node (node (lf 15100813471) (lf 806241099449761800) (lf 15100813471) (lf 15100813471)) (node (lf 1646791) (lf 8707800026287440527368) (lf 1646791) (lf 1646791)) (node (lf 16175194289) (lf 7674584212968361459744) (lf 16175194289) (lf 16175194289)) (lf 3375481)) (node (node (lf 15906250917) (lf 936847139521822752) (lf 15906250917) (lf 15906250917)) (node (lf 66526426882073) (lf 792726996127137806) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 7305757420083579682852) (lf 16980598971) (lf 16980598971)) (lf 9297996766251510611992)))) (node (node (node (node (lf 286727) (lf 9150666008041444212760) (lf 286727) (lf 286727)) (node (lf 131404458762415) (lf 806241101731463210) (lf 131404458762415) (lf 131404458762415)) (node (lf 16846119067) (lf 936852081955274766) (lf 16846119067) (lf 16846119067)) (node (lf 141304224653533) (lf 999889283538681892) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980840616371656237074) (lf 8855446048566051340318) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 2023591) (lf 1062970470351863900) (lf 2023591) (lf 2023591)) (node (lf 6913024035) (lf 8781415872393642328084) (lf 6913024035) (lf 6913024035)) (node (lf 3318163) (lf 8191246178216592326704) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069845) (lf 9150593972437638709312) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 6272631650169745866760) (lf 12819325103) (lf 12819325103)) (node (lf 16980484331) (lf 8191120065332397817882) (lf 16980484331) (lf 16980484331)) (node (lf 3350935) (lf 9445723866517553774662) (lf 3350935) (lf 3350935))) (node (node (lf 10773348921001831055364) (lf 98417699536910) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071978771065200838) (lf 738671705165299726) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 2056419) (lf 8781442900588476366880) (lf 2056419) (lf 2056419)) (lf 837753097467166744))) (node (node (node (lf 10134560903) (lf 1008898681950502940) (lf 10134560903) (lf 10134560903)) (node (lf 1369155863667154990) (lf 990890336124108848) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1576329145255452702) (lf 1062963868517138446) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141304358887647) (lf 792726998811541546) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10268893319) (lf 7896107275837910876200) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 765686706262360072) (lf 12416524441) (lf 12416524441)) (node (lf 1941733) (lf 8781496937186935144468) (lf 1941733) (lf 1941733)) (node (lf 3195157) (lf 8707854091473201627184) (lf 3195157) (lf 3195157))) (node (node (lf 52228882882575) (lf 9298167929425630068808) (lf 52228882882575) (lf 52228882882575)) (node (lf 141300197630113) (lf 8781415865796572561416) (lf 141300197630113) (lf 141300197630113)) (node (lf 140203907735759) (lf 8707709964190497603610) (lf 140203907735759) (lf 140203907735759)) (node (lf 3178841) (lf 8781713142954398154832) (lf 3178841) (lf 3178841))) (node (node (lf 26940786647049) (lf 130853897093134) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 936833390257324046) (lf 1744981) (lf 1744981)) (node (lf 16712114357) (lf 9445669802431304302624) (lf 16712114357) (lf 16712114357)) (lf 7895918115857467949080))) (node (node (node (lf 11342651529) (lf 1080962874132037660) (lf 11342651529) (lf 11342651529)) (node (lf 417827) (lf 999902483382517820) (lf 417827) (lf 417827)) (node (lf 53332690051161) (lf 1153051255569743886) (lf 53332690051161) (lf 53332690051161)) (node (lf 70927023808577) (lf 8781541985277836836906) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 48930482233353) (lf 8855401021365870575662) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738222026805) (lf 7305577260705321746440) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711999717) (lf 1071938082557329428) (lf 16711999717) (lf 16711999717)) (node (lf 3293473) (lf 8117504244514963456060) (lf 3293473) (lf 3293473))) (node (node (lf 53328528793629) (lf 9372081032898448162936) (lf 53328528793629) (lf 53328528793629)) (node (lf 963883583378350214) (lf 8707709954294892953608) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 70926084202545) (lf 1071941381092212762) (lf 70926084202545) (lf 70926084202545)) (node (lf 3178861) (lf 9445795936206219739228) (lf 3178861) (lf 3178861))) (node (node (lf 12550758563) (lf 1112477079225761818) (lf 12550758563) (lf 12550758563)) (node (lf 1108007568553951430) (lf 1153009474127265806) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259515448) (lf 8117333094534983532580) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 7379481339386699038744))) (node (node (node (lf 1812111379) (lf 6641584558137745408030) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 1112510068198965328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 70925010280481) (lf 6493992585651732906004) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304224751809) (lf 8707863095373921501226) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 32437673631771) (lf 8855401024664405458996) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 8117261021547782684680) (lf 12685107381) (lf 12685107381)) (node (lf 1117024664285675688) (lf 8707583863400931000346) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3260721) (lf 9445732868219250393148) (lf 3260721) (lf 3260721))) (node (node (lf 15101075617) (lf 1112497968739041288) (lf 15101075617) (lf 15101075617)) (node (lf 1712329) (lf 999873890375893000) (lf 1712329) (lf 1712329)) (node (lf 16175177937) (lf 8707601881097975398432) (lf 16175177937) (lf 16175177937)) (lf 3473785)) (node (node (lf 1548453) (lf 1112518861070893088) (lf 1548453) (lf 1548453)) (node (lf 66526963769417) (lf 93464394285070) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846250171) (lf 8191201135623248773156) (lf 16846250171) (lf 16846250171)) (lf 9298023787849274884120)))) (node (node (node (node (lf 1335431) (lf 783713199668314140) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651750) (lf 98417699913770) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12839492374438441811996) (lf 1062952873400696846) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104127525053) (lf 8191345250811324891172) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 117108257235091) (lf 9371729708147047514152) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543157) (lf 1153042462899437660) (lf 4362543157) (lf 4362543157)) (node (lf 15772475619) (lf 7674638249566820237332) (lf 15772475619) (lf 15772475619)) (node (lf 3227913) (lf 936845485422542896) (lf 3227913) (lf 3227913))) (node (node (lf 51131384602653) (lf 9298239982621621616704) (lf 51131384602653) (lf 51131384602653)) (node (lf 17114325167) (lf 7674584199774221926408) (lf 17114325167) (lf 17114325167)) (node (lf 1135039063399416036) (lf 7305703371390492999706) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227975) (lf 990906273405534288) (lf 3227975) (lf 3227975))) (node (node (lf 15369281699) (lf 108863664209934) (lf 15369281699) (lf 15369281699)) (node (lf 16174948559) (lf 936830091722391566) (lf 16174948559) (lf 16174948559)) (node (lf 1728691) (lf 8707709967489032486944) (lf 1728691) (lf 1728691)) (lf 963853888912588824))) (node (node (node (lf 13356032135) (lf 1144006672784883740) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783081) (lf 1062947930162167856) (lf 106114751783081) (lf 106114751783081)) (node (lf 140202833862871) (lf 122052099637262) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 8781442906086034505770) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671546503) (lf 9298167911833444024360) (lf 10671546503) (lf 10671546503)) (node (lf 33539064422427) (lf 936823494652575752) (lf 33539064422427) (lf 33539064422427)) (node (lf 16443547813) (lf 8191246162823429537812) (lf 16443547813) (lf 16443547813)) (node (lf 3162395) (lf 8781650074967428808752) (lf 3162395) (lf 3162395))) (node (node (lf 122608365609119) (lf 9150593984532266614870) (lf 122608365609119) (lf 122608365609119)) (node (lf 9445602264933327044768) (lf 7674638242969750470664) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203773452463) (lf 8117459189826991996954) (lf 140203773452463) (lf 140203773452463)) (node (lf 3195229) (lf 1062970465587003480) (lf 3195229) (lf 3195229))) (node (node (lf 11342749833) (lf 806234503185203220) (lf 11342749833) (lf 11342749833)) (node (lf 14295916693) (lf 1071941381091704846) (lf 14295916693) (lf 14295916693)) (node (lf 16443547861) (lf 1071944679627096096) (lf 16443547861) (lf 16443547861)) (lf 9297870665461944008728))) (node (node (node (lf 148436083138566) (lf 1135009369000722460) (lf 148436083138566) (lf 148436083138566)) (node (lf 1466515) (lf 1071960077420576828) (lf 1466515) (lf 1466515)) (node (lf 70925010329689) (lf 6493947549655459119124) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926889590881) (lf 8707800044979138199594) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88520954929289) (lf 7379535397975390371892) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570860085) (lf 8191020976244990836744) (lf 68723570860085) (lf 68723570860085)) (node (lf 16712081637) (lf 8707863083279293595668) (lf 16712081637) (lf 16712081637)) (node (lf 3227941) (lf 9445669817824467091516) (lf 3227941) (lf 3227941))) (node (node (lf 10625756950164884652056) (lf 1112470480947937288) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1646665) (lf 8117459179931387346952) (lf 1646665) (lf 1646665)) (node (lf 62129722499121) (lf 8781641055673546145818) (lf 62129722499121) (lf 62129722499121)) (lf 3211631)) (node (node (lf 1450155) (lf 1112485875318915098) (lf 1450155) (lf 1450155)) (node (lf 9076798001593970114710) (lf 891802890870751246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 6936768495413189017636) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 7084360455804573614104))) (node (node (node (lf 14161191059) (lf 9150341752166807830558) (lf 14161191059) (lf 14161191059)) (node (lf 1515699) (lf 1112518864292118608) (lf 1515699) (lf 1515699)) (node (lf 123710025212065) (lf 738671708655091732) (lf 123710025212065) (lf 123710025212065)) (node (lf 141303956119745) (lf 9445795908718429044778) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1270046982769180699) (lf 9298239976024551850036) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 139101174472885) (lf 6051252706886319079432) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906726059) (lf 6936714446720102334490) (lf 15906726059) (lf 15906726059)) (node (lf 3522869) (lf 936857580050448454) (lf 3522869) (lf 3522869))) (node (node (lf 2885984291) (lf 135798813556744) (lf 2885984291) (lf 2885984291)) (node (lf 1925327) (lf 8191345235418162102280) (lf 1925327) (lf 1925327)) (node (lf 9445818464107209818288) (lf 7305676353091263610912) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3219847)) (node (node (lf 1062952877965000868) (lf 806241101328810020) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 103971162662587912732344344) (lf 1071950177184858126) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 68727732019261) (lf 891802892078989348) (lf 68727732019261) (lf 68727732019261)) (lf 9150485864056349065240)))) (node (node (node (node (lf 2483101701) (lf 954849988058529820) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 1112519961253625898) (lf 1450033) (lf 1450033)) (node (lf 123160135155924) (lf 990900775847247886) (lf 123160135155924) (lf 123160135155924)) (node (lf 9445872513899808129212) (lf 8707863092075386617892) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 116558434312338) (lf 9297969753449839362088) (lf 116558434312338) (lf 116558434312338)) (node (lf 8120639529) (lf 1071986465699643500) (lf 8120639529) (lf 8120639529)) (node (lf 1876069) (lf 8707655917696434176020) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 8781587024572645507120) (lf 3162383) (lf 3162383))) (node (node (lf 18144022454287) (lf 9372081002112122585152) (lf 18144022454287) (lf 18144022454287)) (node (lf 70922862567473) (lf 6494019600652427411464) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826438291503) (lf 8191147086930162090010) (lf 69826438291503) (lf 69826438291503)) (node (lf 3457353) (lf 1153035862406791248) (lf 3457353) (lf 3457353))) (node (node (lf 3154452519) (lf 12013207566) (lf 3154452519) (lf 3154452519)) (node (lf 1080987069898670280) (lf 1062930883167813646) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8121131109) (lf 8117459193125526880288) (lf 8121131109) (lf 8121131109)) (lf 1116976278524887064))) (node (node (node (lf 9740061028098481635332) (lf 954858784151683100) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12953460905) (lf 1153019922709741616) (lf 12953460905) (lf 12953460905)) (node (lf 140202699612375) (lf 999920069864292366) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881518900173848766) (lf 8191201138921783656490) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1253401) (lf 8855247898978539700270) (lf 1253401) (lf 1253401)) (node (lf 138001394393243) (lf 1062924286097997832) (lf 138001394393243) (lf 138001394393243)) (node (lf 16040911075) (lf 936830092259754004) (lf 16040911075) (lf 16040911075)) (node (lf 3293467) (lf 7674737350748855124028) (lf 3293467) (lf 3293467))) (node (node (lf 999887088878043286) (lf 9298240000213807661152) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1736904) (lf 8707655911099364409352) (lf 1736904) (lf 1736904)) (node (lf 9372026984762365821102) (lf 8117504225823265783834) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3318163) (lf 1153043558988234840) (lf 3318163) (lf 3318163))) (node (node (lf 6789194545579406164104) (lf 846775146168942612) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16443416725) (lf 846764694902669326) (lf 16443416725) (lf 16443416725)) (node (lf 1040503) (lf 8707863089876363362336) (lf 1040503) (lf 1040503)) (lf 8264898033328603856920))) (node (node (node (lf 1319049) (lf 963880277192015900) (lf 1319049) (lf 1319049)) (node (lf 33538661720085) (lf 1112503470458011718) (lf 33538661720085) (lf 33538661720085)) (node (lf 70925010329633) (lf 8781343814799604269076) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926620958785) (lf 999892582073565226) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 101715631349897) (lf 7379562419573154644020) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311901) (lf 5903651732698609958920) (lf 68723839311901) (lf 68723839311901)) (node (lf 16711983273) (lf 9445804903823055896596) (lf 16711983273) (lf 16711983273)) (node (lf 3162411) (lf 1071960072789884988) (lf 3162411) (lf 3162411))) (node (node (lf 10805829785) (lf 1112477078017802248) (lf 10805829785) (lf 10805829785)) (node (lf 48933703852041) (lf 9445624753240890982408) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194349) (lf 8781713113267584204826) (lf 16175194349) (lf 16175194349)) (lf 3441009)) (node (node (lf 1548459) (lf 1112518860668239898) (lf 1548459) (lf 1548459)) (node (lf 66526963769431) (lf 999889283538255886) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523833403) (lf 8117360116132747804708) (lf 8523833403) (lf 8523833403)) (lf 8855247886883911794712))) (node (node (node (lf 7748434236364146507923) (lf 7379508364282998194206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023609) (lf 120952453791795) (lf 2023609) (lf 2023609)) (node (lf 141302345474257) (lf 8781388850795878055956) (lf 141302345474257) (lf 141302345474257)) (node (lf 9482770506747171569856) (lf 846773492874969136) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 119857371898002) (lf 9298167921729048674362) (lf 119857371898002) (lf 119857371898002)) (node (lf 8523358271) (lf 7305631303900850290696) (lf 8523358271) (lf 8523358271)) (node (lf 15772442795) (lf 8117306067439661121562) (lf 15772442795) (lf 15772442795)) (node (lf 3522871) (lf 8781587036667273412678) (lf 3522871) (lf 3522871))) (node (node (lf 15235113123) (lf 1112518859460280328) (lf 15235113123) (lf 15235113123)) (node (lf 893009) (lf 8707863076682223829000) (lf 893009) (lf 893009)) (node (lf 2056437) (lf 8781415878990712094752) (lf 2056437) (lf 2056437)) (lf 3359103)) (node (node (lf 26941189349391) (lf 936847139790258212) (lf 26941189349391) (lf 26941189349391)) (node (lf 14967087323) (lf 936845484885409806) (lf 14967087323) (lf 14967087323)) (node (lf 70926889361469) (lf 8781541981979301953572) (lf 70926889361469) (lf 70926889361469)) (lf 8855401009271242670104))))) (node (node (node (node (node (lf 155653) (lf 9150593950447406153752) (lf 155653) (lf 155653)) (node (lf 61027123601455) (lf 1112518861339328548) (lf 61027123601455) (lf 61027123601455)) (node (lf 16846151899) (lf 1071953475719790606) (lf 16846151899) (lf 16846151899)) (node (lf 139105067180253) (lf 8781587017975575740452) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46732801187861) (lf 7896107270340352737310) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564823) (lf 135805524607064) (lf 1564823) (lf 1564823)) (node (lf 1153045214564941984) (lf 8117333085738890510356) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 7674737344151785357360) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477275) (lf 8265105220901695832128) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953575599) (lf 8707583853505326350344) (lf 12953575599) (lf 12953575599)) (node (lf 16175177963) (lf 7674611231267590848538) (lf 16175177963) (lf 16175177963)) (node (lf 3195197) (lf 8191345269503022563398) (lf 3195197) (lf 3195197))) (node (node (lf 55528894308389) (lf 98417028366350) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966972615) (lf 9445804897225986129928) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 8117360113933724549152) (lf 2023651) (lf 2023651)) (lf 756688302966538264))) (node (node (node (lf 1543626759) (lf 810740295393411100) (lf 1543626759) (lf 1543626759)) (node (lf 1369129474381430824) (lf 1112503468981616688) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 69825498701911) (lf 114355115524110) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634616894) (lf 6936768498711723900970) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 5838725143) (lf 9150449844055423057960) (lf 5838725143) (lf 5838725143)) (node (lf 12953526441) (lf 693629111150690312) (lf 12953526441) (lf 12953526441)) (node (lf 15906676963) (lf 8117414150532183326740) (lf 15906676963) (lf 15906676963)) (node (lf 3326223) (lf 1071953475720118320) (lf 3326223) (lf 3326223))) (node (node (lf 17044242358287) (lf 9298122893429356281928) (lf 17044242358287) (lf 17044242358287)) (node (lf 141300197744801) (lf 8117333079141820743688) (lf 141300197744801) (lf 141300197744801)) (node (lf 140203907735787) (lf 7674692296060883664922) (lf 140203907735787) (lf 140203907735787)) (node (lf 3293521) (lf 8707863116264642429008) (lf 3293521) (lf 3293521))) (node (node (lf 15503515811) (lf 135804584968206) (lf 15503515811) (lf 15503515811)) (node (lf 14698602707) (lf 765696601867108366) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 8191291205416773091360) (lf 16980582645) (lf 16980582645)) (lf 6862900447727854010392))) (node (node (node (lf 9740205152083657170948) (lf 900818886352863260) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16174817457) (lf 1112503469786923068) (lf 16174817457) (lf 16174817457)) (node (lf 9371954918370892693662) (lf 1071978764487606286) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841345) (lf 8117459198623085019178) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 31337759285257) (lf 8265042160611307880494) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 6272559592575707807752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407143297191) (lf 9445669795834234535956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211553) (lf 8781541995173441486908) (lf 3211553) (lf 3211553))) (node (node (lf 1318945) (lf 9298276037806919712880) (lf 1318945) (lf 1318945)) (node (lf 1468229558448218118) (lf 846751502642413576) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 62129856946257) (lf 990876586591584282) (lf 62129856946257) (lf 62129856946257)) (node (lf 3424615) (lf 8781650099156684619868) (lf 3424615) (lf 3424615))) (node (node (lf 163831125205026) (lf 1062947928283119636) (lf 163831125205026) (lf 163831125205026)) (node (lf 122609976631495) (lf 999887084514967566) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 7305676355290286866468) (lf 2023655) (lf 2023655)) (lf 9297915701458217795608))) (node (node (node (lf 1712305) (lf 1080987063388209180) (lf 1712305) (lf 1712305)) (node (lf 101716973625493) (lf 114361222496336) (lf 101716973625493) (lf 101716973625493)) (node (lf 70925010313249) (lf 8707583860102396117012) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358969537) (lf 8707854088174666743850) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 828750302635278472) (lf 8855337974269622157364) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11658900736126696718364) (lf 7305604282303086018568) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1117024664420122792) (lf 7674566195271317061658) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3178801) (lf 9445723861019995635772) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454623) (lf 1112485874110955528) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512009) (lf 8781587002582412951560) (lf 13490512009) (lf 13490512009)) (node (lf 141303419363537) (lf 738678305724858400) (lf 141303419363537) (lf 141303419363537)) (lf 3408249)) (node (node (lf 1548465) (lf 1112503467907874848) (lf 1548465) (lf 1548465)) (node (lf 53332287332425) (lf 846770192460890126) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114816747) (lf 7674692301558441803812) (lf 17114816747) (lf 17114816747)) (lf 7379562404179991855128)))) (node (node (node (node (lf 286739) (lf 9298239960631389061144) (lf 286739) (lf 286739)) (node (lf 131403384971431) (lf 1112485876392656938) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675162) (lf 103359999082510) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224522429) (lf 1062939679261392932) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 83418980840614172431630340) (lf 7084333443002902364200) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2023575) (lf 1112518865097424988) (lf 2023575) (lf 2023575)) (node (lf 15504023779) (lf 9445498659048394145812) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 8707755012281399296048) (lf 3547567) (lf 3547567))) (node (node (lf 51131384569883) (lf 9298167925027583557696) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819325087) (lf 6493992579054663139336) (lf 12819325087) (lf 12819325087)) (node (lf 16175177957) (lf 8707628899397204787226) (lf 16175177957) (lf 16175177957)) (node (lf 3547567) (lf 8707863110767084290118) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927598900822020) (lf 98418102239246) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1712209) (lf 765693303332175886) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 9445525687243228184608) (lf 2056403) (lf 2056403)) (lf 864774695634042904))) (node (node (node (lf 11208302727) (lf 1080956277062172700) (lf 11208302727) (lf 11208302727)) (node (lf 1369155863667154984) (lf 1112510066051481648) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 12913288357932668993566) (lf 1071971067906097166) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 141304358887615) (lf 8117360119431282688042) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14429659287) (lf 8855337967672552390696) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 792708304429236232) (lf 16711622809) (lf 16711622809)) (node (lf 2007269) (lf 9445579723841686962196) (lf 2007269) (lf 2007269)) (node (lf 3227925) (lf 8781641067768174051376) (lf 3227925) (lf 3227925))) (node (node (lf 88521357615255) (lf 9150666034429723279432) (lf 88521357615255) (lf 88521357615255)) (node (lf 7121298999747529801888) (lf 9445498652451324379144) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203907735727) (lf 8781496940485470027802) (lf 140203907735727) (lf 140203907735727)) (node (lf 3211609) (lf 9445795929609149972560) (lf 3211609) (lf 3211609))) (node (node (lf 10920724719606218145828) (lf 140749501890574) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 51133264076821) (lf 84668301131790) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549861) (lf 990879885126467616) (lf 16980549861) (lf 16980549861)) (lf 8264852997332330070040))) (node (node (node (lf 13490135177) (lf 864793387331960860) (lf 13490135177) (lf 13490135177)) (node (lf 1482931) (lf 1112511166368432188) (lf 1482931) (lf 1482931)) (node (lf 53332690051153) (lf 1153052355081388046) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023743041) (lf 936842186887659562) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 48932092911641) (lf 8855446057362144362542) (lf 48932092911641) (lf 48932092911641)) (node (lf 35738222026781) (lf 7674512142180183867400) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504023753) (lf 8191345242015231868948) (lf 15504023753) (lf 15504023753)) (node (lf 3326241) (lf 8191291220809935880252) (lf 3326241) (lf 3326241))) (node (node (lf 35736342732825) (lf 98415417606152) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035941177416278150) (lf 8781496930589865377800) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856716849) (lf 1153006175592841242) (lf 62129856716849) (lf 62129856716849)) (node (lf 3195245) (lf 8781713150650979549278) (lf 3195245) (lf 3195245))) (node (node (lf 15772115115) (lf 806234503587856410) (lf 15772115115) (lf 15772115115)) (node (lf 1108007568553951382) (lf 765702099425329166) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872496543863466033208) (lf 8191120070829955956772) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 8264925054926368129048))) (node (node (node (lf 82814444134824463330082835) (lf 7084306415907579953182) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002839869819446395028) (lf 999913478498795600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 70925010214945) (lf 6936714443421567451156) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224686305) (lf 8781650071668893925418) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 32437539397651) (lf 8855446060660679245876) (lf 32437539397651) (lf 32437539397651)) (node (lf 139100906021045) (lf 8191047997842755108872) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040960235) (lf 8781370839695903424538) (lf 16040960235) (lf 16040960235)) (node (lf 3309873) (lf 8781713131959281877052) (lf 3309873) (lf 3309873))) (node (node (lf 1008911880453079192) (lf 936847137911209992) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14027399305) (lf 1062924286098604040) (lf 14027399305) (lf 14027399305)) (node (lf 17248952529) (lf 8781388857392947822624) (lf 17248952529) (lf 17248952529)) (lf 3506553)) (node (node (lf 15906349221) (lf 1071955128343183392) (lf 15906349221) (lf 15906349221)) (node (lf 53332287234073) (lf 990885382684229646) (lf 53332287234073) (lf 53332287234073)) (node (lf 16846119099) (lf 8707709969688055742500) (lf 16846119099) (lf 16846119099)) (lf 7896107267041817853976)))) (node (node (node (node (lf 1335443) (lf 810734797835190300) (lf 1335443) (lf 1335443)) (node (lf 1071953480082866342) (lf 1062947929759514666) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123709890978005) (lf 1071960072789655566) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445872513900345131228) (lf 8707854084876131860516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117110136283283) (lf 6862999535715749363752) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639541) (lf 1153057309057876060) (lf 8120639541) (lf 8120639541)) (node (lf 15504007331) (lf 792714904183635988) (lf 15504007331) (lf 15504007331)) (node (lf 3260681) (lf 8117504237917893689392) (lf 3260681) (lf 3260681))) (node (node (lf 51131384569877) (lf 9372026958916594040896) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114325151) (lf 738665111585325064) (lf 17114325151) (lf 17114325151)) (node (lf 1957999) (lf 7674638252865355120666) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 999913472794493008) (lf 3260743) (lf 3260743))) (node (node (lf 12148088997) (lf 135802974158862) (lf 12148088997) (lf 12148088997)) (node (lf 15101206729) (lf 81369766199310) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056518695862450) (lf 9445579730438756728864) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1008889885857382424))) (node (node (node (lf 891803995751907463) (lf 810743593928343580) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 11879702697) (lf 1112518862144634928) (lf 11879702697) (lf 11879702697)) (node (lf 123710025162911) (lf 129749620555790) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106334) (lf 7674692304856976687146) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14429708439) (lf 9150666016837537234984) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558541550665754) (lf 74772696383496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 8707754996888236507156) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 9445732861622180626480) (lf 3195163) (lf 3195163))) (node (node (lf 122606218076311) (lf 9298167937122211463254) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445602263833815416992) (lf 792708307113869320) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9372026984762366017742) (lf 8191246166121964421146) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3162463) (lf 1071977664975962200) (lf 3162463) (lf 3162463))) (node (node (lf 12416589993) (lf 1112479277846396948) (lf 12416589993) (lf 12416589993)) (node (lf 16443482325) (lf 738678302235164686) (lf 16443482325) (lf 16443482325)) (node (lf 16443547829) (lf 8191345248612301635616) (lf 16443547829) (lf 16443547829)) (lf 6420223625954293252120))) (node (node (node (lf 148437156880390) (lf 1008911876090232860) (lf 148437156880390) (lf 148437156880390)) (node (lf 1482805) (lf 1153024870713393212) (lf 1482805) (lf 1482805)) (node (lf 53332690018337) (lf 7674539170375017906196) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926889590849) (lf 8781587021274110623786) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88520954912905) (lf 7896044232040197341236) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570860061) (lf 8707529810309797806088) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175112393) (lf 8781650059574266019860) (lf 16175112393) (lf 16175112393)) (node (lf 3260709) (lf 990895278289256508) (lf 3260709) (lf 3260709))) (node (node (lf 10625756967207516225564) (lf 806229004821676040) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 48933703852103) (lf 8191246156226359771144) (lf 48933703852103) (lf 48933703852103)) (node (lf 70926083956785) (lf 9445723842328297963546) (lf 70926083956785) (lf 70926083956785)) (lf 3285391)) (node (node (lf 15906250923) (lf 846775146571595802) (lf 15906250923) (lf 15906250923)) (node (lf 53332287348821) (lf 936838887815544846) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056315) (lf 7305703376888051138596) (lf 2056315) (lf 2056315)) (lf 7379508360984463310872))) (node (node (node (lf 10403111059) (lf 7084333437505344225310) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 1071971072536854608) (lf 1564857) (lf 1564857)) (node (lf 141302345490641) (lf 8117306064141126238228) (lf 141302345490641) (lf 141302345490641)) (node (lf 141303419248833) (lf 9445804915917683802154) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1270046982634954770) (lf 8265006138411358617658) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 16980123837) (lf 6272613635771236352008) (lf 16980123837) (lf 16980123837)) (node (lf 16040943843) (lf 7305649328194964455450) (lf 16040943843) (lf 16040943843)) (node (lf 3408183) (lf 8117504250012521594950) (lf 3408183) (lf 3408183))) (node (node (lf 6644080675) (lf 990890333439754248) (lf 6644080675) (lf 6644080675)) (node (lf 1925339) (lf 8707854069482969071624) (lf 1925339) (lf 1925339)) (node (lf 811091) (lf 7674611234566125731872) (lf 811091) (lf 811091)) (lf 3391869)) (node (node (lf 1433647) (lf 1112485875990003748) (lf 1433647) (lf 1433647)) (node (lf 103972048137830297584173080) (lf 1153014971685486606) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 68727731888189) (lf 8117459195324550135844) (lf 68727731888189) (lf 68727731888189)) (lf 9298059816646293913624)))) (node (node (node (node (lf 2483200005) (lf 1008893184392282140) (lf 2483200005) (lf 2483200005)) (node (lf 35737416622121) (lf 846775148047990832) (lf 35737416622121) (lf 35737416622121)) (node (lf 138553499295962) (lf 999907975236206606) (lf 138553499295962) (lf 138553499295962)) (node (lf 9335178535360133824700) (lf 9445732855025110859812) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 954862087250813074) (lf 7084387486198430908456) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953526453) (lf 1112519965682810988) (lf 12953526453) (lf 12953526453)) (node (lf 1603345246266892386) (lf 8781442893991406600212) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3211535) (lf 9445669811227397324848) (lf 3211535) (lf 3211535))) (node (node (lf 52229017165851) (lf 8265105225299742343240) (lf 52229017165851) (lf 52229017165851)) (node (lf 70922862567457) (lf 6936741458422261956616) (lf 70922862567457) (lf 70922862567457)) (node (lf 1648386740367253606) (lf 8707655920994969059354) (lf 1648386740367253606) (lf 1648386740367253606)) (node (lf 3490121) (lf 8191345275000580702288) (lf 3490121) (lf 3490121))) (node (node (lf 11342766243) (lf 16576610318) (lf 11342766243) (lf 11342766243)) (node (lf 5839151123) (lf 1071938082556772366) (lf 5839151123) (lf 5839151123)) (node (lf 8121131061) (lf 8707755003485306273824) (lf 8121131061) (lf 8121131061)) (lf 1134990677302804504))) (node (node (node (lf 9740205143286557491204) (lf 1008901980485435420) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450153) (lf 1153057306105086000) (lf 1450153) (lf 1450153)) (node (lf 9371954918371161194702) (lf 1062970465587003406) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9408965512754617893054) (lf 8707709972986590625834) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13745439023113) (lf 7379562416274619760686) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 1071931485486956552) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007367) (lf 8117504222524730900500) (lf 15504007367) (lf 15504007367)) (node (lf 3326235) (lf 891816086218522684) (lf 3326235) (lf 3326235))) (node (node (lf 8191210140627843104918) (lf 9372026976508780085344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1867976) (lf 8781442887394336833544) (lf 1867976) (lf 1867976)) (node (lf 9372026984762097385646) (lf 8191291202118238208026) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3342687) (lf 1071986461069115480) (lf 3342687) (lf 3342687))) (node (node (lf 1400875) (lf 1112497969544347668) (lf 1400875) (lf 1400875)) (node (lf 1098999269653364884) (lf 891800691847462926) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974951) (lf 8781650066171335786528) (lf 974951) (lf 974951)) (lf 8412471985918548705304))) (node (node (node (lf 1450121) (lf 1080973869248479260) (lf 1450121) (lf 1450121)) (node (lf 93091568025198314593337380) (lf 1112511167039520838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555800657) (lf 6493974571253223391252) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304359002361) (lf 1062942977796276266) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6789122479188201341064) (lf 7896071253637961613364) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570810909) (lf 6051225685288554807304) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369576617) (lf 6051252716781923729434) (lf 15369576617) (lf 15369576617)) (node (lf 3195179) (lf 1153024867290513468) (lf 3195179) (lf 3195179))) (node (node (lf 106113677910169) (lf 806234502379896840) (lf 106113677910169) (lf 106113677910169)) (node (lf 1477224663142154248) (lf 936823495189987336) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 141303419363565) (lf 9445795899922336022554) (lf 141303419363565) (lf 141303419363565)) (lf 3457393)) (node (node (lf 15906349227) (lf 806234503990509600) (lf 15906349227) (lf 15906349227)) (node (lf 53332287348761) (lf 1062939679260966926) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114833147) (lf 8191147092427720228900) (lf 17114833147) (lf 17114833147)) (lf 7084387477402337886232))) (node (node (node (lf 1220629) (lf 7896017198347805163550) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 120954265763928) (lf 1564851) (lf 1564851)) (node (lf 123709890896033) (lf 9445471637450629873684) (lf 123709890896033) (lf 123709890896033)) (node (lf 9482770506746634698944) (lf 8117414165925346115632) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 119859250970779) (lf 7896107289032050409536) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228341791) (lf 7674566185375712411656) (lf 4228341791) (lf 4228341791)) (node (lf 16846250155) (lf 8707601877799440515098) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 9445669823322025230406) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 1071955126732570632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 893021) (lf 8781650052977196253192) (lf 893021) (lf 893021)) (node (lf 2007267) (lf 6936768493214165762080) (lf 2007267) (lf 2007267)) (lf 3383707)) (node (node (lf 61026184060971) (lf 1112503468176310308) (lf 61026184060971) (lf 61026184060971)) (node (lf 14832853203) (lf 96762929217550) (lf 14832853203) (lf 14832853203)) (node (lf 68726792364093) (lf 936838888352776228) (lf 68726792364093) (lf 68726792364093)) (lf 9150548914451132366872))))) (node (node (node (node (node (lf 286725) (lf 9298167903037351002136) (lf 286725) (lf 286725)) (node (lf 61026184060943) (lf 1071955128611618852) (lf 61026184060943) (lf 61026184060943)) (node (lf 14967070875) (lf 1153018270220419086) (lf 14967070875) (lf 14967070875)) (node (lf 139105067049149) (lf 9445669804630327558180) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 83417800140907063963435012) (lf 8855337962174994251806) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2023615) (lf 130853897093208) (lf 2023615) (lf 2023615)) (node (lf 1153045214564843680) (lf 8191120062033862934548) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3219847) (lf 891809489148756016) (lf 3219847) (lf 3219847))) (node (node (lf 51129505521691) (lf 9150548936441364922432) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953575583) (lf 8781370829800298774536) (lf 12953575583) (lf 12953575583)) (node (lf 139104127639781) (lf 765696604954247194) (lf 139104127639781) (lf 139104127639781)) (node (lf 3309885) (lf 8707854103567829532742) (lf 3309885) (lf 3309885))) (node (node (lf 10773132748219717271556) (lf 98417296834574) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16040714439) (lf 693635708220506126) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 8191147090228696973344) (lf 2023635) (lf 2023635)) (lf 783709901133414424))) (node (node (node (lf 2617368583) (lf 837761893560287260) (lf 2617368583) (lf 2617368583)) (node (lf 11216124835161333678120) (lf 98418102566960) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1576329145255452758) (lf 990906273405468686) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141304358985967) (lf 7305703380186586021930) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10268893331) (lf 9298023796645367906344) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 720650709317566472) (lf 12953526425) (lf 12953526425)) (node (lf 15369789605) (lf 8191201126827155750932) (lf 15369789605) (lf 15369789605)) (node (lf 3391763) (lf 1153018270220746800) (lf 3391763) (lf 3391763))) (node (node (lf 34636696870927) (lf 8855446071655795523656) (lf 34636696870927) (lf 34636696870927)) (node (lf 141300197728417) (lf 8191120055436793167880) (lf 141300197728417) (lf 141300197728417)) (node (lf 140203907735783) (lf 8117414153830718210074) (lf 140203907735783) (lf 140203907735783)) (node (lf 3342673) (lf 8781650092559614853200) (lf 3342673) (lf 3342673))) (node (node (lf 1384489) (lf 129754385448974) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 792718200033984526) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 8707800039481580060704) (lf 16712114405) (lf 16712114405)) (lf 7084261376612771282968))) (node (node (node (lf 10268778631) (lf 963869282075574300) (lf 10268778631) (lf 10268778631)) (node (lf 434227) (lf 990895284127760444) (lf 434227) (lf 434227)) (node (lf 9371950412022486253726) (lf 1153043558988234766) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808625) (lf 8191246174918057443370) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 48929945329673) (lf 8855337970971087274030) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224218816401005428890) (lf 6493920521460625080328) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076870067985174806694) (lf 990873288056700948) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244321) (lf 9445624781828193304636) (lf 3244321) (lf 3244321))) (node (node (lf 18144022470681) (lf 9372063014101892137072) (lf 18144022470681) (lf 18144022470681)) (node (lf 127008023060679) (lf 8117414143935113560072) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856946225) (lf 999883785980543002) (lf 62129856946225) (lf 62129856946225)) (node (lf 3457383) (lf 9445732885811436437596) (lf 3457383) (lf 3457383))) (node (node (lf 11745452195) (lf 1112518860265586708) (lf 11745452195) (lf 11745452195)) (node (lf 122609976631447) (lf 1062937480237678606) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 7674611236765148987428) (lf 2023639) (lf 2023639)) (lf 9371702677753190219800))) (node (node (node (lf 114361021759624) (lf 1135030259721961500) (lf 114361021759624) (lf 114361021759624)) (node (lf 6936804533563976614036) (lf 135803645395024) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 70925010280529) (lf 8781370836397368541204) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304358904001) (lf 8781641064469639168042) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 828750302635262088) (lf 9298059832039456702516) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953559227) (lf 7674539163777948139528) (lf 12953559227) (lf 12953559227)) (node (lf 1080990369708572840) (lf 720660608680460314) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3211569) (lf 8707863105269526151228) (lf 3211569) (lf 3211569))) (node (node (lf 12953329817) (lf 846775145363636232) (lf 12953329817) (lf 12953329817)) (node (lf 14027399367) (lf 9445669789237164769288) (lf 14027399367) (lf 14027399367)) (node (lf 141303419363505) (lf 8117306070738196004896) (lf 141303419363505) (lf 141303419363505)) (lf 3424633)) (node (node (lf 15906349233) (lf 990890335050367008) (lf 15906349233) (lf 15906349233)) (node (lf 48933972287513) (lf 891806189405683726) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114816731) (lf 846766895805202468) (lf 17114816731) (lf 17114816731)) (lf 8265006119719660945432)))) (node (node (node (node (lf 1161947396767268868) (lf 9372026936926361485336) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 131404458746027) (lf 936847140192911402) (lf 131404458746027) (lf 131404458746027)) (node (lf 1810525) (lf 990895278289027086) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 1071946878650351652) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 83418980840616371454885892) (lf 8264925063722461151272) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361316282518) (lf 1071977669606621276) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15772459235) (lf 6936768486617095995412) (lf 15772459235) (lf 15772459235)) (node (lf 3178761) (lf 8781541988576371720240) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477269) (lf 9371954901322555981888) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114325179) (lf 6936714436824497684488) (lf 17114325179) (lf 17114325179)) (node (lf 16980517101) (lf 8781415875692177211418) (lf 16980517101) (lf 16980517101)) (node (lf 3162439) (lf 8781713137456840015942) (lf 3162439) (lf 3162439))) (node (node (lf 10773348927599102173188) (lf 135801497583630) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1513271053890756680) (lf 792714901499052046) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056371) (lf 7674692299359418548256) (lf 2056371) (lf 2056371)) (lf 900803493189877784))) (node (node (node (lf 13355786375) (lf 1116985074618007580) (lf 13355786375) (lf 13355786375)) (node (lf 12953460911) (lf 999897535378866224) (lf 12953460911) (lf 12953460911)) (node (lf 123710025195735) (lf 1153035862406725646) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358756543) (lf 8191147095726255112234) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10671546515) (lf 8855401018067335692328) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 846751500762988552) (lf 1531963) (lf 1531963)) (node (lf 1876133) (lf 7674737328758622568468) (lf 1876133) (lf 1876133)) (node (lf 3277077) (lf 9445723854422925869104) (lf 3277077) (lf 3277077))) (node (node (lf 105014166282395) (lf 9372026963314640552008) (lf 105014166282395) (lf 105014166282395)) (node (lf 9445602264933595545776) (lf 6936768480020026228744) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507191861423) (lf 9445579727140221845530) (lf 132507191861423) (lf 132507191861423)) (node (lf 3227993) (lf 9445804936808404729936) (lf 3227993) (lf 3227993))) (node (node (lf 11879653543) (lf 140754065293326) (lf 11879653543) (lf 11879653543)) (node (lf 14832804051) (lf 990876586591076366) (lf 14832804051) (lf 14832804051)) (node (lf 16980549845) (lf 999887084515426336) (lf 16980549845) (lf 16980549845)) (lf 8855148807692109463576))) (node (node (node (lf 900812294652502150) (lf 900822184887795740) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1532083) (lf 1062952878165819452) (lf 1532083) (lf 1532083)) (node (lf 53332690051105) (lf 6051225691885624573972) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023611969) (lf 8117504234619358806058) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88520954929301) (lf 9150666020136072118318) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723839311931) (lf 666607517547266056) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504023721) (lf 8707854076080038838292) (lf 15504023721) (lf 15504023721)) (node (lf 3178789) (lf 8707800054874742849596) (lf 3178789) (lf 3178789))) (node (node (lf 53330676293661) (lf 135798812950536) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035945575462789254) (lf 9445579717244617195528) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 70926084186193) (lf 8191345245313766752282) (lf 70926084186193) (lf 70926084186193)) (node (lf 3342701) (lf 9445795937305731367006) (lf 3342701) (lf 3342701))) (node (node (lf 129205167022243) (lf 1112479278249050138) (lf 129205167022243) (lf 129205167022243)) (node (lf 1108003719927611542) (lf 792723697592205326) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249018101) (lf 8707628904894762926116) (lf 17249018101) (lf 17249018101)) (lf 8855220865286147522584))) (node (node (node (lf 10134659219) (lf 8264898036627138740254) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1112511167710609488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025212113) (lf 7305649324896429572116) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224686273) (lf 9445732858323645743146) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10404224882845128286226) (lf 9298167918430513791028) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16980091067) (lf 8707556831907562078216) (lf 16980091067) (lf 16980091067)) (node (lf 15906726115) (lf 6272631660065350516762) (lf 15906726115) (lf 15906726115)) (node (lf 3391797) (lf 9445795918614033694780) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 1112503466297262088) (lf 1335331) (lf 1335331)) (node (lf 1646729) (lf 1071931485487562760) (lf 1646729) (lf 1646729)) (node (lf 17248952497) (lf 9445471644047699640352) (lf 17248952497) (lf 17248952497)) (lf 3539321)) (node (node (lf 1941669) (lf 1112519960582537248) (lf 1941669) (lf 1941669)) (node (lf 66526963769369) (lf 999892582073188366) (lf 66526963769369) (lf 66526963769369)) (node (lf 9372081034554964132026) (lf 9445579732637779984420) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 8265042148516679974936)))) (node (node (node (node (lf 10872832134) (lf 837756396002066460) (lf 10872832134) (lf 10872832134)) (node (lf 1071961176731410602) (lf 1112518861741981738) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 139103053766869) (lf 1153024867290284046) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131196) (lf 8781641061171104284708) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 117110136316053) (lf 7084360464600666636328) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543145) (lf 1062971569863491678) (lf 4362543145) (lf 4362543145)) (node (lf 15772442787) (lf 8117360107336654782484) (lf 15772442787) (lf 15772442787)) (node (lf 3293449) (lf 8191291214212866113584) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020239958042) (lf 9298276011418640646208) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1581121) (lf 8117306057544056471560) (lf 1581121) (lf 1581121)) (node (lf 62129856897071) (lf 792718202718519322) (lf 62129856897071) (lf 62129856897071)) (node (lf 3342663) (lf 1062963868517204048) (lf 3342663) (lf 3342663))) (node (node (lf 15369412773) (lf 114361222430734) (lf 15369412773) (lf 15369412773)) (node (lf 16174948553) (lf 990873288056143886) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 7674737335355692335136) (lf 2007157) (lf 2007157)) (lf 1026904284635299864))) (node (node (node (lf 1122313) (lf 837765192095219740) (lf 1122313) (lf 1122313)) (node (lf 12953460911) (lf 1071955129416925232) (lf 12953460911) (lf 12953460911)) (node (lf 140202833862863) (lf 130849266401294) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881521099734106302) (lf 846770194340085802) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14429642887) (lf 9298275998224501112872) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124557991190806554) (lf 990866690986328072) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 13208400242012121219110) (lf 8781541973183208931348) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244315) (lf 8781713125362212110384) (lf 3244315) (lf 3244315))) (node (node (lf 122608365592731) (lf 9150666042126304673878) (lf 122608365592731) (lf 122608365592731)) (node (lf 15369674953) (lf 8117360100739585015816) (lf 15369674953) (lf 15369674953)) (node (lf 9372026984762366017710) (lf 8707755000186771390490) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3211615) (lf 1062971565098647640) (lf 3211615) (lf 3211615))) (node (node (lf 11879653513) (lf 806241100255068180) (lf 11879653513) (lf 11879653513)) (node (lf 14832803989) (lf 765699900402040846) (lf 14832803989) (lf 14832803989)) (node (lf 16443416757) (lf 8707854082677108604960) (lf 16443416757) (lf 16443416757)) (lf 7084306412609045069848))) (node (node (node (lf 148437157003279) (lf 1080969471201902620) (lf 148437157003279) (lf 148437157003279)) (node (lf 33538930286629) (lf 1153057306910392380) (lf 33538930286629) (lf 33538930286629)) (node (lf 70925010329681) (lf 8117261028144852451348) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889525313) (lf 9445669807928862441514) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 101715631349909) (lf 8264979113515059462196) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738221977629) (lf 8781316786604770230280) (lf 35738221977629) (lf 35738221977629)) (node (lf 16175112361) (lf 9445732846229017837588) (lf 16175112361) (lf 16175112361)) (node (lf 3309861) (lf 999902477678215228) (lf 3309861) (lf 3309861))) (node (node (lf 10625756967207516225560) (lf 1112473779482869768) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 44535120453641) (lf 8707754990291166740488) (lf 44535120453641) (lf 44535120453641)) (node (lf 13577380161132323242032) (lf 8707863086577828479002) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3309935)) (node (node (lf 12684976293) (lf 936847139119169562) (lf 12684976293) (lf 12684976293)) (node (lf 66526426882133) (lf 90165859352590) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523849851) (lf 7674638258362913259556) (lf 8523849851) (lf 8523849851)) (lf 7896017195049270280216))) (node (node (node (lf 14161207443) (lf 8264925058224903012382) (lf 14161207443) (lf 14161207443)) (node (lf 1515687) (lf 1112519963803762768) (lf 1515687) (lf 1515687)) (node (lf 123710025113761) (lf 8191093040436098662420) (lf 123710025113761) (lf 123710025113761)) (node (lf 9482770506747171700960) (lf 7305757426680649449520) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1270046982769172498) (lf 9298059835337991585850) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 16980091061) (lf 6493974564656153624584) (lf 16980091061) (lf 16980091061)) (node (lf 16846282987) (lf 7674584209669826576410) (lf 16846282987) (lf 16846282987)) (node (lf 3424567) (lf 8191291226307494019142) (lf 3424567) (lf 3424567))) (node (node (lf 11208532131) (lf 1112510063367127048) (lf 11208532131) (lf 11208532131)) (node (lf 15705260238) (lf 8781641045777941495816) (lf 15705260238) (lf 15705260238)) (node (lf 811059) (lf 8117333092335960277024) (lf 811059) (lf 811059)) (lf 3416479)) (node (node (lf 26941189349415) (lf 846775147242684452) (lf 26941189349415) (lf 26941189349415)) (node (lf 103972048106303450790821912) (lf 846773490995822606) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 70926889492573) (lf 8191246171619522560036) (lf 70926889492573) (lf 70926889492573)) (lf 8265096191712208519192)))) (node (node (node (node (lf 1105927) (lf 1080950779503951900) (lf 1105927) (lf 1105927)) (node (lf 62125695688745) (lf 1112492473865175088) (lf 62125695688745) (lf 62125695688745)) (node (lf 138553297944788) (lf 1062958370958917646) (lf 138553297944788) (lf 138553297944788)) (node (lf 9445872510601273245884) (lf 8781713118765142343716) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 116560313360530) (lf 8264979106917989695528) (lf 116560313360530) (lf 116560313360530)) (node (lf 12416622761) (lf 1153057310131617900) (lf 12416622761) (lf 12416622761)) (node (lf 15906676963) (lf 9445525680646158417940) (lf 15906676963) (lf 15906676963)) (node (lf 3244303) (lf 990888681219489840) (lf 3244303) (lf 3244303))) (node (node (lf 18144022421519) (lf 8412679177889687191624) (lf 18144022421519) (lf 18144022421519)) (node (lf 35737953509409) (lf 7305676339897124077576) (lf 35737953509409) (lf 35737953509409)) (node (lf 1648379043718676526) (lf 8781442897289941483546) (lf 1648379043718676526) (lf 1648379043718676526)) (node (lf 3178833) (lf 8707854109065387671632) (lf 3178833) (lf 3178833))) (node (node (lf 11745435815) (lf 120958292295694) (lf 11745435815) (lf 11745435815)) (node (lf 14430150867) (lf 1153002877057400846) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 8781541979780278698016) (lf 8389566517) (lf 8389566517)) (lf 6198817661073102192664))) (node (node (node (lf 9740205152082650513412) (lf 1080959575597105180) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1581233) (lf 936852081955274803) (lf 1581233) (lf 1581233)) (node (lf 8265145767599913156766) (lf 1071977664975962126) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2105473) (lf 9445579735936314867754) (lf 2105473) (lf 2105473))) (node (node (lf 18143619768329) (lf 8265006131814288850990) (lf 18143619768329) (lf 18143619768329)) (node (lf 138001260044443) (lf 1152996279987585032) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911047) (lf 8191291198819703324692) (lf 16040911047) (lf 16040911047)) (node (lf 3440925) (lf 8117459208518689669180) (lf 3440925) (lf 3440925))) (node (node (lf 999903581619609754) (lf 9298276029010826690656) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1867988) (lf 9445525674049088651272) (lf 1867988) (lf 1867988)) (node (lf 9372022478413690945710) (lf 8707800036183045177370) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3514795) (lf 1153051255569743960) (lf 3514795) (lf 3514795))) (node (node (lf 1342104577880973346) (lf 936847138716516372) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1761367) (lf 936836688792256526) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 8781713116566119088160) (lf 974935) (lf 974935)) (lf 8486258962213521129496))) (node (node (node (lf 1712265) (lf 1135017065582231580) (lf 1712265) (lf 1712265)) (node (lf 93091568025198314593337364) (lf 1062958375723958342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 70925010313305) (lf 7305631310497920057364) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304359002353) (lf 1071950177185234986) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 720660063086346376) (lf 8265006135112823734324) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11658630518499585720348) (lf 6272586614173472079880) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16712081577) (lf 6272613645666841002010) (lf 16712081577) (lf 16712081577)) (node (lf 3244331) (lf 8191345264005464424508) (lf 3244331) (lf 3244331))) (node (node (lf 123705863954585) (lf 806237800914829320) (lf 123705863954585) (lf 123705863954585)) (node (lf 1477229061188665352) (lf 8117504215927661133832) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 17248952559) (lf 9445804907121590779930) (lf 17248952559) (lf 17248952559)) (lf 3482023)) (node (node (lf 1941675) (lf 806241101060374560) (lf 1941675) (lf 1941675)) (node (lf 66526426882121) (lf 1071946878649925646) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599019) (lf 8707655926492527198244) (lf 16980599019) (lf 16980599019)) (lf 7379535382582227583000))) (node (node (node (lf 29138736029715) (lf 8855247890182446678046) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466535) (lf 129749620555827) (lf 1466535) (lf 1466535)) (node (lf 141302345474209) (lf 6494019607249497178132) (lf 141302345474209) (lf 141302345474209)) (node (lf 9482770504547611443392) (lf 8191201142220318539824) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 119859250946194) (lf 8265042170506912530496) (lf 119859250946194) (lf 119859250946194)) (node (lf 8523341883) (lf 720650713075810312) (lf 8523341883) (lf 8523341883)) (node (lf 9224444023324234498218) (lf 8781388854094412939290) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3391803) (lf 990900775847395398) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 1153019920025387016) (lf 1351717) (lf 1351717)) (node (lf 14027448519) (lf 9445732839631948070920) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 7305703374689027883040) (lf 2007251) (lf 2007251)) (lf 3408255)) (node (node (lf 26941189316623) (lf 98417297260580) (lf 26941189316623) (lf 26941189316623)) (node (lf 16846135515) (lf 990888681219162126) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658419772) (lf 8117504231320823922724) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 8412724187497681911832))))) (node (node (node (node (node (lf 155655) (lf 9371954879332323426328) (lf 155655) (lf 155655)) (node (lf 61026049810447) (lf 1153019921904435236) (lf 61026049810447) (lf 61026049810447)) (node (lf 14698569883) (lf 891816085010481166) (lf 14698569883) (lf 14698569883)) (node (lf 141304224719069) (lf 990882084149723172) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83418980732527781374738436) (lf 8265105202209998159902) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1368215) (lf 135805658841176) (lf 1368215) (lf 1368215)) (node (lf 1153045214430625952) (lf 8707628896098669903892) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3227907) (lf 8117459201921619902512) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025429) (lf 8855446067257749012544) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114341567) (lf 9445453616455050592264) (lf 17114341567) (lf 17114341567)) (node (lf 15906726117) (lf 8117333089037425393690) (lf 15906726117) (lf 15906726117)) (node (lf 3326269) (lf 8781641079862801956934) (lf 3326269) (lf 3326269))) (node (node (lf 10773348927599102173218) (lf 135800692178958) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 16040845519) (lf 720657306387382286) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 8707655924293503942688) (lf 2023603) (lf 2023603)) (lf 810731499300290584))) (node (node (node (lf 4764852231) (lf 864783491727163420) (lf 4764852231) (lf 4764852231)) (node (lf 1369155862660497448) (lf 135801497911344) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1576312652513853470) (lf 999913472794427406) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304358985951) (lf 7674638261661448142890) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10671562903) (lf 9371810772940340330536) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 738665108095483912) (lf 16711688377) (lf 16711688377)) (node (lf 16443613413) (lf 8707709960891962720276) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 8191345257408394657840) (lf 3178773) (lf 3178773))) (node (node (lf 52228882915343) (lf 9150593976835685220424) (lf 52228882915343) (lf 52228882915343)) (node (lf 141300197695649) (lf 8707628889501600137224) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507192058031) (lf 8191201130125690634266) (lf 132507192058031) (lf 132507192058031)) (node (lf 3424599) (lf 9445732879214366670928) (lf 3424599) (lf 3424599))) (node (node (lf 26940786663433) (lf 135805524606990) (lf 26940786663433) (lf 26940786663433)) (node (lf 981902380739747986) (lf 846761396367736846) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712114389) (lf 8781587015776552484896) (lf 16712114389) (lf 16712114389)) (lf 7822131139562495524888))) (node (node (node (lf 13490004103) (lf 1008905279020367900) (lf 13490004103) (lf 13490004103)) (node (lf 483379) (lf 1112510066856788028) (lf 483379) (lf 483379)) (node (lf 1843297) (lf 1071986461069115406) (lf 1843297) (lf 1843297)) (node (lf 70927023808609) (lf 8707755008982864412714) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 31338296188937) (lf 9371846805035894243374) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548349) (lf 6936642379230459625480) (lf 1548349) (lf 1548349)) (node (lf 16175128805) (lf 1062930883168370708) (lf 16175128805) (lf 16175128805)) (node (lf 3277089) (lf 936852082492309564) (lf 3277089) (lf 3277089))) (node (node (lf 35736342749213) (lf 9372081028500401651824) (lf 35736342749213) (lf 35736342749213)) (node (lf 1035945575865450695) (lf 8191201120230085984264) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 70926084202577) (lf 1062934181703254042) (lf 70926084202577) (lf 70926084202577)) (node (lf 3539303) (lf 8781713149551467921500) (lf 3539303) (lf 3539303))) (node (node (lf 12550791339) (lf 806232304564568090) (lf 12550791339) (lf 12550791339)) (node (lf 122609976533143) (lf 1071944679626637326) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 765702102512386084) (lf 2039929) (lf 2039929)) (lf 7084333434206809341976))) (node (node (node (lf 1204243) (lf 6420223629252828135454) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 990906279244038224) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287299617) (lf 6272631656766815633428) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304224751857) (lf 9445723851124390985770) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1269787) (lf 8265105214304626065460) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 693629115311538184) (lf 139101174472891) (lf 139101174472891)) (node (lf 1117024664419893416) (lf 8117288053041151606810) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3244337) (lf 8781650081564498575420) (lf 3244337) (lf 3244337))) (node (node (lf 15100813465) (lf 1112492471180820488) (lf 15100813465) (lf 15100813465)) (node (lf 13490512009) (lf 990866690986934280) (lf 13490512009) (lf 13490512009)) (node (lf 17248952557) (lf 8191093047033168429088) (lf 17248952557) (lf 17248952557)) (lf 3449251)) (node (node (lf 1941681) (lf 1062947929088426016) (lf 1941681) (lf 1941681)) (node (lf 66526426865689) (lf 936842186350477326) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114816699) (lf 8117414159328276348964) (lf 17114816699) (lf 17114816699)) (lf 8855301930079440338968)))) (node (node (node (node (lf 1204359) (lf 756691601501437980) (lf 1204359) (lf 1204359)) (node (lf 855780697969082534) (lf 1112503468578963498) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 68725987057693) (lf 999902477677985806) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 1153011673150980132) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 83418980840616371656237060) (lf 9297942731852075089960) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 1112519964609069148) (lf 1515577) (lf 1515577)) (node (lf 15369789603) (lf 7305703368091958116372) (lf 15369789603) (lf 15369789603)) (node (lf 3211529) (lf 9445624775231123537968) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521685) (lf 9150666030031676768320) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819226783) (lf 7305649318299359805448) (lf 12819226783) (lf 12819226783)) (node (lf 16980484325) (lf 6936768489915630878746) (lf 16980484325) (lf 16980484325)) (node (lf 3211591) (lf 9445795924111591833670) (lf 3211591) (lf 3211591))) (node (node (lf 12148056227) (lf 103366105989134) (lf 12148056227) (lf 12148056227)) (node (lf 15101206735) (lf 891794094777597966) (lf 15101206735) (lf 15101206735)) (node (lf 1859795) (lf 8191201133424225517600) (lf 1859795) (lf 1859795)) (lf 954846689523630104))) (node (node (node (lf 13355901063) (lf 1134999473395925020) (lf 13355901063) (lf 13355901063)) (node (lf 1450159) (lf 1112511165563125808) (lf 1450159) (lf 1450159)) (node (lf 140202833862875) (lf 120952453791758) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204578824415) (lf 8707655929791062081578) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14429642899) (lf 9150593959243499175976) (lf 14429642899) (lf 14429642899)) (node (lf 34638710399019) (lf 891787497707782152) (lf 34638710399019) (lf 34638710399019)) (node (lf 16443613413) (lf 8117459186528457113620) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 8707863098672456384560) (lf 3293461) (lf 3293461))) (node (node (lf 122606352326811) (lf 8855446079352376918102) (lf 122606352326811) (lf 122606352326811)) (node (lf 9445602264933595480224) (lf 7305703361494888349704) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140203773485287) (lf 7674737332057157451802) (lf 140203773485287) (lf 140203773485287)) (node (lf 3277145) (lf 999920069864292440) (lf 3277145) (lf 3277145))) (node (node (lf 11342766217) (lf 806232304161914900) (lf 11342766217) (lf 11342766217)) (node (lf 121510330785941) (lf 1062934181702746126) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 1062937480238137376) (lf 16980549813) (lf 16980549813)) (lf 9150296712871999160344))) (node (node (node (lf 1215997190170861574) (lf 1008908577555300380) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466531) (lf 1112518862949941308) (lf 1466531) (lf 1466531)) (node (lf 53332690018385) (lf 6272586620770541846548) (lf 53332690018385) (lf 53332690018385)) (node (lf 70926889590897) (lf 8191291210914331230250) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 84122774184073) (lf 9298239972726016966702) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064504349) (lf 8117233999950018412552) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711999689) (lf 8781641052375011262484) (lf 16711999689) (lf 16711999689)) (node (lf 3195173) (lf 8781587031169715273788) (lf 3195173) (lf 3195173))) (node (node (lf 10625612834976808796184) (lf 806225706286743560) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1035945575865442438) (lf 7674737322161552801800) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 70926084186161) (lf 8707854079378573721626) (lf 70926084186161) (lf 70926084186161)) (node (lf 3162479) (lf 9445804952201567518828) (lf 3162479) (lf 3162479))) (node (node (lf 1053944579064422562) (lf 806241100657721370) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1108007568553853078) (lf 846766893925957646) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249018041) (lf 8781415881189735350308) (lf 17249018041) (lf 17249018041)) (lf 9371729699350954491928))) (node (node (node (lf 10403094675) (lf 8855193846986918133790) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123072213014) (lf 1062963873282097232) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 141302345490653) (lf 7674584206371291693076) (lf 141302345490653) (lf 141302345490653)) (node (lf 141303956250817) (lf 8781713122063677227050) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1270031589472165906) (lf 9150666023434607001652) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12953559221) (lf 8781343808202534502408) (lf 12953559221) (lf 12953559221)) (node (lf 16846266603) (lf 6493992588950267789338) (lf 16846266603) (lf 16846266603)) (node (lf 3473717) (lf 9445804925813288452156) (lf 3473717) (lf 3473717))) (node (node (lf 2617548835) (lf 98415418212360) (lf 2617548835) (lf 2617548835)) (node (lf 1794255) (lf 1152996279988191240) (lf 1794255) (lf 1794255)) (node (lf 16174948529) (lf 6494019613846566944800) (lf 16174948529) (lf 16174948529)) (lf 3187075)) (node (node (lf 1941693) (lf 806237802793877540) (lf 1941693) (lf 1941693)) (node (lf 66526426767385) (lf 1062942977795899406) (lf 66526426767385) (lf 66526426767385)) (node (lf 2072701) (lf 7674737337554715590692) (lf 2072701) (lf 2072701)) (lf 8855337958876459368472)))) (node (node (node (node (lf 1409359877) (lf 864777994168942620) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176731410598) (lf 1071955129014272042) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 139103322218709) (lf 936857579513495566) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345000124) (lf 9445723847825856102436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 98966248267922) (lf 8264952085320225423400) (lf 98966248267922) (lf 98966248267922)) (node (lf 8120705081) (lf 1112518865231642718) (lf 8120705081) (lf 8120705081)) (node (lf 1053968771944571042) (lf 8191147083631627206676) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3326217) (lf 8707800048277673082928) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 9372062987713613070400) (lf 1302559) (lf 1302559)) (node (lf 35738221944865) (lf 8707601867903835865096) (lf 35738221944865) (lf 35738221944865)) (node (lf 69826572574767) (lf 8117360110635189665818) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424585) (lf 1071971067906162768) (lf 3424585) (lf 3424585))) (node (node (lf 1026919682362613922) (lf 135803645329422) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 16175079633) (lf 999880487445102606) (lf 16175079633) (lf 16175079633)) (node (lf 8389599349) (lf 891800693055733792) (lf 8389599349) (lf 8389599349)) (lf 1080947480969052184))) (node (node (node (lf 40134926082057) (lf 864786790262095900) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686383) (lf 1112519961656279088) (lf 16174686383) (lf 16174686383)) (node (lf 123710025097375) (lf 140746079010830) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445881521099733975230) (lf 8117414162626811232298) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7895918115861830975622) (lf 9372080988917983051816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916399583387) (lf 999873890375286792) (lf 103916399583387) (lf 103916399583387)) (node (lf 13208400238163494748198) (lf 9445624759837960749076) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3277083) (lf 9445795912016963928112) (lf 3277083) (lf 3277083))) (node (node (lf 855771900802187414) (lf 9150666047623862812768) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15302557896) (lf 8191147077034557440008) (lf 15302557896) (lf 15302557896)) (node (lf 8855513644349823500462) (lf 936833390794637338) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277151) (lf 1071978764487606360) (lf 3277151) (lf 3277151))) (node (node (lf 12416524425) (lf 1112485874916261908) (lf 12416524425) (lf 12416524425)) (node (lf 134705007206549) (lf 792721498568917006) (lf 134705007206549) (lf 134705007206549)) (node (lf 991351) (lf 8781641058972081029152) (lf 991351) (lf 991351)) (lf 7379454317788934766616))) (node (node (node (lf 1215997190170861574) (lf 1135012667535654940) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 31339638464533) (lf 936857586157355078) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332689952801) (lf 8707556838504631844884) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926621089857) (lf 990885382684606506) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 101715094446217) (lf 8855274923874838855732) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311925) (lf 9445399573259522048008) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711983305) (lf 8781713109969049321492) (lf 16711983305) (lf 16711983305)) (node (lf 3457321) (lf 1062952873400926268) (lf 3457321) (lf 3457321))) (node (node (lf 10625756967207516209176) (lf 806232303356608520) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 48933166964745) (lf 8781541966586139164680) (lf 48933166964745) (lf 48933166964745)) (node (lf 13577380161132323012656) (lf 8781650062872800903194) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3342703)) (node (node (lf 1400997) (lf 1062947928685772826) (lf 1400997) (lf 1400997)) (node (lf 53332287348809) (lf 990882084149297166) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389615675) (lf 792723700276658212) (lf 8389615675) (lf 8389615675)) (lf 8264952076524132401176))) (node (node (node (lf 14161240211) (lf 8855220868584682405918) (lf 14161240211) (lf 14161240211)) (node (lf 1515671) (lf 1153035865829670992) (lf 1515671) (lf 1515671)) (node (lf 141302345490593) (lf 8707601874500905631764) (lf 141302345490593) (lf 141302345490593)) (node (lf 9482770506747171700928) (lf 7674692308155511570480) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 102265185853586) (lf 8855446063959214129210) (lf 102265185853586) (lf 102265185853586)) (node (lf 1135012671898730676) (lf 6936696422425988169736) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16040943787) (lf 738675007189975066) (lf 16040943787) (lf 16040943787)) (node (lf 3473719) (lf 8707800060372300988486) (lf 3473719) (lf 3473719))) (node (node (lf 15235063971) (lf 1062947927477813256) (lf 15235063971) (lf 15235063971)) (node (lf 761937) (lf 9445723832432693313544) (lf 761937) (lf 761937)) (node (lf 2023669) (lf 8707628902695739670560) (lf 2023669) (lf 2023669)) (lf 3539325)) (node (node (lf 34637904994347) (lf 1112492473059868708) (lf 34637904994347) (lf 34637904994347)) (node (lf 103972048137830297449857048) (lf 891809487940616206) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 70926889492541) (lf 8707755005684329529380) (lf 70926889492541) (lf 70926889492541)) (lf 8265105198911463276568)))) (node (node (node (node (lf 1006706695) (lf 1116979577059786780) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446959) (lf 891811144321777712) (lf 62126769446959) (lf 62126769446959)) (node (lf 138553499295956) (lf 1071965570347876366) (lf 138553499295956) (lf 138553499295956)) (node (lf 2089087) (lf 9445795905419894161444) (lf 2089087) (lf 2089087))) (node (node (lf 116560313385109) (lf 9297996775047603634216) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416622745) (lf 1153052358504087662) (lf 12416622745) (lf 12416622745)) (node (lf 1876195) (lf 7674692292762348781588) (lf 1876195) (lf 1876195)) (node (lf 3260687) (lf 999895880608448560) (lf 3260687) (lf 3260687))) (node (node (lf 34636831121423) (lf 8855401035659521736776) (lf 34636831121423) (lf 34636831121423)) (node (lf 70922862469153) (lf 7674611221371986198536) (lf 70922862469153) (lf 70922862469153)) (node (lf 1648386740367253550) (lf 9445525683944693301274) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3211601) (lf 8781641085360360095824) (lf 3211601) (lf 3211601))) (node (node (lf 11342766215) (lf 135804450734094) (lf 11342766215) (lf 11342766215)) (node (lf 14698586323) (lf 720660604922314766) (lf 14698586323) (lf 14698586323)) (node (lf 7852564565) (lf 936836689329520672) (lf 7852564565) (lf 7852564565)) (lf 6420178589958019465240))) (node (node (node (lf 79791760605869319544422404) (lf 1116988373152940060) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16174817457) (lf 936852088599216188) (lf 16174817457) (lf 16174817457)) (node (lf 9371954918371161194654) (lf 1153042459476590606) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841401) (lf 7674737340853250474026) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 18143619751945) (lf 8855301942174068244526) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010609527555859234970) (lf 5682263782215928414216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15503777959) (lf 8707800032884510294036) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 8191246184813662093372) (lf 3490077) (lf 3490077))) (node (node (lf 999903581619609750) (lf 9372063005305799114848) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1630279) (lf 7305757404690416893960) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 8781587012478017601562) (lf 1974385) (lf 1974385)) (node (lf 3391845) (lf 1153052355081388120) (lf 3391845) (lf 3391845))) (node (node (lf 163830319898658) (lf 1112503467102568468) (lf 163830319898658) (lf 163830319898658)) (node (lf 52232775721031) (lf 87966836064270) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040055) (lf 9445795903220870905888) (lf 2040055) (lf 2040055)) (lf 8855193843688383250456))) (node (node (node (lf 1450145) (lf 1008923970718318620) (lf 1450145) (lf 1450145)) (node (lf 93091568007182266614972436) (lf 1112518863621029958) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332555800609) (lf 7674566191972782178324) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304359002337) (lf 1153014971685863466) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 828750302635278484) (lf 7896107282434980642868) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11658900736126696767540) (lf 6493947543058389352456) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16174882985) (lf 6493974574551758274586) (lf 16174882985) (lf 16174882985)) (node (lf 3309867) (lf 8707854098070271393852) (lf 3309867) (lf 3309867))) (node (node (lf 12953329823) (lf 1112482575576023048) (lf 12953329823) (lf 12953329823)) (node (lf 14027399367) (lf 8191291192222633558024) (lf 14027399367) (lf 14027399367)) (node (lf 16175194321) (lf 7305649331493499338784) (lf 16175194321) (lf 16175194321)) (lf 3252619)) (node (node (lf 1450149) (lf 846775146974248992) (lf 1450149) (lf 1450149)) (node (lf 48934106505241) (lf 1153011673150554126) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599003) (lf 8781442902787499622436) (lf 16980599003) (lf 16980599003)) (lf 8264979098121896673304))) (node (node (node (lf 29139004465171) (lf 8265006123018195828766) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466519) (lf 129754385449048) (lf 1466519) (lf 1466519)) (node (lf 1153045214564942032) (lf 7674611227969055965204) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9482761497348356702400) (lf 8707709976285125509168) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 981886983952621714) (lf 8855337980866691924032) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228243487) (lf 8117288043145546956808) (lf 4228243487) (lf 4228243487)) (node (lf 1941613) (lf 6494019610548032061466) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 1062958370959065158) (lf 3506491) (lf 3506491))) (node (node (lf 29139809902627) (lf 98416222961678) (lf 29139809902627) (lf 29139809902627)) (node (lf 14966989007) (lf 8781713103371979554824) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 7674638256163890004000) (lf 2007219) (lf 2007219)) (lf 3441023)) (node (node (lf 61026184060967) (lf 135800692604964) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832853147) (lf 999895880608120846) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658288700) (lf 8191291207615796346916) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8486511163792654336024))))))
set_option maxRecDepth 524288 in
private def p30710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17222e5c5b70b95188e2dc862284b7091412d425f848a097a39ec24d1ff91ce61c28fd48e130e1c7f546a58ece1a92383c7090e0d1b8638486e08d771c2435d46a38e121a8a006c77100191b3e3b886ce8e371cf438d46bf8e7a1afa38cc75d0e3101ae3ba806a8e671dd43b9472f8eea1cfa37ec7750df91c1639c87048e5b1d4c39746878ebe1a1a388c75f0e591bde3af87108d031dbc34046f58ede1d3a379c76f0e6509be37b826e8d4b1bd413746838de609ba035c6a500d50036341800c8d0f1a1c00646818d0200327ccc3a51f3108562e082148c67170431942c5849a0b1231dc5c10c7518d62e086348583093416046398b8218e203cc25100f109a6125826882f7093c0bd43c98b8a0f221e8c5c507a10f2e2e283ca879f17141e747378ea61cda838c013039203f2131c28d01aa098c04b506f876641b6258833ca0d70e141ba502587fa4092834c2bd0b25419e1b784188eab1ce43aa5065893e12ac2c950638c42147a830c3871d9d415e82b8ecca0bf00a482f505d86a20d0476383bd077e4174765505f80560a3282bc05f20ad41761c383f908e210f282dc01720b3031401d505786f239da34bc7090d2d41562d58614a0a7032422f8156a09f0084827502587f6164a0dbc1b705191c2e34486b88df309bc38586f89fff19ec7ff867c8d671dc435946c7a04a1b1a828d0510216044467150519b42040c69c4fd989f23f62262c4e909ce122c262504f81920d5c01d4f51849a3d42826c3f90831412e0198014a093179415f502b883610642f085ad205540fe182903f027d0b0e126830b0585411e064803aa08b0e748024fb18b8a3ec2821c24d058541061588d76a07f09dc19543cd8b8a0f3281ecff5029d1ac635880870ede1a9a81dc317045140e627d85929fd33fac7f447438ece1d0a81bc39d0b2540d62be8614a06712b419e503180de0272817c1a9045540b61b68fcea0570ebc1609029a022164a813c103021a314a812c7530d2523fe1cb839311fd408e04386a98d1e010e3b886a88083010c0008040a0430da47e5501f83660a9480ec2830655406e1d983ad200940661d690069f6717147d947178ece1c5a80bc55f0731405621d85c501660f32355c75f0d55404e3e882d10fb51c9e3b38726a02313e41ba500f89f613e42c9500d82f20052805c14f20131ac43b786c09f7f0fe47df46cb8e4a1c24365500786ea401627a84f30b25400e18b8152a00301a40424fd982f2073a23bc4771fb118c631884409fff168c30d4ffd8bc20b027e0c2b105c11c0e3b887028db33f0436c4ffb854a0caa7fcc36b1f9d3fde2ae86250a713fd63a986c69fe71b643b786e28e631dc43984ff189ee0dd27f7c19703ae128427e4feb87f218a47f54fed87f23fae23784409fd311c41fc84410832106c3178fe78b5a18527f2c4ad06753f8e037861c9fc313dc0e74fdf8dd61c8a7eec5c50b8211127edc5c50b8210ea35bc7530d6d3f6631484409faf00b41b1834a9b670944127801488c3118422d84671b65118679784611b593f5625e8fd386c20d2a295c67f0a5619e2375c7390dd53d167e98fd5089e116c7a24fd59fa63c842248f269fa71144232845d1e353f460db80d700993f3e1da8338888713c41ba443f88860dbc21f452986e20dcc21e45238a52148c1ba4f99815e0f2a31bc5c1061a3e6215fc5c10c6d099e17685e10c29063e12682e904d2099c15f818f1f9b01bc00a4fcb8ad60e627e4c3b10b253f1e25485109f8b01447e1c03b0d331a647e0c76f0d193efe238841a9f7b0a8404b45d18b7e17427cec09707751a463af86908ef33e743bc474b8ee21d2a7b2c5bf1ec90ace12380e905653eee12382b29f7309dc13981368ef71dec3bc4fb7824e03ba7dac28306613ece0598fb1873a0f327d7c287026d3eb6388875f0d393eae028800701dd3ea635080548df71dec37d425d893a164a09ec13d04b93e9e2a9854f0a923ca27d2c30506613e8e18885368de312a419d468b8d161bc212ec24504b93e862e085db0c653e7e12582f1053616bc1344f9d8ef61d8236bc75d0dad3e6e28686188ecb1d9c3b2426d849609b2376c24d1f3504f63768762827304e4141813c9f370c0415f47458eba1d12376c7750dd93e662f386368eb71d743ad4f978bb6164a7cac5b304d53e4e12685c10bce164a7c8c24b04cd09ae125826a9f1f08146e742158bb618d2109c213050208527c6c0a501c11ab63a986ac8c3b0ffc07c42658496099230cc61d0af218627c5c827112a0b3c44d4f89849a178416249458b8a02ac1ce83ca9287093415f43338b5a186a072c5790b160eea06ec0e504ee0372197c33304e60cba487c90f1286190c4a24f87876a10627c2c0e302620a327c0cf81050618e27c1c0ab01c53e062e083cb0b1618ca36dc76f0db11a1634286db037d3dfe08c8f7d804e014236fc39f0b251a2634486de8dab1ce436a4f7b8802164a7bccf55037d3dde3b886da9eeb007c0294f73804e3dc610280529edf3d743664f6d80a63d567aa86da9ed710141ba4f69804200f27b3c1fb037d3d962d185d08e1b1dbc3864f638d9e1dc43474f61897a0d2a7afc02700a53d763b786989eb703441464f598ede1ac27abc6b31eab1dc434d46d18ebe1b427a9c3870a753d4618685e7058506ce152816501c506b60d981ad0519) (ReplayFast.packedGroup 6 0xffc1ba8b410102363451f8a431812019476881d1045e3b2c71987850faa081c3ca8ecf091a12f427a836109560d1c1e18592a23b327c5a080170102363476380c11a4601a488e83390752021c3538f5d2236302288ecc9f1a462d040408d8d06a2302488bc017003e435c3468f5d21cd0f4e3b98a3f1486445c1e98d2307fe0dd402d911306da0cec19c8507091a0ecc1d6903903e10f4e88b8eb9193e302476380690102363406080270232014434d869d0d3e010c37b8ff502a20f4c043801b2226378a1e9c3e307a60d0288bc081222e019288dc1191fa9445e75c8b410042327c00b80811b1a445c69183ff03be07446f18e3302e23b1c827868f1eee00340e1911980ce0ab407e51179d722d0464f8c0900d200840408d8d017e005c08c905703be01446f1869b0d3a010c348808502fe00e23b9cc9f010236343b98385070630247678ecb02423b1c06084531da22d0402d8e77040a0544830d0eb00a93b4600f90f08ee70dbc64f80811b1a3ae48308e7722223b1c60480c1004e43c476583870ee63b3c34d86a1040a1d2c7bb86eb2226378c2588e3303ba3b342a28229063e3b441b6846f0676106c88ac4990bde1402889c36d1fc94446830808100c9443e2568196a0c33ae464f80811b1a016c0e8822f1682302471980bf00423b1c06e90f10f0a3b2c1039060a0af009c08c800d20ad44361b18fce81af0ed47fe8099013a16cc06b8f90836f012c04c41af835e06da885c3a50799442603780fca20f413c010907f877e41fa882c0fd0bd20b021e2c3c5074d440e03883c3074d440608d80eea1ff129419e50fd861a179c16050fb823203bc8048150a1f3046482e80eea1ef401423b50f58c52121a879cf5500a943c6090845321df438c876c15121d73fd434f50e980620a32873c11900a143960348086a1c7048402850e189d611da86fc38306e943760bc8496a1b7032486cc01f0075435e05f803aa1a7413c7634081981243641a880809ec30e147b04081810207b46f1805f1cee01645a081a921a60cec24c81dd1c6605c40c490d70d994366604808103da378c02f8e7700b22d040d490d3003e00f434690d79eba020402f8e7700b22d0400f81dd1c6643560fc805280fb05c40c2807d0d0d434e040801903da378a868c4eb20d5128e1b784a2897f12fc1a650cf8b520a842e850cd80ce03e2865c12700a9432604b85b501310b0e2f082c2a18f081476750c588fa106a861c29d1f21430627784ed0b2542fe04b8099217b16d47c850bb8b6609b285cc0f71a4542de1a181f3096614da85ac3ff06e942ce1df8340896305c425850b180de42aa257c4af030942be812859309de0dd2856c283042942ae20482bd01f942a683c86990071429e03883a68a0b0d0c7d68f5e895f094c04f44a3894612bc19a9025083a14141ba50a5880e164a851c12700a142867ae9096a13f0cec19c8375094612bc1cf84030b2542763048510a13700b439c4439874610e41e5463b8cfe19f42ed863aa1330c342f3863a84bb129c12e509783f23d7a3a2c65b0c2d09be3a2826ea12b0e741e54f5b81b23d6a849c4270e6e1c4a848c5ad0c2d423e1d48086a11b1c34346508b8c5210ea844c069021203ba040cc091d9a0dec0405087851a421605680b1002942067ae8050a0bb1adc34f8050a0b301a4077408181023b2282bc69b00a11d9e7bc8056810301645a0801f0102045c02f8e7700a21a6c34e8f770d22415c0eb8de3003206a401e803906a23f3c3b38c9ea0af39dc00f8e3303e207e40df8005095a3ff482c833a81033b341bd8080948305c40df4a3d897a0d1a3eac4990d7b0d8419d4477870e3daa17fc35104cb126419d41fd80360634046849907520cf2094c37308ed0206764805f1cee420402c8b4120ae302400f8fe91d96050c51e8a410102014c02882ff03f207f409381291c66348c08a84f703ae18741ff902b0d7a378c039807706ea327c35283cb1d8e0e1414780c304ae3ae413280e1077e1f52040c05f1cee420402c8b4120ae302400f869d0dee02046f180591682302400f84ad067641741b08eb881031a74348869b0d9e00640d48039007a0d447e7833b193e1264040818ca103415c7f48ecb1812017c73b80591682007c8428d2307fe03ec81582ad193e42047635085824e014434d86b301de019c0348c9f076a3ff404e9083813216cc0ca829f1f21420600b80c520fa38cc27b81d706ea378c1c281a91d7200e41df835720ff1a343868340a0fb07e47b687749fd30e1c7f4507b86f63b2282bcc091d9a3b3c1bd8ecd1d9201645a0801f20ae151410290790d361a8434e8f770dd61a4411381a91bc6075c71984ad1ece3ff419d800520b3327c1a890591d8d41e600f8f70a0ef0dcc29944a182ee1282258c207037d05d60ba8014894b12942588592a0eb101423b507389661382815c06f01f13ff61da833c9fef0d847e74feb89ee0e1425e85369fab007c02840d5819a035414644a1894212e424b4f8580de02627c0c3fb07fa12942c9477583f207023b9c38707063b3c7b98eb88ee3049c7db800700a11dbe102851e8ecf0314763475f8012015a3aecf5d00a51d4e126902a8e9f029c7c2473f89ea3fda23bc38708ed18c61c38630896f17047c044b58b7612da15ac5bb0969091e12382b4878316f41e045c98b6e)) (q (ReplayFast.packedGroup 6 0xe1c845507ba1021a3282bc12f20553b3e2df84e29d9b37ac76f8ecb895a3ff2764c4a91ff93b1e304847d08360dcc2884e7789de13b41d98d8d875a164a691c17100191c963518724993f01a482b4b418d2e1c92341ceeb1dda3b9476f8629070e0fe421d406b80d61a0a521c067001928fe0b8818887a71bdc39041b786f201fa075c22700aa02067ae86e280ff39dc0758b4100fe00b4521833b067216c475c8081193e3f3c890408181d62d041e981b700fe00b40408d8d147e290c080810f1a463b241ff83ad20e2164c00a84fb057a01cc1ba81cf01f60e0c187813e9d73123c2458015069a0d2c1c18f989cef03ac5a0836300fd38ce375822a9bc711bc20d479583f23d7436d8f71001206fa0dbc0eb168201fc1b181b70de23b320dbc0eb168201fc1b1833b00b613fc0db417f801e013203fc79502fe327c75c807f06a20f4c0408d8d147e290c7e7833b06723b242d883b1020a127c69190b10b253026202813e82ff3ae4604879503ae378c00d80eb16820f4c0408d8d021e3b240ee8ecd0202348c1ff907100b639dc84f86a10dd61a6c021807f06a2009c51f8a4306760ce476385b107520eb4060849f0b2613ec15e90ab039e03ec83d806700e60c3c006808b027e05fc89a82270a8a3b3a3cac0eb1682016c75c807f06a20cec37881b7895a07c203fc07f1d9206dc3ca8e3280ff01fc64f80eb205a2d0203fcc09036e38cc01380eb16820f4c0408d8d0202043c6918ec907fe016c8388e77213e1a7437b834100fe3b1c00a80fd01820efc02380450396071c7658477218e1f2203fc067213e1a84375869b008603ac5a083d3010236340ee8ecd00b639dc0808d2303ae378c00d80271d8e03041df8ecb226a3b3c102836d0a8a0ce411383a900fe022a84fc0eb16820f4c0408d8d00b639dc0808d23004e438c89b8ecaa0f703ac5a083d3010236340878ec900b639dc0808d2307fe41c40f982051fc23b3a0dbcc09004e03ac5a09119193e427c0db8de302e2016c73b81f90ecd06de8a98d2300de07b476680eb168206dc83d515387a603ac5a080811b1a0414764804b9f9e0ed47fe804b032b065404f51199812009c0758b4107a602046c68101021e348c76483ff00b639dc0fc90970d363ddc8a98de302e2006c0de91190019454e07591131681013e34486a1009d4416882837480ff05fc03f800ca2471a347ae8fd481d700d404080eb00c942e619c8349075a0f2a075cc0921721a6c0758c9f213e3f52075cec7010236341e98c09003e077c6f1801921721a3c8238351067612ac24f81d11c6605c40758eb90d36438c7658383067228fc5218101021e348c7648405075a0dd42c985e9224603ea85cc1df1bc630240e88e3302e2006476380eb1d7208bc1208a3f14863ddc2588ecf208b0e141b084bd06760ce41a3853709564112075c01f07a602046c6904f0d1e1a347bb800d1eba070c0338fd5055a03ac08b90b8a2a30d847f2514f858217a41ba479583ba1e528a6cf630311452e1ab9106a293001c01c5147880644c627d837481df1acc7bb913101dd4516201840104b91db637c876ca1a7100c1ba509f8102363408c8d230102363408b81212056101476543d398120f4c0408d8d147e290c84f8ecb0242434c5a08ec708a6451c03781b70902206c8a28eb9005a0d8c00a833b0672064424785b10762164c20490ab01fa05ec1858287027d451e0408d8d213e3b2c1e98c0921a62d047638453024204e48a28eb9221a120440d514581023634763914388a6048401383bf084e1cec88fc6a321c5434e0408d8d1da23b1a841c06f210640c2768c0c91da1427e1e990d31812427c691806f223d427e1e98a3f1486450c75c802d06c60e0c886834b06920cec19c8ec909160f0c2d8837b0b263b34277909ea28702046c6811907a6009c028869b0d6603bc033911f836e447c764514186da1bc289fc6290a6506de7e783b5036d434e0408c0900ca0f4c869806f080a40ac07e805b03a2077c08b82ad168238cc6f1817103861a243508fd4a1a7016c0408d8d1a4604641e98b411faa1a7c7fa90d31d720d847638fcf01923b2422f8150a1a7007c0408d8d02323f5434e869121f2000c869513d801e03f289dc385200d44e61028054a26f009c84b8f711c663b3c89ac4f708ed44ce0fc81bea263002c0df4f7982e207e47bc9096a25f0a4c2e4512d840e3d7a895c69b0d6603ba880d101010d44a620d84190b5a17742c95101800e00ea2f3c06922010c362f3830d0c69449e18580fca24b081c7b6cf6d0961448e08b8fd4a243448476444f18e6617f21e9c3d31d9213c488fc36d2241444615e85ec89e313c41b0911ea1eb081c3b347738242113487744f1a2222d0475c83d3193e302488f80811b1a3b2401087731a46005c1a890d70d1a3d74386805321c63f541a08ecb022e0ef4202843d088a0dd487a8ecf040e38cc2788794a1eb020487a5121867612a43ca511f867612a476683d320f5447610384b11eaa3d7a3cac37b1d991dce03490f887a702046c68a3f14861dcc1e98795005a0d8c02d833b06720d2c73b83b3075a12cc24590250b260dd427d84f509de17a47198ecf1d9a15140fd8c09223a147469187570d4603ec08b8054a23b046402a87d58a3a1d543504795993e02046c683d31d8e03043b980dd223a) (ReplayFast.packedGroup 6 0x5aa6a2c60b08351a960908d448047008c01286a484d30a8413451d3854216a47c84dad85ea1072618cdad177e046c6184dad824e04646d651d188ce152c1c651a7a34e109a8e7c6a30e75418615890610e16457a02ac055239b020411451cb82e23d9a8e4c60f0b2547161fc837f2389471e2289196a38b11b422051c382e2070a8e0c1a9007146fe83c8205237546f600582cb059202328ddc081044d46e631091aaa36f40148aa51b5a1d63f52170c31905c103ce03486b301e546ce15481b8a36318042c951af82024162342c171044e1a1437251aba356014a8d6c2b1038546ae35087550a3d46a628e86e18dc21d5a8d3c73b0d4601428d2c03f23471aa404251a189660d1a170c5f905c14186158810b01e5054e08c906102a504ae039812b01f1467e0889002a33b081c7e1519b824203428ccc365073210c429350b7804e3d7438690b700a5447e8b88027223e1c528cbc35700420efc8498340a32b0db419d51778e1a3d74013916f00a20ef48bb519380420d0a8c8c31f08d2055a8c5c077074d45ee2d683ba8a5714ac1c650e9802601cc493c927027d12fe01884be9eb700bc87446ef8dde3d6a83dc46507191bbe18d907a84bf1bbc12f507b8632361a7adcd91063e39fa51ed05b12632d041c6467f8aa60e3233cc2590f0d14ae5a080408a4f0e1451e4525850609cc071441586920e3c1c18484866b00848594327847a0cba0e2c013032d05e62d685ab067905060938fd481b3105c2d686128123024400a40d1803e41ec01e40cd849a092c8c540b5812a0502054c0a9076a0ecc20a80d1019a02d406c852b064e03841458179014903668c880a90766033420a83b507f202d44a280d107f60ff41ff837306de07142938179204a45ec052832501c201e433f867904ea005429290dd066a0d1c01940a9883e464430380d8814b02a4052801481b30dcc2ae9189230a4092068c0d101a70db419c40d187fe0fec05a80d301a201e406c9191019a10541d98f5b0cf20c944984f5b8b8218ac0bc905f002924c606680b523220ff41ff917b12623d6c2ae9184a3230164128824b230e09c413f80e10169461e1da809c9f87007c7e180528cb7092c128809c819b02d4155918701a6033432d918f876a107a32dc55d0b7e0dcc1b7865b0a7214cc105918f097a460a8c7c20b041a0a328c6c60b083d462e192860b05ed462624f9188a30f461c05a82ab0b7e05e402c8f8d81c23e340548014a31312e486e51878c0e169c20f4f5b841608347ad47719eb23d743b8517b9ea2457433c4179849e05e48124931838a149a29ec4b90a6d07161b9836f0b86170429e41418b6a09aa05ac0b507fe0fe40e2830b039242140a041c5816a24c41ff83f922f6050414580b1015a149c0e280149263181c1d9841e924f0c3c1858fe087db1fec1f683e10fda0f643f843e187c20f6c49343ed8ff6246c3f583ed12411fee8c389310fee0fa43fd493187de0fac498518787ae0f741ef8802a2f70a14187852691eb0b6c16788f4816b45ec20f83b3016944be227838c8eef107c19a91788ecb166c897468b8d161dda3acc7650eb146161b9836f201b170c2e08532816b157405a44cf804e007c59743299882113c61943238032068600f803c816f00bc1a540b582d60684267917b06460c9c1b9836f0cea14dc2e0820b016a02dc0eb86750b82107c0b58329064e0dbc02c81b9201a0d1c19a84e2a01b0dcc8c19025201a125a8c1c27f006636ca806c49f2049198e1df825911bd02d626786750b820fec1fc80b5201a0f4205ac4cf0cea170420f83fb07f20dcc1b783cb04fe02d4812834b02f20cd424b44cf86e60dbc331866f0a6506860b5917b07fe0ff4192915d0b86149c0d084cf09920cea8c0c069020e45f28bfc22901023d7a8bed0cb0a633d5c7db45279fc23f641279024834314c42938674816f004c00880b7034145ee0b584150cda0dcc1b786610a660cf42658338a01b09fc05a80af201a40928bcc3810ac60e628bbc117087945d601383428ebf07e411486e50dc63ddc7ae875f037d45ce07e911901f110a63108428a2e30efc8b7c027068145b60108340a2d702fc0808069010e45a63538f5d2235459e31c863304e615e42e85165880a03ea0d0c0151b66068414651638bba177c1ba516182b204fa8afc1fb0381172e2cd85caa2bb0c0482145238a4618d28adc5db057d45661b28338a2af15a41cc515587f2454e1c383749ea718a47a9513786e214a421d83130c69449e0c1825b03561bbe36b86eea247449c815512181f203f420e911986161cf286bc3ff083143361b984189ba301fc6e88b2d06f2079c5a450c788de420284fc0670c393b3600b90d69ba337441a8807f06ee0de47668e7503ce3b02766d0cd213e431c7669118a20f0ee47e44ecd9ffa0ed40f390831d9a304469480190232448c82750cd8286019486390cd002e079c65350cd8042413c883868f0d1a3d74866911983ce3b7a866c1e71c763b941fc81df182237ac7ea811902e2045c69490cd0019431e0f38ed69c4710148154dd19ba22cb402f8af69ba301fc1bb837906a2388c02f8dd1213f39ec7648e7e9c4735ec0f38d909ba3017c7118c8d1cf239ec73f81ed17ea37440b8909f004e39d284fc01720b61a3c0068f7700ce01a40e18d0f055a422e1ff80fca103))) (q (q (ReplayFast.packedGroup 6 0xde4962c3771e094b0e779837b1ded4b061bc83771e814afe791837b1e354af61bd8da0a5770dec78852b98e6e3ba243ec25910f948961bd83791de51cee1df825911d11aee91286bb0e7546a68d48a40a56f162c30a52b58036043412c8084a5670efc49740ab81560f3a958c25903151c2e38580eca55f27144e1828ca55b029c85f52ab88660f2a954c60b2411472630291c8a54f0a9406f4099875e01c404c52a5803e3b32951cc0901f94a8639683f6a53f13dc8aa529d850e09d406f529b84b2210a49dc37f08da24ea04ec6cf030901b6036809d04a20a328d6c171235947f61fc91fc8e7b046c5d441e583a60794160873d09de14424c8c9911326164a826c46d20994a660378096a52f0bac04e529586ce0d2206ac0d502d54a4e0938428a52304847be528f8556037a925c4b324954a367aa81c0a5170c2c09f52898b8616fc2735287822e3df2942cf5f0a2a45d2941c4790cf54a0603b8592a4bf092c92f527f8d2e436293ec2b10386002c07642e38bee0c6c171527b814e036a93ccedb147d48ee2bb85810b8248ea93bc70d22d90afe25e8527016e14cc7d183cb0b160afa93ac02d069949ce2c58612a4e312ec86e4fc5803e3f127b0c5c10a69098e037826292770fe48bb456d88a218842a0893a841315b41c284bd1ec202dc10481ac9ec315b47b0526fa42203fa936c69d0dee45c27b0c385097a3d8427380b70062173c1468209841218ac29a467d88f245e22dcc7ef072e1fb228dc5b90b76146a316c62d0cf93f2e23c8fcaa073073c7ec9038a4d7105c17b44af801212ba934d09b1bdd499e2299238a4cb0ac48ec5263863e055a22cc459063e0552903c54f240d498627b8536a4bf0a6c146525d818a0424043463188e20fe4318525b8562457a82cc10720b149663308214a46f0c0c1965001820602fc12c9000a42b040c90a9009246d495e1bd8dfca4ab151491e52539ece3fcc91e52518d8e055a805c11b2016179a927c0c9017e32e2913c0c1244d49367fa86e8a49707cc29a524986ea491e2f482c4869f130c1a752458206485615892149f073e6404e8099053e3e0a921c1a91bed05de0bb8496a44307ec91052418562040c4254de387f2378a91fc2f5013948f60fd8228a477186c33b419780e60052067c24b049e065a036c0cf00da026216fc3190bee0b7a91cc3bf244948de08d923288c3115c230523588ce0e32919c103200536b60f4807e8e9b1a2436a8a3f043a2902383c7070e9932ae81883ff1b5a32aa911d2230a0148c6005808ca45f043403f522d814e01cc30e522b86ee2d42914c07301fd489e08681568d6302fc2f3810100d21ac2912c11b084d488e115874b0dc9488618b82b104524764371521f87fe03ea907c405241d48768948374a4370c14195521987fe442290bcdfd1482393290ac11b01e1484e128824d01f9484620490a4a41f01bc07f51e18b8a02cc1464ecf8b863b3a8edc6111f7d466605380de9d730df48cc45838b063ae287cc10521f143ee08290faa3af081c8eb50e9a1d204e2841d0830679460e013907c8edf15143b743e187be0f828b5c01722d5458613e9182815311f40544495861e45820e6c49503990be617c91daa31313e48c4518d88fa46322e5c2930b9541d6097907485e30bc48f050dd89f2437205ac29f0169128627984a09f3317147cc520d8d021a3401e506b87fe41aa905c0a7027d48261ff841aa40f0c7c11452058606085a901c5450a3907362f481cd09f94806343869c9f473e8c29951ff86d23f3a8fec471083147ee35586c4a3ef0d6482d51e98db6070a8e8c363067543961b5833aa0af0ff412e501786aa464a777c3ff08393bb600386c30086021a3a9c37f08da1d4a774c453077e109a771c467169b03040a8453b9dc614ec1b68b4c9dc73b8c03f86f123d13b8e29d805d16993b6e36886dc9d03007c8714ded8702405a655c06f07fe40ac81880fd013210742d7830b0e7a0a7c0eb8f908bcf04042f34c158202439229dccab1dda06dc29d80631d01295685b868c8a773b6c71e8ded035214ec77791bf1829294e0fd8a3f044e1b44373453b86d20ce419d84ab19563bb452a8a530702157c29d83989db732ac7768a5514a614fc2a28eef07020da41cc833b067212ac29dc53b1d8b0eb420990069c7b0da47f24d9386c23742655d1f900fe32ac7714d2d880a415a655cd2d23ee47cc76280211d9232aa696d1f31d8a1a347ae8d2d1dde305489690791c7a074c7404d2da3f201fc77191f31d8a00848fb91f900fe1a346968d93182a1c3476d91fb1dd13b6e1fc8471070e45da696c68d1eba3b6c77784eb23a234b48738c14a3a311dc77490e318293b6e34887211db647440f38e80995732ac82d8edaa3f742cc76d515786d2455a8fcc3690de147de8f98ec506ae3b6a8fac37700fd47ce1b086f0a3e30d8c19c51ef80823d8e7b181849dc70ddc77151ed8352007c00c91eba3ce00f28f4c3791dd9469e090844d234d479e3468f5d21a94286850868ca3cb0e741e450ef824243ba29dc37b1dc50c2617681c706121cf229ac53b06e214d28f1c06f01ed05d601881748baf175c2ff51e18536477e2d78f909f7719a41538f648df71bec7dd51dd814e04da31cc3110c71476e32186238baa188a0a9c10502a5476636d81c0a3af43cc25851d588e2) (ReplayFast.packedGroup 6 0x1c6e38d876aa37746ec0294b4d88a62d323b9c10f0ee54ac61da8caaa55f04847e2508d86ae42260108335211a416a7abc12721123d5c7be529788124b62935c11b129e40242f34f9d862e015206bc06f076a035c7ce8eeea18b1824862526386a6447a924c33d0a1e1072909c40521bd47ae346840522ed461e3758228a2f311b420c5153876a47f287cc6e30451424e097861ca0370ce4809d01b22a93f7e23991789f670b142f592489f3b01bc94b92188ce30efc849916e8b4b0a9c2d286710ba129763c987df059e1f5a50bc4ed092d284e143827501c11c961fc90811f661c2221ac54b1ee21c941c6442f886a10bc1ba49ef803e046487c80031f890e96231926280f30e9405780788b4f169c2e849e586f2052a4ebc1a913ad26be202824d04a226ba4ebc01f23d5274e1038a08937313ac8aa414b849609444dc89d31386461c0a549d393a626e44eb8a311312277c4bb89db14fd277e02c806c93b70d6400b80c51f8526260f981f9040a26224ebc05f00d926e68a08db304fa09fc4dc49d380da26944e980591295274e13e827f006a36cc4dcd1f3006526be09780fe93533fcc1134989849e09345098fe1153121e643c81fb040a2622476cfdf07190206040822290f326a40fc8a168c23007c86a43d185aa224a036c3d103d201b410c83d103b236cc13e827b04fe21e410788d9026e23b430889db136227bc4c289cb03f2040408c881091db092c1288045012d18461e8887911b24b940f781d90c220de413e827b04e209fc50992af14ba269447689d6929f0404771461187a207bc308487980da0e2c427c21900c91f461aa8ecc87a309c4036821904f60cac1bc837707a21f448a0827b04e209fc4f38a89134a0c5c46e813b13ae04dc4e18a7f01be046406087a48fa30f441bb837900da086413d8271065609fc3e889e7151225dc18b88dd0276275c4e180db020602fc3c547d187a20ddc036821904fa09c412581ed03721f444f2895713b6237409d81a9138e26bc12c810710451f4603683d103da09c413e821903720ddc13d832b062e213c43c81a912e609c413f824b0276036c4a7825912de03043e843d186ee0de4036821904fa09c413f89df149a29140f688dd027627d44e989b9020245044b281b901b60f440d48782940b25ec0d48a0492b7020481d487980da0c5c0f6857f04e2164413f824d049609444ad84a9067a038c4fe84670192404c3f287e9082e3e72427c24d04963e2a09dc3b50cb501b6036884f10f204ec1bc89a487a3259405f89b8827704ec1e8510f82e2302600d92b08277302446e813a981309ec13f827d04e20de447c92af1382016c4bb49c1a22e45ac1a892cc91f309c413f824b04a2025c02d80e291db05c400d8c9e91b309ec13f824d04a203dc604921291ab13ac8a9487983ce01b2427c06d06f2079c4f3484b86a21bc23edc24f0496443a308c37913cd153605f80c913810f461bc814b86ee2a2209dc37913ad01b64ee814b12c24b9450f813b136a01b4516827b04fe09344c5813f02423df434d86b30bce273c90f88ec829704ec4da806d145a27740a583591449052e05f8017049e094400a801d00761a347ae90e3131504ee09d92e525d104ee50f813b06a6289209dca1f00da052c4b088ed0b2209fc1e88a1f145a277413d824d2432273c09d811b144a0efc9708882829701b4516884f088e27741268377145248644e7811b232e2892036c8ed109e277413d8271049609442378331147228942a6806d0172030404b89b480db052c42789dd04e209fc126861101be48644e787db14360c6c081806d10ae0b44425406d84fa09ec13885870496105c03647db84fa09ec1388587049a092c935806c8c23093412587db14360bdc30888d48a9b09c4427846f144a28e413d83310296277413f896101c603243ed854d14351f6e126831b0fb60b3c3c5454d909e28944ee8961019209c413f80e308de28e413d8331049a092c0f792df11f20bdc51889b5139e105c2a681010f2e0ce4269833c82970e2c03292e110f209ec138833113ba092c0a592e711b1052e127824b04a20054022814b25ce1f4a0a5c14b25d64b9e9738a24a5d7092c421487990f24ba61c58064a5c709c413f80e290f34b8c51689dd04f609fc12583771452237451289cf0276046c97392e110f14b9e1a98a1f25cb00b46d952e3909e11bc47652e1808e36ca2ebc59d0bad4b7e138827f049609440718096a15f01a487c48f9880a484a476c3771451213e42781ef11a923761ff9212909f27744278467144923561bc8a30859b093412588dd059a23e416488ec859b093412582cd05ae235246ec24d0496237447982d11215213e50d827b04e20cac126824b109e237447982cf10a5213e126824b215e235416a884ea15f092c16482cb108d129e25390aea5bb0d6482352db8d82054296cc06f057203f23ffd1af0d8514563e585150ffd4b5e1bc92bca5ab413c347868d0d223ddc38687211482405c28a838ca5a70ef41d352d186a23f3a967c37716e502860b880a0a59b0ea419c505787f6415a14cc10d04b217dc14c51c388d6151c1c64707877e0cd431087130e6e1092050c06905621a1c36e91c280d70284035429985c61c1c28041ab853206aa8d7c6b3235d4b2e1bc8f0ca5930de466b46bb8d76179a961d2c3258f)) (q (ReplayFast.packedGroup 6 0x3dc40db8eeb1fbe14ec19786ef0fc529363798b4901d639fc71c8d9100e601fc52681b71c7a37ac0d4801923363042526c07300fe39f471c8d911dae37a47e78edf08be01cc03f8339076234a4760837d0de62d240758e7f067616c41d48d93149e29340d480410d261cb41f883bd06920d1c00e8c110916479c2c991471c7534a63798b4900e601fc69480191cfb38f46f54d299a521bcc5a480211c72364476b904722961a340db8f5d1cfa10148159287182134a63798b49004203ac73f8e391b2237a419c83a91b263b5c65380171d9a4224347868d036e010c7ae8c11182a43547b88d291c7644d47754e3980e6018403f433586ae0cd26f4c07306d201fa6c9c6f316923b5c039807f019201846c846f380e6017403f43f782323f12075c07300c601fa069c3b120c901ce1fb8b4900b60fdc5a48e7f00e6444c0f840739bd2034c1fb8b4923e20eb41d98a4f149a00b48e883630b06409489d8eeb0a96164c7e78ca71dae1bcc6c884fb06ea0e0c0db8c11024249ac1028d2901d60af40d290ab20e2487c0e7804d00e612521fbc3f71dad363e05f92ae87ef0fdc73f86f31b220d6460883771dbe03240698a4f149a0d848a8833b067237ac24f84ab075a0064812913b1dd646740e88e3a87ef1bcc6c88d9306b230441bb8edf003e119c1c6853f01a6152c1fb8eeb1eba363a6c9c0d30de636441ac80c90e421a440208d931cfe077c71c4e7d9822446c6944e398e421a446f5801921b630426c9c1a922a237aa379cde90de601645a446f398221bcc0db8ed708e20fe47c38ca7018a005c1ac90d91f8a1a3408b8f5d00be3fa473f90791dd51bce069805900be2d2473f8c111dae007c1ac844f086a3bac1fb8f5d21aa050471d8d2909ee41aa1fbc35901a61a3482d8ff7194d034e7608ed706a60ddc76f80d31b22016402f8b491cfe304401083f70d1a416c65392b1076a34a48fe81b70d07049c227867087ef01645a480211eba1c347b88051066a3bac08b8fe9036d034e1bb8edf1dae3b0423380d307520cf41fb871d0e423d7437986911dba38e420c841d1fd616ac0db8c111dca11bc95b43f79dae119c7608353071a0ddc76f80d307520cf424c83391dae3b041a9838b06da12b45a48e391bd63b9c34a868d003206dc7ae870d07ee3bac8aa84f71c761d346c943f79d823b5c1a9903481a73b5c23383771d820d4c0698b490042032473e838d1dce0fdc653905b002e1a3c34680431eba1c3460a83411a520ef43418eeb206b4a146084683836e3b7c1c58a4f149a144c80d91351b26154c29d846f0d050fde1bb8edf1d823b5c1a980d316923b9c0db83f91cfa3ff41da841d083212ac237853b0c2a470c8b183871dd5034e1fb80d29fd73b0476b83531dcd0fde7608ed706a60fdc0db8ee7a23e30421fbcc111dae0ddc76f83b5194e03041d683b308ce3b041a98a4f149a3b9434e8f5d0dee1c4438e917507ee0e3425985c70a7e0db480d84e71dd606d42a58e7e9dcb293c5268f7f1a5243dc02d8eeb1ee639fa71cc33d1d823b5c1a98b490042411c2568e389dbb0fe41ff81b7247234a273ec7210d223b5c1bb8edf1d820d4c010904720b600646538ecb1bd538e600c8dea82bb0ffc1da8fe31f0e05747c24de986ee3b7a29cc0270c520e1c282c5390a6607cc25985049b1f014c86a81f31fd638ea607c473036d0f8e25691d0836f0f8c03f8d8f228206da5a3c1191035129e00c81a9007906de0db8c0e893b127425341b7968e06dc0f38ee4968f06dc7728b471c7200646f44e399cfa2d1c00f8edd1c72435434d86cf036e3b944eb8de983da37a24ebc9d703520d44132c265147d3b760db81dd1dc906de1f181b6864706a41914ed586a23f92104c36104113afe00c914d0341363e1bc8ee4994b14cc7d1904887c70f8c76e91f91949349e18f853a994b0dec772457b8b1e15ec1dd43e387c601846c74a4986d237b23ffc3b522b10f8e8ff8a491a4e303c08c8ca51daa030408087ff02a2111c1f14d8da35e1a6a3ffc1190ffe32921f1cca51daa03045248d27181e04640a1813900ba2d1c06e916b222e0f8c3d54a4ba07a1a7a524ced514923afc1ff8a4b06ea01745a383570042363477384f71c72303c9588ca500c6416c8508e7c9b1b303c1b480611b1e3b5402e8b470192292475f802106ae292c7e78ca501ba416c3468f5d0e1a3f2c942853b08d216e2525c3691f9e38f46f48a491d7e018402e8ca500363b546c783811dce303c5a3904f0d1a018c7ae90791cf929265258a491b1912461ff837d06ea40d407e85e9092140d61be802f001e01dc1e5834889230df401783ff06ea446484a834b092240d420c839d225140d61be8479206944660178349212b003c945861ca06b0ffc84a8f99206a107430e8443223100be0178073069202cc30e4d8d87fe0df41ba835f25f217a46c65035a12a0f2c81a841c9b1b0d7c19d91590b6212346c652f987fe03ec07e800f015a42e297bc34725eb02dc84a52f386be0df41ba841b083216b48b183ad0b264bc6246833aa5df0e047f8443388664252976c29b1f214bae0938670a5cf251c4878949928e252296cd2e7121e251c96c52e78c8a192c3208914a5c30c3c10b49498caa25224a3c6570c92251a96cc6450c7e24424a3c653128d4b3631f864712151dae13f85910795) (ReplayFast.packedGroup 6 0x894457882d02923ab443842258b3a0a4c3b2813d0ec21d8c3bd8733044a228444e85d5104a103c2ff42258bae043c4148831089a0bf4311410980fe18f4126824b044a042419286650cda278445b889f113222d42ec82fd05261d94417813d0ec2040437d4109844a01fc31e824d0496225444d88a51146182c32e82930eca299c41388a7027a1d8408485d905fa1bea112c66f0cce2292108c1db042209341258f8b049a092c336889f11320b3c4174211849a092c108889305a6208a108c2d105b620920f5c56703b706c42c6827d04f609c431a857109fe052c5398a2114ee076c1088a0d03f608944fc81eb065a410403f41db89fe052c53b8a2104f609c4126824b03b60cb403f850d0632225444d82d1114908960d8853f04fa09ec0dd81fb2396084444886db0a1a1b8c44786430449410618c888aa07b0d7c19d503993ca265281ac9e513a93fae1bd8a28836315642af8a4f06f206c26d6c37b14cd06c60d8855f12d6157453b8561144214fc4ca8f95003e014c8dd86a103521bac4fc8229063236b27cac24f049a07cc7f08fea836306c47ca4feb932a07e450641b183621f6a7cac55d0abe15642b0853f149e3e541bc8a209f2b426c527824f049a3e547f081f303b20de452b8a77132a01fc7f4cf5f063247327caca4f06f2295c4fc8a0d1ef226527b7c3610a4e13d419c833b073a41927b4c40522113bb6379843a8b0b16141dd4eeb9ee63b9e7ae86a6968f04145a34edda2124a5c85242fb85020cc204ac29f012a037a159c2fb05651c6e38d835c9d770de46da4eb7840e20d21a7c031070a0d3a759cae505622c7a756c3051cfb04dc07bd2a301ed364e2f0915c993b302c75d8d9316850d161a283cc833f067c64e4e7b833a4b8273ac017075649726e8c1011af704643b892da9a1f3d643608b4c991b13d41ba4bf588e64082248c4911cf647d42488e7b23f23642596c5f50a82202a50ed1f31d35124650e849100fe0de46e88072943b47cc2488e9b00fd230e1fc8ffd076a492420c841d08de458c82a449180c201745fa8b2d1af6287450d8e7d1cf206dc6878e811cea1a6c1af87ff09221acc4618c8c9d4b04848788eed16993a6e1bc80729ba3450425491f9067607746e84e8fa2de14e41de8373210139f602e8b2d1cf23a3c73a83571cf93a3e23683f9143a286c9794e7d804211b41fc8bf512761a347668f871919343e596835700420cd438a86970d463df482d8141022e32347f18d0e918f0d5c88f48c38bce343a282c0270a0922ee45d88c30c9a231a6c5c1212271347e10391aa8327064c73e4c9d833600522ccc5990b9130c60ab86c30e621042602c5e30c652eae12c81868d4b30c467286a5175513c62cd876509e21d8a0c6c0190071061e0c68005030d1ae692286b90d1246b259ecd5502422eba3b3c1270ecd28ee1b4833a8eb30ee419e448f891e05ea2abc073208233a2267c2970cae155c2e4449386fa0dd20d1c1a3092605ea216c27520950a061408273037105ae00c842c826b10148159109026a07a40eb914e805f133c74d8369005e32742678e9b14763ab40b58eb306fe0ce419d83b107721d6251dc02f193a133c74d816b0a163aca51cc74b0a01142e1fc83b522f105ae0178c9d099e3a6c030816b1d1e0df4210835f0ffe120c1cc833b1d5a0dec2858eb6899f00bc64e8a391476133a0b5cd1f00ba30140b58b3c9a3f00bc64e8a3914763a6c267c37906ee3adc75684a39f9e0ed47fe84a3249105ae0308d8b02423f5434e86f7066a3a92017c16b00b200ba0b5c02f00c23a6c68f802f02d6018474d416b967a3a940628351002e00bc03d8c0506c20ddc26790d91f8a3a3c756868d022e42343868eb3068211c41fc8fbf077a45dc21f8387042a0a0c139830701c205aa017c02f00ca0db476e43d387a60e3276ec02f1d36347e19d84a906f23ada017c02f1d5a0dec8fc8eb6805f3b746c5805d180a2cf475280171dce0ce41d4916b1a3e3b94759914b1d1e0df401792f9212a42e2773c01f06a20d7c7668e8f0d1a423449d8eb29dcb11b476fc37f07313b761cb8395072228e451d833906760eb41d9849f20ca40948b1841a810f01a408380869daf030460a4ec18812101c8324e7f87420e7c07e4759947228ec73f91450eb139fe51c8a3b06ea43043acc37b1d6d155e3ac85569cfb0a748ef428d84960a741464163860a058c09f4e3b857a40e271cc357077e237a4a3c0931f29244e1b783710bd904f62cd813d0ec9243e608890f128e244a6f5c275050e038a6f4c02106aa48326c9c35506f201cc6c981dd1c6a425c34e8691064607b46f24d9386f201cc0f38e789b230dec0394d29803206a47b44ca786c600b40264c118c3e4b625a4c6492599175e16885d68d63005c358446182861182537c06f224518c62009102826304c43184495814e1252219c0b3086502be057910a93c301b44f04a4f829629ba3a9c3f90ea5293600b91a493af005c88047d586e644a2379c5e306e910b684b8f6f13ad03ae83c82050fa901ce039807f1dae03ac73f86f31692364c6f48e391b2229341ab8ec106fa38f46f581a90032304400f80390d22479c34e8e3b21c63dc40db8eeb1fe237b42168526949b1bcc5a480eb1cfe38e46c88de91b2601cc03f8a4d194e037400b8c1121b2007c3468f5d21c6)))) (q (q (q (ReplayFast.packedGroup 6 0x148e37985228fb7106c072476d86f62daa2e5c76d0b951f3e14d82ef06591dee7bf8ee718291d8e7dc921a8ec3451c814475d875e0edc803403f8042031401f47338632494a383d27923951bee7fe8f8720de3e02339c5ef147119be23e8d448cbb43142b3865c8cd747c41d683b323a200b41b1836f07fa0cdc97285830b25199e1b691950672127c25583ad0ccb40948e4841a8cbb415c7634653a04a487219bc5c50b860d1a008c3fb07fa419419b83b306de0dcc81284bb092e00441a544c1927e2504329890c82ef13040bb4655a0de12b4250833d0c9b409480c464784ee09cc09f46398352006418845ffa2c63f9a0d5c199043a06aa2ecc305027d175e0348e748bab101407c45d180c601fc2cd805b168516a60d484748b37287401a8c9c8b0f14c40a0457f8282049c034912a881f103c0d0454d8d6603c2274c37f08020dd2267c39f06e9130e462863912590cc601884c306950c960fd91a8807b00f466d8e3d19c60de4198403d807a33a419291f319c1103e34c8052864b00f4674832519be450456c81dd19ba05ac5cf431d9352472a188c01f03421a647b8403d864a337c01e840f15b206a4188831c898b07cc0e7431186a20ce41928cdf06221314670837d173e11d467584bd25ed0c461888ce1098b0d5c6724311864a337c4e489c7173e0c4467584758a8a46fa188c37f0abe3dbc25e8eb90a6500f618e831119c2103c56c8021064a337c0d48019007a2e7c34691e71eba1c3466e91931ebe41e425981f319d60e042af926086230c4456c840f80ba0c72188c36106760ce41928cdf03520c446758545237e2e7a188c49f0b6227244e38f6f070a0dd4812831087a3029406f433183da33a2192c32503ce33a2192c063063b0de4671431186f6339a17ec3b31d890b360108a5500790a8618885db22b6085430b89b90c2909ee187908684b7167416b825a84d3067c02642518b5209a2127c5a9054209aa125c4510495093603490fa81b7036c066424b86ae1c1a112c6550ca620220f5d1b502a1076e3148ffe83ab01b453141b193ca25aa06dc9e501b504261b4833881b7036c6d9827d04fe016c01940db80be4b9413d827104fe018c4b5899513c2236447c89d5026e26f406d854d020204643c040cd8212033471e89f0819b033402e89df144103360668108827b30449738918819b0da44b08a25027a287c0d88a2d0ed6149c4c580cd00c207644ee88d914363b4408189ce836304f450f836904fa05f413881b906fa28944b080370b1a15fc138827f07323b942398475145200bc2e889dd01c613a427380c9095212f45188613165a28d209eca2506d20e2c13e817d04e206e44b080370afe09ec2c3827f04960cfc1ab813d145a0dfc1cc844708e611d42e8833113ba038c26280c90a2616e43e987f10fc6166c267413d84fe164419f83cd144a25841ab836904fa05f413881b9049638e41df88a9030624742548a311fd628947e7908d1369033651a8a091316089400f8f6c806f00dc2b7803703be27944fc80cd13ca26546d9801d006e07448928a0c819b06c406680cf93ca29ca066c56f006f033401b8499147500de01b898b059a258400f81b1019e28c409e82251412014c34d8f77148207041bd89f1145207a446e8a1b0562273a09ec0370a7e033c51882cd12c203340ec8a1b0ad600bc2fb85010e923d744c5827b04fe0934128806113ba03dc88d89ce819f15a40664037819a15ac0668369006e0b34066806125c500de166827b0b1a06c409e827d042e03342bf8271049e09341258569019e07540e78037040a262454f81db1fde0764502832d0c2a29442fb88a483b70c640ec8a50806f09f413d81b1042e07540668569027a00dc0ec897712fa16342bf827b04e22594196861503d50756066856904f606c409e827d042e089401b897b12fa25dc4ae87950dc6481c0308956806f09ec2c681b10c6a14fc0ea8229044e0c540d48397006e38f450341d5803e1d7437140cf819a09ec13880cf00c20cc2067c1b1019a15a44a589ab04f6163431a813d04fa085c1cb803710f2033c4c281a903b20934125898f06323e2a067c0cf03aa13440ed403791760bf401b87cf0f8e19343e542fd9122222c326888c859b0174066422590f228d44e9898a827b033426a8e3d027907ae18c85f71181076e4d589a50b1a15fc30a898f063217dc16689190c8e245209ec27d04e243940dc40cd93ca28840d88a73019a069429f8995040a46ec00f802712d64b9452b40cd93ca042406681db027a25aa0edc9950362042453981eb04fa09ec10b81db14ce081403d827b04e209fc531805911ba278406f89d5026e030408c879e83d7042406689e5137a04f44b5902d14ce076e8a08224827b06a43ed89f8819b0334084c9e5144103364f281db03d6293c084813d05fa033403f42fd849a092c17e82cb07a10bf6126824b10460b24412413d827a298a112c37b149d04f608489e1062e01fc18e831503b618f4126824b05ee182c335866714ce117c44b88af1052043c09e4211840a46ea066c0cd1b5904260f58a4f03b60934125821100fe04242f782250cde0bda112c10900fe18f4126824b044a225444d88a30eca1d8c399837b0bad089631e827f049a092c12883250cca19cc4f08225112e208c0a48ead10d1089613f824d04a2) (ReplayFast.packedGroup 6 0xed411784ab093e132c29a83d7204a10742ed865f0c290cb60e8832c87af106486690670a7a4092196d1251aed0c9e083857e863b0a440f3829685e30a4417881df05410c2610389da860f00847ae870d00a6492c80b42f183ce0a42175c3791b0d0b9e1fd83ad23150b568468d8485670fe486342a186f235a20cac3b5032a3ff214ecc6323ee36ba14bc3771d750a562a8854b1b790a4601a92e884bf08fc0f3825f06b2365a12fc25f047d0a3e8c48ff107fa0fec812906507660cf212fcd7d04be357c0ee8d7123da2eea12fc1ed047f0de46cd423b83f606a418e423986ae11241df83ab018a1ca211bc5b5053a09aa116c59b168507960318e9c83c307844358873043a22020f0c1e110ce087c43741e18436088443b41ab8b6240da0ccc3ff014d064e1bc8eae831f0964058d2311811029e037910901f229bc09f8647014e421405890c9012e41c40c741838306064c48483d71209064e1f483dd1205060e48088fd07b223ea047d08b05d64822044c08f0006022208ac3ff00de45cc5378fe3220a106c21b81610c8e4ab409f4083810614ec24881150fca192c32b821f100e200c3e585a305410456041853b0922154c03f8061065d020e16380830fca06643ef82cb0f25020e0c98083058e18642d782910c2a04543ef408383260b1c3eb8a5d06020c24334826704720cb43e588030b2a16ac2d687b9051e1e4c3fe87f5030606ac041825e83270b1c0f08fbb1006064c0178645100e0c1c3e78a5c83270b1c52e819305361ee491b821d0f95078611681d303c208fc87e88bb05ce20044038579100a19040f292ed0fad08b618087cf065a1f5c15381e5100608b4400850d0a06201431f8807061a18dc23b8f50845b0c0419682a710061f3c3eb81e50c9e191440288071b26142436884770c6d079618082390f7208f429d802f0f260b6c40283090a1a1f2c10e880083331f9411688010332200c40085e10b46185430b8237100e192c184850f0f96087c01781e504e63d9211bc30d137218da116c5e10fca143430a85a3100608b43248807061a18dc7a8913521f908b628682910fae14ec16a879283330c243f28657052e17843e58199043e00bc11687fd0b321da436b875b0aaa13fc14887d704761ee40c181aa845b16ac28786148333144c28b830d100d03a61fe80e9022a177a074c3fd048603a40cc880107fa08dc1fe853b0922153c0398603083503a60cc880107fa03a420d85db0c0a180419388070a760acc40140e981d21e4c08a87df0bc2201416c822d0fc9090e300841a846f181420d41998d7e18040cc860301d2162c2c085890b1a15e441285710a5a194a0ccc23701d30ff420d89b505e21f2c3c9840d0ba61784302860109ba1f7c3dc811503321244074821b0fc906663e589b505e213743dc81990bc21f7c08a86010432090c3f28295219e1f5c2d084d10ff916862d09126936b0bc43c9840d0ba6200c35f85db0bc2181430088070fbe045429d86490fca090c074c7df065e050c074815f0f551afe1fe841a85e30ff440082f11006106c193c5db0bc2181430088070fbe191408a853a85e30ff4193880705e2177e3ef85e108350c9e1fe85db08350bc64008115055a162c2c085890b1a1f541fe861f0bda1814300853b0567192c7dd87e4822b0ab43c982c705960b4c52e87e5100a176c40381930f72180414d82f103be045491b8801219e1f2c10e88030c8a00ba08ac2f30f2617843ef832702be1eac2ef81430ba63e6c20680e914ba3e1c7cf40e981d2045435f82b2904b16242bc858d0b1616041c886528cd319a415385a30602209417349a981b6419481283ad0831263e1aa8d2893170dfc236837520223f6c3ea4597a09a0dfc3b0425b85ae096a17cc59705f126261df897c8ef336bc79a8121186517260e3821285f30a5c2e4877905f125f601391a692f73cc474e85511e2125861bb8f4692bb09dc80e49499b5e02fc663468b86ee38522fec10318b116761bb8e1284b7167412d868b0bf92506828807e927f0de4745492d8562460a48ec37b16a924661bb8df2809301248d9491586ee3aa23a2c5db0b461d12486cd130562389a47cc279050a0caa173c5e106020b9c16048c1860a029c73e48bb86020b0245bc5bf0b8219da45ac8b5040a07ec5f348b597f2081c71348af879a02cc220419d833a4812454c19d0502085a453c373226d228e32588a2914b0dfc5fa4233846639ea2e8c5d11cf10dae1b5833886630e1419846d1860e496203ec6d100f90afe1c282be914714fc4a4472588de1c92450c5bf2475227e00c9000862704048054251824e00f2127c24f03d20942148c5af0bc20bac30a42158626085212dc29104b522763598f7724f909be13782b485f73d74386928485470a8c17d489b8b6a09b244cc00b0309225e8e4841c912b05c4449c1a91bd122463868334911f100c646446188c23c442268f12911b09dc7da488b805a4a5213fc27f04e203823b0c3f907660eb43b0472987e249dc3944879825e4592438d0eb200521a61e59213079920c607e8013039d20be19a835724fe1c5211ac3610a4d065e181823502cb05947fd40298052065a416c0b325550bd61d0839f22e5064e17a819284730a8c11c832c904b0cb40e982668fe30a6c177832a8dff0fe420d46bf8d7e1bfa3f1c5f50fe5)) (q (ReplayFast.packedGroup 6 0x155e013806d0716387454d8f3b08ce0d4c9318f4b07f21f2c5bf902d232a0db466b849906720ea41d690650afe1f3c1c685530aae3d3a3e7c71f0e3a010c3678f5d031e435403981d91cdd1f2e01a801921b603243478fc50086045c08c8d592562163407c8cd70eb701cc03392b48e6b449472d41f586aa436c5a081f48a2b08fc28387350a2a311c6198ab9232a0db42338353205a126419c8b9907521d6c02d8c008eb7152c1c6871f00861b3c7bb818f239601cc0ec8bee8d97119c59c8ad30a960c5c1c686cb244d145611f803506aa008400c8c471866119c06492dd22961afc346869118823004386872107f2405c1c691c3096631242378f8701ba08bc28a47358a0e2f6a395c317244d141e8a085068e471684017831b0921141e0f392e88a07079c283833d0952140c3914729a2822a9a391ce770e1709e414481b91d9d1b7e02180888daf006c05046c983f6472c37090628d7f129c2a589308b37166c25346698a9608ea28bcf7d1ebe045c0f980ff00263f82035c06b06ee145a32bd135036d15fe02d8eb48a730ec494b90648a2f145c11f857f06f214e2325c4f7070e451c36f83748b3313dc1c391470b3114e6709853900b63aa229ccf791cc6192c29f854b0aa63d1c7a484f71e620d4c93185391e81192e3258f4709ee195c7ae871d0cc63cc20c7c01b031d198e1a992348caf009c8718f7f1e8211dc6a7464b9ee6081435086eb207619160ec80728bbf002c604451786ee145a2c6c1e300c915560378a6f2209145e11f857f0aaa177c28b858c831f04340c7451786f2145a320c44123c210ea28bc01906aa18fc3208f470ac20c1c7a092631e610c1e1aa838b070e3cc4827868d060e42dc31483730a2d190600c8f3103eb0d540fa463f804e1c743908f5d0d22438c7bf8f7d1d9a3d046a781171c4633322efc5df0b1918de83285888c2b3dcc102895a8bbf0d541bc80191d5206a431c91ed01a2466c7a38e6302323d0489a8d4e8b1b0de45b94589867a1d647e4457f86f230ea2aac3791c2501ae0f3806a83eb119c82781f507190e6e1c391630b3107d617d868c80d70ddc2aa914109d608fc2ac8fc7095217bc19e833b03ba07bc1a885df00d607d459a8e2b092200640b8904f22961a3c7538f7721c2070c1588d1683eb08fc27585591f8e17bc25481dd03de0cec1a8806b08ce0cf41d4838b0b1207d4870848123ca0e6c2bf868f0e561cd44c78b71077e3ba41f8814510bd15fe0b886cf1eee29040e181f9156a0c5c23380190192263c0d48693030a3fd4167815687372c8c73081f78032452a0fac3170bde07d40b881f70d1e263c574857f056247a438041f7862e17bc381857f0b1907d618b84671646341c064898f02064942035ca7b1d3a29e45b38e57045a00644c781a902e20c5c34786950d1a37a436787030dd61c340c2857f044645b412c825503ee07d41cd806a8bbf08fc1c58b151bb2381c6e48de70192119c18b85df19f243842408e1123ca0efc481901f0fed177e081857f02ae1c143644555847e0ddc2aa45a384b20eac06080888aab4504254833b0bbe07bc2aa456780363b5a2aac46706a215540ee85671c563aac59a801925a9159e23385a3246a159c2a580190352263c0648ee11cca1a3c349831702e21b3c7bb8ff502ae061416781c28b471c7c39187211eee1bac34885a3131e0c5c5ba8567247a2c8a2aace151bb215546f39235062e1c8c375923d03ba37222efce9d1c0e3ccc5b3854b0476077472b45ab8972285a2bcc5791e85168e77091cb1c6d168618b8d268b372d0433f4599870e40347bd83748b2b04440828ae08b1b2ba48f68bac8b1330345a291ed1c6d15fe0818fc08af3045c08c8e231aa1159e5ba854b1669155670a854b1bb114c615c8912861b0c342224517890e45da1f0c53121450bae0fc80f485430dec581429780ee448212fc3b309560cf211fc25f047e016c1bc81e7160508fe11f838b00ca4504175423f852e07a40f781d9047e145c15083791ef235da14bc38b00ca0a5c8a0823e852f0e2c0329113052d0f4e1a9844f07a642ca14bc38b00ca0a5c1f0914103e215541a984f722aa3a6c150902d06da465419c84ab23ca09b41bc8c630cc636e22aac3791b5d0f861c5806522260f82287c3791b790f861c58065052e143c2aa914105423a6c14a8027205a0db48ca83390932127c25583a904da159c7b9869b0d3a010c36786f706f236bc631835304b2006c604843511c645bc005844709a20f840454567852e0ce41d6838b00da27b46d88c65204a403c2c9835304b20dd447183890ae2155e23786010dfd1556287838b00ca45042aa8f7922260a82287c50f0a2f0de45e240f58562049c865869b0d663ddc28b80f48aab0de46bb455180123dc229ec55d0a710a5e28782968a2f002c0de450f871614368a08064861f0c3c7d7821681e3417407845098e16070a26ec5eb05890ff602186cf03f90f5e15881710e3e1c74367870323b2061410d82dc865b159c84e431d8d56022212fc37904bd0bc62b08ffd1f9e132c1178f6107ad0a762e18f6084bf0c7417880190522097c010835500da079c4f48daf178a07440f1832d1aee36f40b8856107ae318c14e80c5211a1a3c3468fc51b723ddc0068307022e0fe40e1806721fa03fc2ab43d78ac2078c0f38ffd1f9e) (ReplayFast.packedGroup 6 0xde40a584a91f8e1d641cd819b1d3a263c703419b833638ac6ec8ea702e245c422786830e1e345c3388f77022e070c15691e28337263c6e488671c2103560f7855909d63d743868f7d1ebe45d408b81f3096612a419e8fc70a6a176c3a285c10b1242442718a170c56198432f819b01a912861bc88250296116c5b98ea915163cc42508e13131e47b43468e630e1a1f7c8b88f4089433cc454584a103ae1ff47318f4110cf49b484b482586ee209242ccfc70eb20e6a412c3790296116c61d8ab5185e2094275855903de12a43468fc70eb21c341cd83351871185e6008ab9131e2f6a1cdc3870ffa0e6c30b84b9227d209661d8ab517fa07b44c78bd684c704ac13147dfa3121f7a250c4ad094216223fec387111d1f7e1c391471fe2100431b445b867e0c1c02c87df06f2116c42c8b7e8fbf0cfc183805f06f2116c19f830700b2216455c8b6b16e62ce401383531049116e1bc87df067e0c1c02f8961122a00841aa87fd03ae219c31c84351c16116c709486797b630cc61d845b0d7d1ff6010835510be41e421a869b0d3a3ddc34886f722da0ddc73187fd1e61217e1bb8c3a90b307b40f381dd0fbe12a419d835110061ca4403cb0b1556447458c4729900e1ca458a8b13004e209622d8434900f201c0138435224a2c8c22d8b20900f0ddc55a480386ee2dd23efc1dd03ce07b43e887df1006201640283771bb12016010912506ee38aa401c37717f91f7e01083550fae1f7c83c84350d361a747bb86910dee45b41bb8dc91c0e1ff67b383db000a43623efc37717ad1f5e2a583550c7208ec1bb8bea8fa31f44345c68b06aa1f5c8f683771cc91f5e1bb8c3c8fa30ddc755475b83be4ba2365cb7f0d962daa38fc021002e02fc38f87d0890f0de4600431b9eba1c348bb8f5f22ea121c0f984b30aca3d4a183c06b060e0c6a39ac4670e550c1e1bc823f0e6a0ddc183463f990e425c64c430780da07b42508a8b095a444c7f28f3116e60d4423392630c7e3d041c683870a7e0c1c00b8ccd111e162239ac37703da30ea38fc6a918290c6e1bc806b06ee08fc88981ed1e622dcc0ef831a8aaf01cc1d3c111062e414a18dc35308ce3d1c754854b071a1c7c39081d71eee1a44731904f03f600140df429185160a1409b8fdc83eb187c215406b80d600340fa41b5857a487a04ac5570bd900361bc800c80e302fc5c9400d801a08fc036838b00e202540da835324c6141c54b825f06362de41b6902d232a0ce4668849f07520eb400d80c1204a164c3bd90051aaa0dd41488734863700d400c80c9209e3f14347811702322cf402181990b1a18743ad8cd0836b009c11f806d0716141c79a8a832522097c34d869d00861acc3678691036a2dac1b6902d232a0ce46638499093e0ea41d685e7204a164c8028d4706ea063c03982918cce472415c84850c4a244a0dac98f0fa23a841788cc6812b141c70c92631c15020e086825904da2112038c1b5047e003403880830a0e097c1a9823f08ce01b41c58c41134e2ae41df902d06da46545cc8339093e49ac06083ad23ca2ebc2c9891b0fd6174c2428417245a025494788590c7a248c46f8921021a13c2041c35308ce00d40108019019207dc82386910e420e34620853f09d63b240f384a91f8e07bc06e833d0f96105c04141b5836a30cc8a08ab2836b0a440f38c3280e32f54233835317b201c4553914117b501c61df80c9211a0cd4389872d0e6e0fc493383a9067a12a463b92b119f500361bc800d047e01b4038831b074e078c0da83871186455427b89b907f22c9c4bc8ad304be05c400d8c9f236e2bb41d68296874f455427b89b900da0e2c03287cf14663de450a431b847e0034038802722aa13dc27a838713720fe4036838b006a0d5400c806503c6230c03987df08ce03248278fc50d1e1a34349811702321c348bb8ff51fba45bc17e83bd067a0e9c832831b052e489c62b4071a2aa13dc1c389b907f21084036838b1c16280c12f8353203646dc1b683ad00e22c5c331911719f6163414b400d86f200320dac36d0ac206d4944901a8f9f0db480d400d8f9e26e4036800d10061ff2006c06d047e1f5c3ef835322aa13dc4dc83f900420064827868f0d1a1c348b683bd04be2fbc4d3800c90070db44d3901a8ffb26e455c43a78566455427b89b907f239c454e825f001b05c48db800d075a019c1d347dfa2aa13dc4dc83f91506331c72d801b02e2406c12f835106da46dc5b583ad00421f44347868d001a1c3403392d322d91f5e3ae84470fbe0d4c3fe902d0fae00842cd82f110051f5e1c389b912f21f5a401c387137228cc3eb47fd8eba11bc1c389b9153a1f5a3efc38713722a0c3ebc25f00e246da3e7c9b917b501c61d683f9118601c491f841c8ebb0e1c1fc8fdb22aa1d7486647cb89d64272331cc77137231d22bfcdcd1372372a0fac37903e9155e15e82b903e1145618b831283eb01ac11f85150a0e155c2bf866300b6009c0fa81d1224a2c9a331c57f03ea198c0138ea116720d4c816836d04be32648928e2f03b21cd6039826d021a4a6a331c54b040a3dcc34d86a11eba3ddc375871d239640ec33186451cb507d601383550c7200640fa8ea103a21cd22bfc0271c16119c1a984351bba15fc02d8b168aff119c0138353086a37740fa8005002e31dc1da8cab03a233ec6e6811921e9))) (q (q (ReplayFast.packedGroup 6 0x77c0508143067e01ac0a5812301e603540f68c99222612b40b9833d07521c7a050c0f3067e08fc02f80590296048c06a80a103da075c59c8c99146630047508e2f002e12b4062908d067a467475790131d69028619f823f00be016409180d5014212440ec81ef1c5e2ce464c8ddd02e2008400b80691d421a0434691f681430cfc11f805f00b2048c06a82c7032a2e346008aab179a07740508be0832b0cfc11f80f300be01640a58123004e0ad40348107032a2ce46ee801704b216f4750419580d2041c0ca82c700be016406a81dd04ae37045058e291c5a096412f865d08e209b40178465108d0ad601380f3067e08fc02f814b024603546348c99136e097c25481dd19260cf40b78683075a449412491b71935095e158810700d2065401382c704ae02846ed8fbf13723e241098eb71bbd095e5858b37224a26e459d424980be325a0b7c05f18f9048e1bc8123049205bc01a875a849309240b781ed22262bb2124c12300da0cfc11f80f302de07b410c80d5222605ce0b981e900e625e45b586cb095a49ac19e901316f105ce8898ad282df0cfc035812386f2048a092c3a90115048e0798123024a351c5d789d901aa315c02c8aed029642344ed8d55040a47f48098d58824b07bc02c81dd03da048c06a812502de05cc5d08ba30b662e9a0b9c17319da07e44ed8cf682e703cc0b5898f0c721a34686870d137234148b88d0882df2e14626816b189d049656d8add1ef22a8a091c0f300b2048c0f481ed03ae01cc0928069020e05bc010801702e630cc8fb80c5095a1a3c19e8043211d05ce0f681e900e6041c0348195125a075c0f6814b142a396c73489db23fa08148098e6e82df2c9c4968ab8824b07a403980d5173224b464341238296016406a812502de01a409181bb03b201cc083817307fa280c29a81951c1638644ed91fd040a404c70e4173820e01a402c8b17157225e400d8259032a2de48fe83a9202602347758b7e824703540b7806902e6005c0918bdb112a2fba091c1231b9a07e44ed8e0a82e72c5c5938ab9003605c484b8027240105be5cc8ad318ee197c66386390d06335c94f8cd0824b052c02c821903ba07bc1f080690736008400b8125014212a419e83a902de2f3c5ea810723ee0314811416f83f2276c496822c824b01a40f7812517962f8c08383fc824b048c6e3908d13b615fc7c74123802e01a44c781a9112618e4347868d01a209240b9816f00861b3c3868125024645d42dd82b50e821d1c39786f904ae030c0c3808b0b3e126a1cdc1ef00b20774334839b154e2534556801b0cba041c12c8ab3157a0f5c2a9907a873701a401390970d3610b41cd466980d207bc02c80d515522c244af8b1b04be19740838259164209b4595819508ca2c94238884687c3052c02c850303de077406a86fb0e8a0f843ac8b890cd22e6a3acd1ed125a31aa1f0c0d503ba1d140f791550eb20f845cb868d11222e4a3acd1ed03f2198c07a8c6a8e8b319c5c58c810c721a0c644915519091bee5508ac3125a2b1a33fc1a901a119c631c8cd68cbf2b4c63b91ed190d18ae7bf81191b1903ce19f830700b20de407941db8ffa076a2ded1f7018a468a079c05f06ee03540798c551a2e353c57481dd1a0e2eb40fc89db1a8516ce00b81710b6503ce1bb862b0b7a197c03480f316e63aa40108017112a384c0f48073020e12b4798833d23ee03141d4902281e70ddc3388ab503de02840f68de7020e0ac433f80f30d1d19fe01091f71c0d028600b802100d22254050467183de19c433f86fb03da376237dc1f913b607b4703467f802e009c0b580a181421242338cb35125a2d1232fc0d5192a33340f78ca3125a2e52315c3770c5607745b98ea903b201a41bb8073020e0ff40eb8e128c570ddc06a81dd199916f67158e6303de03546418b2300d238dc08383fd03da37221fec1a907fa263a0fec01b0226096444c825903f916ce0d4898f04b23d8a271c5b30679116e1bc8bee87fb09641fe868e885b006c69143e19712263c5504195804e0f8206ac0d525a20652047cfe3195601bc1ff8059025605640b080970836023c8b981d720e210b485e419581aa4ac41bc819501aa3ff42568588832b065422d80d500be346c60091531d5e1a0c750419581aa4ac40ca42559f5a42ca0cac37901aa3b2c19f806b02960954271845b01aa269c8a98c41032a008401a82190c2e1a3438690b3186509561bc80d51d9609520cac19502ce1bea12ac4e3006a03541c5821900ca116c12a81bb23da425c0f88f5d076a454c38e918d1c32387c22a867e84ab138c01a80d507160864032802108b60ed47fe9153093209540ec8073014633ec70c86831c15028e31c80a284ab08646e68e690c56080622a859a8147006419181a91d7e1a3c34680d1049205cc0b786cf1eba1c340c38f5f22da405c12a82010b7a028c137462b83e2463473844e386f2138a2edd02d00c9138e10c845b01aa0e2c27180650096162619f806a89c701648a984e316f114d65ed81d717dd138e55c8aed0d062daa250c1e712c6128a22dcec901a90e6e4968b0c81ab0cfc1838059067e0c1c02f80d503870de41a9835510962daa06ac37701a9066e70591ed1cb5035641284a103da077406a8b35162a3de459140d5867e0c1c22d83790296035434681dd03de116c2ac81ed09d6) (ReplayFast.packedGroup 6 0x3efc097919308b631240098077015e03ec21f84b3201e180483284971f2500361009113067e048c10080590019080609180a1013a0ffc06a838b040207b40f781dd00ca4314116855317be14ec5f98b9d0b662af2116c0d5013a048c050820103da43841ff81ef03ba092492483b304da0cfc8f2822c84932f645cb8bed156e16cc0db422d849208b41df908d154e2ab412c855911d108b65598be917aa16cc116424995422e4c01083d284030e2c032833f024602841aa809d01aa06fe0b781bf03830de462041bf86f2069e619908d157105be1bc8b98813b02740d340a3a282030a04ec0a3013a07b405d409d81aa048c05184ff013a0284870838b03ba01941ff924902de0ecc1d681ef09d607b401388dd037e14fc13781c104920e6c59b8fc720b645cc34780670859070604e81230142028c1ff838b00ca431401780d503de07b492483b304da04ac19f8fb1092207740138455038205c41008259077e239c20b8fc684df13ac1ff8a2709523f1c30191730b26095600985aa84032b14649801921663f1c3878a4322e507065858c69211a375a0b7c16f1c5a2c648468e28837f048c1ff90c5005e03540f781ed24920ecc136849121c213ac27f81c104920e6c74f85591f8e096423281be8383035409181ef076609b424884eb07a611546498dd704b215647e381bf882e23aa04ec09d034f048c05080a307160cfc06180590a0d030e1ff81dd03de07b446e850300ca0dd40928388813b048c05080a307fe07b419f806b218a016487084ff004e03540ee809d0aa6030c0d381bf16fa0d4c79c41a7804e069c84b869d0dee42cc70791ed16dd069e72f908d1655030e63d8ad723da322a04ec123014207bc0f6833f00d60ffc862805921c213fc01380c3034e06dc0df909703f21a8494686eb04520c641658b7d013a386a0dfcb250afe39b472c84650b35069e09180a103de07b419f806b07fe431402c802707a608b40d3909703f21a8494686eb04520c641658e0f013a2dba0d3cdc71642080472f40c382460cfc0358059004e035406183d315a2198c8f68c8481872b3463891ed1901028e05191130185066e35081f9230d030e05180bb80b21622051c0270246028406a838b067e019405181e903ae04941bc83d7033602ec0618b7f16d62de422784348187075c00b80c31e963cd473480c52339030e0eb8027211a396c79d909703f2152c21a869d23561bdc211916e8177075c01380bb16d62c9c5bc8255212d02ee0eb80bb211a276c0fc8e688177005c28981e900e6075c72d8a8114fa425c0fc869b0d3a3f0c7bb86910dee030c05d81a122ea069c0e081bf055e122413743d7804e331c31f825519a104968498471025e459405790fd087d028e09180a10716019401380d506f2028c1eb81251bba2ce47508eb50032449482d908d018a38bc3478eaf03b2010c84991fd00e6019c1d483e0824b048c05083ff0256009c19f812516fe2dac2a58205086a0f4c8d5844716f2187c20c812f1f6210fa092c12301420cfc00b8125212611c47df91fd025e459403380af087e0ea417686d100e6475405c90d91f861a3c10280431c3a0f8612c808a824b005c0138123014223741ff838b067e0e241ba83e1024a38647a591251cd10f861ff90110396487c845811702c201dc06887d50352280a1ebcc7715a619c464c40a386f2048c050838b00ca009c06a833f06aa0f5c051819b96723a848468eae81470cfc09180a106aa028c0928e1916f247b47344125824a2c5c7bc8b26824b42340cd40a3867e048c05083ff06aa076403983e11c322de479a801903520964051898f018a034424c868f022e0cf4021812501f10f860ec8073067e048c05083ff02560d541e7802701aa0f8458b8b6b04b2097c22783d3077e09b42a988e708fa2e021f0c123014223741ff8017211a2a0c705825f231206a405180d10932045c19e80fb075a41a21ebcc7715a632646638cd120fe263a092c06702490d56849915508e204bc0578528860f106c1d691b082470cfc0918059060d048e1bc83770246035419f830700be07b461d8ea9199a2dcc0f681d71e62398c1a9c1f913b5048e091835506a60ddc1bc8b6722823cc212bc62720c9048e19f830700be0cfc183837704ae048c02c8ab48247095c050837717fa0f5c1bc8c3b01aa07bc0ee81230fae1f421ebc37717ae095e19f8257060d0e6e6ee90e11bb50bd60ec865684af017c12b42b5857a145a12bc37904ae0ad417a891503ba20143e842f585ea0ddc7a386391c250bd606a81dd0d16081431c837718e6276c70342b584ae016415a8b3b1672077440342b5a59e0774394880284af028415a8257226a077406a8377199a3d048468f30813b005c4c781a904b20ff4347800b0139095e17a825712290bd615a825706ee398c0b58e12856b016415a81dd259d0ad602c92cf04af028406a819583de048e275855909523f1c19e85ad05ea0eea050c379014103ce19f805f00d5028605081df067e01ac02f80a18142048c5d281230142346c0ca802101e607b467782571a3226e468e912503ba33fa12bc0a10246065406a8c51211a34520cac2570142065402d81ed15d9065619f8123014206540354257824602840ca8d1b03da16220cac05900be2b7a050c379014105ce80991fc814302840a1833f00d6)) (q (ReplayFast.packedGroup 6 0x5c01f402b805609a21e2c289078905660f68158878b0a14107829c80eb01d41e24435847e3652212c2510e7a2ef2207c40f11ea234416988e48847108c42a882b043620f2211c423043e087441344239042088441b440f90ba2134168884287cf13045a4893d0c86242207ec06f242203f21ebc06f05c10d562d68f9685c3484407c41958f0220641f3881e827b304409e890f1146193c48b415983ba05648f98195182e37bc8a08b4f1c7e079c741884b23d904ee09d84a2855f007c207419582b20d544dc83d703de0abc6fa8bd11bc2079c6e9819519e607741758dc2855f0d540f783d7137245040ac82af167e2d4c55781e7165e065457181dd05d62c72157c35507ae05640ca81dd1096079c00c89b903de12a476481a7084a06a41708423055d10967448d1117ee3a146478127018a3f12211c1a9003247b406881271a0106560f384eb06aa15640f784ff029645042548fc703ba1c2c0ca42af980e0abc61043d786aa26e427f814b09d60e1486883fb0ab20f5c806849d034d0abe18c8553055d0d560ac835523e624621f0c0bf003e1dca1ebc38509d6156425e8ca486ab47cc8a08159245647cc0ac81e706ee3a1c60c86f103ba0d448f68e4285c3391460d91ed1d110ad62488259171901f600f807c855f1154476822a84eb1b0c36086b31eba3eaa12ec45f0182093212ac275065508b60908054837b0ac408582e124ca1c020cac55909d60ffc0ca825522e506561ff83d70a2105660f381ed001a13ac15a81950ab207bc0ac80cd144608b474a83870ffa0dd420081bc845b00348a0815916623a441ab8021056a1564116819509d60cd422483bf232e1c4c38a81170e6e1a8c5fc84252146187c689850506de40aa0acc2b5032a45040ac84eb03de0e1c1ba84010ab240343fe833f22c206f612e885882b3143400682b5032a07bc8a08559067e13ac0ee83e1004e0d540ac82ad055e425c0fc869b0d3a3ddc37b81bd02e22c446ff83351bf50abe00684231b89056603791e3221205641b78409080e46148b082af219209d42c984b90381108e0068e4b1c9e2c7c21a842286ab003403f835516be37fc0b58e4e87c300342308bd2856b003415a83e121c22fe45e9846107fe43846138bd317f20cfc02c8199177a07bc5c8807f04b20c5c0868465108225741e78c23077e2112232c26d0b6a183420e43e1856a00345fc82b5001a2f4c27582b507c24554230c00d1562309c611802108b70cd421ac3570e2a1a5c25343e1856a0034275805922aa07bc03f81dd177a2ea46138be7242a114c61142b5801a0cfc2758027056a37548aa8e9507c210d459880191d22452c8468d7f011e324221ace9500b235fc0cc81ef0242438c648807f0d3e04347fa8b4d1d210f8600682b509d6455474a80271a26428c34d869d0d661bdc1f08b31066a3a421f0c0591afe07bc03f924503ba389a15ac00d056a43848a083e1004e003422d81990869116e013800d067e023c21ac1dd08b610d46fd445b88b6425c34e86f7109645c222dc00d163e423463f443596b6392c1fe8cb8856b13ac8a09155001a0ad41f0cb5f1bfe3c4c1ab91ed03ba393a15ad141001a077415a8355801a0f84013800d06aa428c34e86f705d6108a1aac00d06aa340a211ce4b066a2c7a1f0c3e119e90ff600c807c87c30bac6e24251824209421ebc60d0c064a048b94249804e09221e9c6a3212d0e6e95c869e864326fc4de8592855f01bc85f422d801a3a4c0f68dfd045a3092137c45308c103fe15684c480fb06a486a91e700fa1a72041d229010603fa0cac00d04de0654749800d03da0abc6fe42b583de01fa157c00d045b07747bc8e4c832b09bc2ac84eb001a4504190819516620e6c74888d5211a3a520cac321055e065415a83d303ba08b21e9c027001a435434d842d00d20d560b58ae4856b1564275838707360dd2157c1ed0ab213ac15782b511a906560ee819480fb01f401c432183da00346488c6f159605ac0ee8c7e84df0034612800d03da0c848a0826f17f22f4c5588ba903520d5461142b5855e100415a439b89520cf41cf82b486ab01a40628e7506ae1aa40204321a28209bc870800d1562309c8468c22856b12a47e3917b06790abe0068b111bfe42346fd426f801a2e42124d26d214508b60068c7f1a063d5c727419b83364352100c1f92375070e02186cf03f9070629b8fa3041d06fe34c8f5e834f156c3e5416f857203ea091c4ef21a503ce1ff8ff080cf019c84940d588fa0ffc86b841b0cde0eb4300900520ca164c8c484b9092e004c8b940c39626450470540bb864218b2051c49920e502861d9849f0c99027620482b4810706bc0bf406b880241948ca400d801a077c079800d801a0cfc0e18059222601aa006c083013a00348a084868107048c0508083001a02741c5833f0186121a041c00d01aa0274050812301462e3419f8059047e0ffc5fd8379180207b4870924903de2f345ff83b323ca12441df80828147048c050800d013a03541c58065067e2e345558bfb06aa42345ff400d82460284006838b067e028c0b79113017505be09180a1013a03541c5833f00ca05bc0f481d7024a06fa0b7c0d5013a05bc09180a107fe0e2c032800d11ba0cfc1bc8ab9134e2f6c30b8c471866069c010868d04be152c35f81c10e1a08ec22384652126) (ReplayFast.packedGroup 6 0x20e0c4802d21360164972836d06720ea419d849f22260c1c33584250a8a369c7018cc11e2e04840608453010612fc93a84cd194e07840ec807f04b204343958515a3f60222041cf1708a629d41b68339075a0cec88983bd1f3225141e586bb002a00ac14180b31a7e123c0e48082884b0db48898339005a070484d80590676126421284bf24ea12cc2668ca70a2a358462f8da7040a0c9428e8d730ea21d5c0ec86cf0d4601fc2a88c088a2b04840f081d900fe0c5c02a82051c06330427dc259021a21220f0c213091e0f4432382a503c110961b68339075a00b484d80590676444c7cc89450796005401580b3091e076403f895d084a35840518da6884b048418b8880860f12046d08f111e3e03941378545035624dc49283dd125d0626016909b00b24b941b6833b0956127c19c9113177a2f4c6118997184a30ac812902d0a8a07045c8818924ea12cc1928be703b201fc086825910b623a41ee88ee8313308c229833906760ef47cc89450d7600540158ba920e2123a04ac05906f6026c0c4836d0672479419d849f2226025481683b1090225ec5338a691bfa3bcc6d08c25077e114c31b8121110e3de409c90b11c99025604d818906da0ce48f28545067612ac24f84992226025418383ad084a3bec52b8a591bde10d47788cad1df24194326801b024203043008625122613ec71f81f90e9a3ea227dc1d9057a01fc28a8d2e884b0db419c83ad07520cec255849f0932444c04d84fb1b52278c4f08da71ac2367c62f90650c9a0efc3008625122615640ec82bd00fe09b4212813904b221ea27dc1211efa1a6c34f80430d9e3fd439b84fb1dd2156a1f9c453018205541f9841b062a171c33b848489f7076403f84fb09ee14d465c89bd137e330c1909267204a1804312911118a514d60c7810d169a37ea27dccc1031e380a183c48112f63bcc6d08cbb077e09bc09080c1110e1fdc3239198812b12ac24f8c2d177a308c4ca8997184a2e4427d8c2b08a6409432683ad0d760dc48328ba90c02189404a418986da0ce404d91e5060e0dec0c444fb98460efc60b430786da0ce404d91e507520cec255849f0932444c81683ad060e13ec29a8efb14ae29646f78435195a401481290650242189430085ed0afe38fc0fc90f3148115fe0ec82bd00fe09b409c887c8a6b14d40ec855b228635842accf791ae514d603f826d0a6a35846cf873b18bd14d6013914321c637ec65c85350d3513ee1d684ab093e30b45de8c23132a265c60b8b91077e114c832864d0d76189430089131752218415c922e860f0e2418384ab093e12642ac8a5714b237bc77c8435204a4194090837523ae13ec71f45598ab2084c2ad83bf119208148a18da68ab737ec7bc8e4a8ab3076403f855913c6278481282a88ab3009c87186150d36380c660853580861b3c0c743078956127c6118995132e305c61583bf20ca40941ba84fb042622d4464418989020c1c78840a3840a0db465381a5044e084437286e30012000436786f50312028c28e452986da14a465391f1128a49d426491948a5313648ca451f923e1fe41f78934860f3684779826f2565070605a82370099064e1bd8b7082ef40140bb409b860e064c04d800d03823d345278a971e16145e23e801106c2106419d841b075a1804832450786c212f41c292f50469138607281aa8327026c0c9809b060e13840e080651e6a426c7a5854b06ce36e423385071fca3862283cc411e9608146dc8507036e0c5c288805519a204640cc8d548a2340ec926872a8a0f31047a5820503b239a410991cb23ae20f436d814721f114162ef92b489c3026c00683791e150c1e960809a8553403c1ba41c186f2026e74a8f271e464afc78981c100b2309c5af801f01360aa4792854520f2084434e81a90d2237fc7f28ecb06a2416c65e42a9836e309c12f8e9514da29ac06a8d3b0152393c0f882b122a2460c77a40a988fa097c8c4828f01520c1c83341c19e463c4c74a8da303823c942a282a916be03242708dff03d23b2c0db8cbd01ba04343cb44e19e2603242a28019035208ec72781d9036e0c5c11586e50dce010c348904f031a3bd40038ff7256a32f2154ce951e463c942a28da31e26444c1b6902d1bfe0ce465e83a90182309c10282a903b206dc81d810d04b21b7c37242a99e4a309c74a82051e4637fc19c85451c9e084c7bc91a90f9a3bd4259828d808a25141a641c19b463a540328f1304be29b4535911306da40b48ca909b1bfe309c19c8cbd093e3bd47bc83a9075a006c06090251c9e40142c9877b0c4a18048888d3a81373a540f481d91bfe393c61381a900323de400f84751dea479c7928c27003e29b453584bd070a3dbc11a83610e720cc47d18533016e003c7ad81c10c4a173c8c484e109ce06ac0d2828d055200e404d8f13018a32f2281c61b066641b2277cdf91d86096465a44c586ee3c1a260cc050c6617941ba44b983f222fa251c32f0e46241a24ec17104d1122624491ca893706a48df449783f22ca2244c6e10a3d0fee8e79292859f218c47b82cf11d50dbe1b78ca480d7100c035429787f60a5a232c3f91315056e0ad88c088ab162c22a43558b820d52137c42104dd06ae2e281aa85f3192417c403f86ae00fa118cf9501b50676118819c80eb100403a44558b0238ea008c361002109a62a48732807f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73e2e1834c835f0d9c016805907fe07c4838801500523e6403b888b097e49d41b885c3097606bc90f81cf04f7191c13d41afa1360af415d90990b2606bc2e68607194e059433b405184a2014214ac103015107860818453015309d49194083820245f2015c09b01060aa4527802b0152078402c800d047e297c7878eff222637dc1b6825f205a465419c8cb3093e0eb4060926b204a419469a8601038201cc13681f1062e0964086878720e2210415283d08383016405682b9227a0702054c02b0552293c04d808303c200347878b55052a37dc00c8eff06b202a411f80c9255e3072054ca5f183a18e48f68f0d0152391a14ac00d16aa094e7658eff03ae32cc72383531839093e7ae861083eb003478241e18056020c061c00d258d00ae1548a4f0136020c0f08035005a0d8c19d91f100b2444c84d802b221a19ac1d683110a520704061854b052a3cec6238e1d1e9e2a6c66b812120ca030493586011ab202b403981f104b2043483888130f0e191c1e840ad8572487c84582f7015a1762061c33f03ea105c061824f00e607c412982bf062e048402a82051c3a13ec66b42bf98c635a46de8259040a212447888b905a6071c46b425397322f1427d8bda849f105c1d682c703b2084c12982bf0242093c10288c5119a21dc1ee84331191093e54d8e6f20ca07e412742bf934e311c5f7906503f6093a129c9e9178a36f48328205049f174c45c88cd09e2233a061c2bf0ef230cc6d780c3040a475c02a8e5b062e19120fac92503ea24da015d09b23e20d8c016833f060e120429483d322260cec2d88035124a24dc1298fd1005607d647587650ed21c641ae81f507ba251449741e18552293c041809b07de01941b0833b06720eb4283838d03c2152c7a78a9b049d0e364bc824f1701078628383ad22a20d840f0842506b224941c6847d0e3a3d741cd4425884a0afa0f0d151088e113c0f084259866126c70543f3a0d613cc1c283ff1fe207a4837913b0c9a0a5a1f7c08305520d847f283390a0e0ddc5b98c3b1c263cc47a383590c710f4e2a589608737312483c8f4e86832b4c5b580c116050c4e0628c628623113c22b8dae860f112c22b8db4857f141c79d42a986f2020a131c5770b09094e4928035077607041ce88eb125e1d941ee871a83c32a1479f8a8703c107d6492880107de24da0d0cf6f057d063e53782628107026c0418a71149e3cac0d08da50552063c77b8f1508a60efc129836d232a097c24f902d067230a48128cbf07520eb40908f7d20ca1a7434f86010e223fd439b81f507e5094e77b8f15077e369478e897d1851063e1298e011b4a47448f88499075230a4090909b1e52362c34d869f00861b3c7bb8ff523963944183910d03b2063c65f43079b4a3c542298f1d055f467c32242a983420192129d11304a509be90880a684a736945b091511dee3c5419a908d0e2632fc7fa8ecb04a63c72130c0bf0625094e0f483a700fd068602c80831e56026c5b082611c0206a400c82531dee3c5419a83570e2a1a5c0d08c2884a7293c53885171e3a2d84700801903520d8419d833909323c54283844918523ca400f831120f21a6c34e869f0d9e1a4439b81870072094c05c83df018a109c65f812704dd098604d808322a23bdc5b081d71ca23c5419a87150d460982137d2991a79098684b8c28834b07e434240d587363df2051c3dd1011020e04180a306c20cec19c80650a0e03541d6826104de069423a8a7514e6093c79641a5a2a20d840d281a9251238144fc824e84df265c6168995049d09865b2896d12d6093e23e81e18022090c83240d5a2a207841bd80d4838b004415440d59bfa3c7c0d484751849028e041809b04c23f941a880a304de0c1c76581d701aa3bc460b8cad1c7e007c86a812d8d32416a06ac1d701aa0cd4846871517220f4c63f40d583ae097c0f4807f1fca0d442568f1914ca298c6118cb91c9611f48c181f9002e03d415682af1a6e487c84581a501aa04b40af81c5049e18ea183c3411fca0d44137802125760cd438a86a306f6075c61290d51c9909be5a78b5b03ae2ac44338b1e814712b419e83a91fca0d44137842503d201fc76580a3249e0c1c7788cad08a6043439586c30d8a010c34889d6860f116c19a83bf0e261cb4183445b9d96493c65c8017255e308a212c26f06820cf41d492bb066a0efc389872d257a0c1e064845307e109be19e91e5169e2d6c57d83bf03c207a4765807f01ba2b2c08680950f210986041809b04c209bc18384251bde37ec5e98357211a0924637815d19e9109612f81a9084a3bec52b8a59182e007c23a8ef90152035471f8d2f02e207e43b3442583520084230847508b63c645328a630ab602a478b4307a4ae0c1c1a0c37b1de50c1e010845b257503f615e80fc84df2d944b68b4f162225ac5ad83bf06f62d7423e8ab1004e3de458f80a916c615147b982050d361a8434e91ab0e961bac37b861f04520d0418a83510cf6445419d4261810601920cfc10d0cf1024e1308093033e06e20c7c18f00fd07861bd8b5c831302e425740b58372139a04ac0c10129028e57d843518be42346cf4095a49e2d6a041c09b012a14a41bd808280570ce419d80b5128e3e4400a802b03b2123a041d09b00b2444c0c480831fee12046d08dfd1e3e09bc0908545040a222405184951195) (ReplayFast.packedGroup 6 0x131c26689610a9603ac5ed8c3303520d64455450984320e2c29f8553005513c65dc803d24b62ed2276c1ed03ba04521f7c1d91645048e1c183f906ea13b40918471218a229c7ed83ee831306a425381890081121e1ff855488970ac408c854d0d36439c00480070a110e161c28b4515fe040c57443858896165457b430986f62d9a159cfbf23fa11c41fc83871fb617fc159872481eb03d4184800d165e0de48f98b3885674554279838523fa11c47df87d50bfe0f0c15943ef87861f52184c0f507de0e2c1848159001a036c1bc81791d150c26006830917ee47cc2434309801a0c2427881ed127d13c600683091d1a007c1bc8e8b03ba156c2788e2486131544184455b83ba04ec4f98a370ab344945054309a2a20d847fb91f306f23abc7508ddd0a3e3264184844f06b203140ec92af092210a46c3825911c2059c3e941c586c20cdc0e245518716036c25043099d6a3a847178309193113c600f8207224a375c4ed8c68894347cc1c183f906ea0d847fb84af06760ce424f806509fa11c42ee87da82ef10240bb43ef81ea0ddc0068e8706f247cc7544179846a0d842e283392026141a07ac17901ea079c1f742f1801a2d5207ac17906ee0e2c06d82f100be078c07a8159094203741bc8b0312f22b4c0398b6b157207440868b2709e20fcc576811900d20ac4771900901d913c60398ad30852151c58b44a1871605640f1805f09e24ac40e881df06f22c5c581807315da2de435c8b2681eb0ddc0bc82f101ea4544250454784b2043406087868a6b04648eb44a18942078c214805f01ba079c1bc8b1715a60d040cf80728943017c1bc91f3160503d606d837702f20bc40f184f1256212840e8837915722dfc0398b7915da2c9c10380f487cb04644a742f186f247cc5b942db8d7a12ac23e833e83eb01a400d8259020e3edc35a86ab011a0f94042417986ee0b6c29a838b02b2144c06d837905e207d402f81e3047e01cc0068cb3017e04340bc8d3513820e6a0bcccb303c601cc02f83ff02f2077c1368df704b203743c342f18716056400682f11e0914d60d082da885b427c2164179876605e420e4517817e032463844e38ffa0826104817688af040c08c90e7113a1a6a214c26d0766138a16dc37705b610a4006837908ae079c7864457801a115c0f38c1c88af017c006801f08ae079c77f8cb3062607441ac8017233a391a22bc00d1d96079c0e88df7224a391a214c00d06f2079c782413788ae10a205dc0bb026d13964e08d5085b70ddc16d431d823243b488d42db81b60de4272805f063a3fdc06e82da80e3032403842db83c6017c0f383611fca097c039831318660cec19c826d06b20b6a18ec05f063a3fdc06e85168a3f006400b8c768a2f078c02f81e706c23f9412f807306260cec19c826d05b60d64663819f1c150b6e1d683610fa6145c18887ed082e1fcc16d878c8a2f0d841c183f9066e0dd483291630bd21fcc16887dc89f7040c76844f18706230a18ec01f00be079c0e881df063a36f2272c36123e63f947a38f311876384c1ac801900be36d4064919d03a2398a219c019002e31e220ac339243e1bfc6f1908b0866003c20a41a181b6068225dc69121b112be1c18361066e12961b083830ec20ce2230c12f243d0cfe008841b083218041d6833e839f17140e74311862211842338db8893701a40838259149911861888f3488b714fc2a3809a82df1014097887902de0af40f84177a1fe12941dc8177220d112e088810b00790aee15d82a9018a316a212cf990796101c07c43fb86f62dfa1f7c00d06f22d5219fc33f0b250f8e1c1914686272524064831287b712ac8328ec1201e0f4e15e883087a337ac3a743c781ca13f218ecd77224a35a2104c3b10c6106b618e86dc834306b41c28361066e06820d6c561070e0d8411a84bd066e0f1c1e18f6f0a663e8c31781ad20ca13920d0c56106c208240d0439b983e056460e438d86c20cec24f8339046a141c3fe81aa86e304442268370860b151430a430186020c149074371824221c46c5434f89aa4742061d141018505d61a78f9902e90d761fd90ca869b18148e481ab0b8649d2051c51f07be028a15fc4511249090e2fa85f7181906be1ed83eb22dd05065fc81271a25026e121802b013600bc06d8e970282361c15f80651d4228cc0068e8b005a0d8c88691f10cd6474464c83ad0766160c93585931a3618041f181ae82833a5c06d82bf00b22ce4600800d003e3a2c7508359069a346c0a0869d0d22416c7fb8c98869b016459c800d1d163a841ac8c0108fa28cc95883ff21ae482464c83ad0766180400b80c52276164c75a919d1c5e0cfe8329270857f245474b4243848600ac017809b057e0de419f41af838206ba19fcd7f17f20cfc74180651d22114c5fc81211446036c8f8910d0cd60eb41d98c912276030474c83e31baa475c71381d9092206bc0868d7b1a250cfe6bf91431d210afe1bc802b057d0c1e1b083068487026c015802f06f2090a183c5070671090e02c8b3117f2090c7488a2301b60dec749847d060e3a0c12f836100220cec20d849f0c0226a2183d08d049232449588d1284873a4451180db06a20d5c19d83391d0616c424f837b1d2611f4008824313510bde005808a857f0dec74942bb81920aa66c08b33017e324a152c47d241204ac30083cb20ca)) (q (ReplayFast.packedGroup 6 0x346cf45d3801a3c622e7c00d141d17360068c528b8f003468145bd801a2ea22ddc00d1a7916ce0068d3e8b57003467a459f801a34ea2cec00d1a71166e0068d408b2b00345724589801a34ba2c2c00d1a25160e0068e4a8aff003458f4577801a389a2b2c00d1c9915760068e3e8ab700347274553801a39522a8c00d1ae5152e0068be68a8700347294531801a3be2296c00d1de914ae0068cac8a2b00345a74511801a37ba287c00d1de514260068ef08a0b003474144ef801a2962270c00d1df5133e0068dfa898b00345ae44a5801a2d9224ec00d15f5122e0068b5a890b0034598446b801a37fa233c00d1ba9116e0068e04889f00345884433801a358220ac00d1b890f960068dfc87a7003463743c3801a380a1cdc00d13f10e2e00689fa86f300345c84377801a30aa1b1c00d17790d660068c2686a700345e9432d801a308a194c00d18490c8e0068c168623003455842f1801a30a216dc00d18590a360068bf884a7081c158928d00a508fe00f812d20f108568078492839f15ec27040fb842a10ea075c621005d030e00680591afd014601e810700d21dc47db86cd0d6e302434f800900a101e60ec8ed880db0304282404d8aca3a3a016d03b0f2a1b8a006c00d06f201b40168513071601341cd406d809a0de41c5802d02b2003477f838b005a05641bc800d258a0e2c075828d00b208fc1bc802d02b2003452f8e8b00da444c6fb836d04be40b48ca8339203632cc24f83a9075a193428480c1003640941919065200a34d403c91c9038101e6146838b005a056416d81f10a5a0f4a026c02d213603aa016c253018600b4146804d03b201e2026c04d05e1030e88980ea805b03ac889804d005a0de479d402d851a03ac02c80c3205a0db419c83a9009a00b45e38c0317ba2e6c60984670e560964188402d81d6030c8ca836d06720eb4146805900da40b41d4800d01f600b40e79065093201341968e9b25920ca4060801b06460304233810d04b2022435786ab0daa1b14887872b1dc638c468e834f822e06d2196c0eb00b20134287432986f2387207dc0eb051a0164026823f1d1a3b0c7808cb509de03ec188c0c1021a1452178c00d25950136006804c85b70e2c07580590651068e1d983ad0ec2164c3008912809b03ac8a080eb22260a3402680c301d6016411f82db00da0db48ca902d06720ea41d683791d16297c77f8df719663074102906508ce030400d8511064601cc69a81d90572487c7238191822e475a026c0eb222603ac0618363005a073c1c5805900da0de40c884a503b20bc4188804d013618f4377832f090a241a0c8c1f100f303ac06191f123a20e2c02c806d075a0d8c01681cf20ca127c1a68667002a01340c88484802b19ac886802d06c60e0c7eb834906ea068c2f48015082a01e2194c09b0c7a11ac24284a2826f04dc2584323982a47ec1f242db8a96150c1298e8a826f3b6c88740c3826e030c0754137826e094e8a080ea826f094c16d828d06ee0de47a38ea91b6a3d041c58c3b1b160484026869f01361cdc09b42f18716116a16dc0eb04a601b404842a58c3e14c2146c05b01d5094e02c80ea832318f404d404d81d60d8c19c833b005a0d3c263828d009902461b1802d07060d241e18fd7039e0cec19c848b0b6213342c983bb009a451c0488191034503ae1bc80ea846b08d43b58178842306a48dd4201835208420a5c0e5077613f426740fb801a3c047618735196903d62ae809a81d703ac07d82f1001a07b407d80eb161e03ec0758969071605645ab814b01ea12a419e837716a207bc73b81dd167e0cb458e849d16b103ee07d8201054a03d400680eb04a50a9607a80eb01f608040068df707163bfc1ac82a51e1a0e6c8f683231c8e1a4427b872122aa3c2c284912e854b0d6400686391839080600680eb258e03ee07a800d01d60e2c0ac820101f629840f6813b03de37e421984ef0352298409d8cb50de2077478083511c9203140b891ee81f703d42a58201001a03ac37881ed1d920d440ee80fb054a31b46e1835317a10a962a5800d047618e45f24201801a03ac1c58159098a07b407580f5001a1bc41a883771be618e460c40fb9be208ec72040eba2a247cc0758201029603ec0bc8b7e81f703ac8f98ab901ea0814194850916f22c5c1008979029608641c5836100220cec19c83ad01f62c9c24491d7224a01943108127003a2e041528aec81f7052c10080eb23e6097c1b08339075a25e419d849f0b263fdc5698011157203d4102851316d60ca45bc844f0a122c5c10c838b03b201cc85d82590a2246045818aed057a0b6c07d857102c223aa194c0eb23e608044bc814b01ea08641c5832916fe05cc0324329840203d40a582190716144c2504201a3e64b3c075d15101d60e2c07a821923e6052c0bc8ff709420ca2075d15123e603ac07a885f003e052c1c689610a9614ac1ac8e0b1cb606a4100454d8a9a03240628c648a9b332405f8db08a5718e42ce40eba3e603d40a583611fca03ac0bc84af1fee0ca62848329003e14ac7a58f3b19ae0d642278a3c8a57007c83c91bf0d3a06a43488e0b23ee31da194c50917b630cc1948b9903520d64062852a81d70d8419d8fe523e603d40a580eb071a03d442f89610a1246fc0d4859c81d712ac24f83610672052c1c183e3066e06ac32583470966) (ReplayFast.packedGroup 6 0x6060c08c5a83173f3c0c54225a3fe01740c5c0dd01673b9401b837f07f20dd42368fdb06720cec1d684d120ca0fb42f18fb1016647120c3c369011505a60b48181047e2be40a08b00830335f416a8af482d3316c62e814118c1058693286a68247018c04540b184b20bdc0c5408b86c610d4045812300ca1bc42f486c10a8a0d8c1028fcf22260ce419d862d08660ea424c801b1ee63de48bf869b0aa21d2c02186cf03b2140403f82d905ae02c2091cfcf004e177402d849d06ae18b406e80c520b61a3417d82410fdd022e1b1808b06da0192045c351086a009c1b681e300fe022c95881d1007a094c2a8408b893a009c2ee862d20b61a347ae912d008307442a8400d801a01841a886f106a2010402c805f1f9e454419c833b075212640918311065a0de414682f106a6005c0628545035208ec2a581d900fe09640c386d30daa1ab434a91490115048e8a8805f00b2048c24c915102c2007c0b4820520f21a6c350869d0e961bac3aa8691036a151423a85010ede060411481a908fa190c22d41b58d7e1bbc28f80c52381060683c869b0e96151423a8501035217bc1c5839b0022106a0b4c3ad00be016428980db0c4e1a2c35b84a1018a41942f6818108fa105c0b481670ae200bc2a0862110161f9c40691670449060602f85ed0d16004435b851303021f6c2b8802f1f4215b20b0c49f075a017c8a880590a261cd40d884850df2113c83284a1040a1514331824b088e11f40b084a50c420d742448595036a15fa125c05903621cd400883ad22a2017c0c087db094a15c48e485e108a201fc21482ce808301640208311065a0d5c191404180b20d4402f825f1fca0ce419d91610082048e24586a9099e16a435a404186a23f3c091820502de1be428a80410a8a009c238847d2356198c31084a482df0d5c37085a90a21010624f8499075a1cd437c851520ca40942a28f7300821f6a091c50506ae1212020c6730d35003602c8061001a017c02081ef03da077403f84ed0e9a048c09290390df60a341a9854b0cba05c413482da824b007c029869b1eee049431c841524b616aa092c467096215da091c73503621214227857f0cba05c413484a48083017c0208311065a3f3c8a98ffd1fee0d6426983230496026a020c041024618e48a98ff71d961444267814108d5048e02f86a900cf454c0ae8ff70bda161412485048083017c245848522a63fdc33181410a290036006831106f240e437d805f051a01040f6865d06a60b6c2a4823b03ba152a020c28d06220cb406282f10a8a019c1ac908d06460d848a8833b06a612640d4823b0082152c34781d90d9e2eac03f4067a3fa3efc2d685ef07520a3417885450622005c19680c52072144c25083ad0646008482d868f0d1a1d2c021870d0a020d0c24c84b300ce07a40eb807f024a021c2de4067851a0bc42a280170df640e41a9823b0a96076486e807f0b26021c0b785bc801b048c00f800d00be07b411386a90c4e416c3468f5d00a607743a6400d8246017c033800d044e07a40eb807f20f21a6c7bb8043044e007c8a884ad067a0ea419f86250d6a160c00b854520fa066c8de8f66867f08fc29581410cad003600f80db0d52189c34585ed018a005c82d908d1f8a1a342828117001a3d7430e805300ee07cc3a683db0d79019e8fe8fbf0b5a019c11381e903ae01fc19f812508c204bc1c190fd1fda099a19fd0790d363ddc19f823f0e5a496c2c1433f8b9a496c32f4067a3fa0ea400f86a90c4e005c062905b0d1e1a340218f5d00a61d340eb81d908ce01fc12c80870116019c2c242278c720f4c11f84ce82471cd424581b10246198c113805f03da1974242844f094a08142a4862109120afe0ee857e844f198c28986f900be12141028545028214541b0822708fa12942b886210985089e1b081b10e6a06042528571057d06068a8825f067e004433781f0824718cc0d887350a26060437c805f0246476c32e84850a2a01fc25282050a923fa20c0c1b10a26017c0c084a10a2906067df85ef00be12142a2820508e2009c7b991ab0d361a8434e861f0e961acc37586f722de0ef421f8117025e1654034905900fe07a4227801b0d0e14040c0822681f703ec21e4141a4da3dca006c00d0281025600680948ea30034486474f801a3aca190c00d06411d3600688b48e8f00348134745801a2502118c00d04611d0600692688e7b0034927473b801a485a39cc00d1e511cd6006896c8e670034538472f801a29a203fc00d00fd1cb60068d368e53003452b4725801a369a390c00d13791c7e0068a0c8e3b0034531471b801a29d238cc00d14d91c2e0068a648e0300344f146fb801a265a37cc00d16c11bbe0068e008dc3003477b46df801a3942366c00d1e451b2e0068f2a8d8300346d246bf801a32fa35bc00d1d2d1ad60068f1486b700341ad46ab801a3a62354c00d1d211a660068e928d1700345114685801a3c72341c00d14cd1a060068f108cf700347904679801a3c6a338c00d1e4d19ae0068da28cd300347894663801a2d7a32fc00d18fd195e0068cbc8c7f0034660463b801a32ea319c00d159518c60068cc28c5f00344df462d801a317a313c00d192118960068cb88c37003478b4617801a3c9230ac00d16c518360068f1e8c07003479645ed801a3a522f4c00d1afd177e0068da08bbb))) (q (q (ReplayFast.packedGroup 6 0x20b41ab800f0692374a08fc0ff07fe23740a180dd03b2119408f813713ee31ac586900f047e0d5c2498de0826f081418b813718ee31d42a2822c826f050c08680ef0f16071c81f921e823f12445858c691bb604760868ed080fb050c8ff80dd00c60da419c83ad075228ec24f91f904be144c08e8213023e07c409b816d00fa2afc2d48c5680fb030400d82291a1601f45764229840a15142d487cd12aa254c1cb866482db046489c91d70d36010c2b38c870b522b0a09bc13715be33fc00f9124826f04648eb8b1922d631f208fc25f23f247fc0a180dd06d20ce451d8063093e047409b851304260eb41d482d501fe047c102816d139633ec4e68545204a41948e487cd072e1f6a0b6c785075a127c8ff8143023204043cf89b1136604e48129065239211b43ed4137858e07c208ec3ad0752076408e849100e6047c2d4896515c2259c5639025201e030400d877b09262cfa08fcc6b19e245ac586411d83b209b41d683a90932047408f81370292151c62b41498b52008a09bc317040a046419f8055019203042a28ad2823f047c2a38c50823f0eb408c8103023d048e0668ac5136e00640648fc5201e0d5c2498c8e823f03340a184650a8e04e456280c90f01047616a80ff067e272c67d89cd060a4094807849319e503fe06480c1158100560a1806504be050c0f1807f002a4ac406e826d03a208bc11e80ff0a8e18cc32f873d040e475c3e381470f0903fe0a180dd089e10541e9873d05ed00560f1807f03a203fc7e78351002a0b3c1038a41035a1b742ca86910032436a07fc26904f6081c52086890d4206b4029801f0b2903be0a180c1021a1e1441b80eda45a4a9a016c5350b75009616381430232040c4088763106d005620a81ad0b55002e02e836d06720eb41d49195093e1264816914104be050c289805b00160094109802d0dde1ccc52786df0d7e475c2c9813702423de403f86cd0dc2472400a402d84be450481691950932127c1b6833907520eb40128205006a1514011807f005a015c3ca87490dc6140411492070bde03b424491d70242051c17c883d09a220fa076c3ff11ba0e2c22d85931bc6070202bc3ff11ba173c2c991c90572070490f8de3022e154c18f8054805b1514102802d0f2a1d243718501240e17bc076811900ae475c1e940ed8b56166c8eb8de3019704842cf4057840a0464080913901de1a6a016c4150cbe171c060801b02323054773913880471514102802d0045009601a81bb03b201fc18b80230e66293c35f85930182043419f82fb069e16ea011c317040a1514182822900aa1b9437186e70242046408f811d0e961c0c7ae86f50e221404029876f0a3614742fb85f10c4600943be877f0dfa1d0c38b8727048e12d41ad85730aea0f0401180cb07ea0fc4149814905b9002e1b68339075a0ea48ca849f093240b48a0825f0286036c233868b0c4e1adc2c980c1001615dc88e91d70a0a048409185ec8017119c313868b01b60764807826d00fe096408680890d5e1a9c36a87051eba3d6460482e30012002c0b6802f0c02015c2c28455057a1e1c6f18495243d015e08c805701fe03b219fc3170232040c17dca4b22710bde08682070f090b6631985950cc603042298d7a85af03240608aa0810308140d49079062e020216acc6919de270458542cf8afe171c064801907ed09ee32f857f1382171a134c3d30b5627042274253835a1cb2125c019255d08961be92f722b1038e05280e2842311e495441ad8206112a0c5c4c1101906061b28ee482d315bc1b48ee4828324ec34690da811711b437f4041821a09640d684b080430084020808b1782018c6c183690de238f46da8d650b52017457f408b80420184020c3290bbe010402f869900b2131404590790d363ddc2d491cb0d0a07742b2408ba2a20f92020c5df06521a0428780270082017c34c8059098a0d5c31c814107ca19e4696859d065207a40eb807f04a61592020c50f0d0218ec02f869900b213141ab823e80430034020802080a311b482685ff0dfd0106028804101162edc1b2837d1f962f242a4805d154a260c71e825f06722ecc1d6823b038a2ed2045c05100820d941be8fcb00ba1bc471e825f06720eb40458169040a06045818dbf1ad2007c2a48210830308142a281810b52255c5838b01038a18842448af283032bc46b38d6d003e46e20b4c0db15ea00bc6c38d85038a007c31085411a3e35ba045c3650676127c19c83ad04be0df419b846d1dca00dc329405180820194816862d0082022c4f0870106c6444c19c833b002210cc1d6849f20ca048c33581690cd61c044f0804101160cec19c83ad20ca1264008836300a204dc2a890ab07b641c415e8f99243e12fc13d416980fe07641a68551038209448eb4123a2260e0c25791630029022e1b380648083018c1b183611f9e454419d81e30c5a10cc24c807f026e0102010c08b024605a45dd8bb7177e0174552802106ae06045df808b00ba0da40c541878fd6479419c41819786423419a8b870e1e1c540cc8f770d2e129c5d981e903ae13c20b4c08b00ba061c0b48afd1b021bc46d785a91c7a358a0b4c1870116017411291ff02d21bc471e833b093206041258af91b3616a46af424b840a3dcc1ab869b0d422c04581874b0dd61d542a2876f0452418c30f8501062a2c1c2f7856b2505) (ReplayFast.packedGroup 6 0xcdc9088214852711a422f867a8403046469941cf86be45640e7833a8083079c031804100ee0a4c36080c90402078c03f82a908be044413c81eb1da216ec08b8e230d990aa63428ecb045908060208077052600d435f858d00fe0aa410081df0ddd080603b86c103a20802154c68503be08b2149c37b03be010400f822d07ca44940e8856484f742ec13685b5067900ce0198fcc84f3041418e422783a61fbc1c9880083a714fc1ca85b8824b303c29d404183be018c020407d86fe451a020c125008201dc02d844f093a01f40e9825480fb078c03f857f23ae01f408b81211c46198a020c1df00c6049403b805b089e127431980150756163403f804106f615fc0ee86f8840303041d5837b00821b7a092c22d00c6016c2624077824a47e409281ed0402049400f807704f6077483c869b0d3a3ddc34886f7044e0cd411fc6f123e60d442538510844f11ac8e5855a8403017c09281ed024a0164227848503ba15fc7bc91f30a2906460a18020824b018402c8143004201dc13c812504aa41e434e86f706f61b3419a8190824b144c03b816f02860084092801f06f60804377416f8a7e3e9c015412582860954010407780c205bc0f7823f040a08640b7807f00ee089c69681ed03ba212c0924227847e01dc0b781ed1096089a03bc07f047e081410c816f0286008402c851300ee34b40f6859503ba113c085874f042615fc41a8f7909ba491c86f851480ef01fc10c81430042103428986330756044c1498595025e10148b280f903da172403b844f107209641dd85b510650a4e319807f00d2418415f423f82de016411f801f04f7017c0ee81ed04f508fe02f848482df01841498143004201640b7807f03d2076411f90790d363ddc1bd86ef23961b7a11fc6f9089e15fc2a283251ef244942598515003a0e0c7e9416f82860084154801f20f21a6c34e8f770d220dec5278733047e34b42dd925b0dbe075c37780ed02de129a11fd0790d3a1a4400f86bf036a3b5411f42a98286008402c82548527018413c427b88ce44942bb42798286008402f826b86f61ada134c37b004109561bd86f8848f15ac01741c1881207020c4c019031101461bf80508453050c251422591ba0fca07ec58101f9024697280908447044c2d1420786260d020eac29d2089071e01a82ba81470d4405141ad83ca1a020cfc35f044900ae10c802a833b0dcc1b740a587661932019c0a50065065e22e83e6832345443704137a2a2157207fc37b15a503b61b0833906760f8c069408d822e3f8c128408188d616ac124851080af050c03f809502fe043412c831701da210202ac021028608b402b808d00aa0ffc114808d00c6020407f81d9026e065c83c811f0d3602fc0c8419782860234031808101fe25c4056413799262ccc714801f040e06b207fc513012a03fc1028137035241e408f86a1017e1bac650816d862e088a09bc0ff02862d0c09b8acc81ff050c06e82a91926067c2e8408187fe02340a189ff010206648848a6f08da071c37f4081962602340318dd7040a27fc0a1851301ba31c428b80ad1bae050c0b68de480ab015c04691ff011a03fc02a806301022b3464985a920f2331c34d81dd03233ddc8e58c80810302040cb82050a2625bc4b88ae7023201a4080913922fa1a6c5b48f7707f20dfc236904d23960dd420d8b2109f21f54305839d01f502065998d1500d204048b585870752413474f405580c601545668ca10102324a02ac19100aa065e05f811e80ab0644102851316862b9c18b91810232009402a8b69042615141fc837f08862daa0c8cb331a2a17448b4889e81ff33dc6388b1300d245ac080858707524134704408d8286133c046872d01fe122c267814301ba0054312811f0d52078c0bfc07f012a067a046c143023201940e8824680af017404692b100ad04de0868259062e210409b883280af189402d86a9040a1c2c0a181d5099e144c12f914106da465435a8339093e15141d6906502fe076415c80570322487a0bfd19506da0ce41d690652282016c03f842903e2043412c831710820f6c8558197033a05fa046d02d0e5a0464267836d06720ea4046807f03b2091e8eb8582811b1cb4312810100d2133c00d811904b20234353805b1eba44e4354422d8042002c007422983324424537837f08da1bfc7ed81c785da1d4a0d6d1d700a6045c216869a82db0c5c086878b0f0a04de902830304a9048e0a1811902021e041878784823f006400f81a9215103fe03281e303a2045204ac26d0b5e16d4777407d8b2a06b42bf40158e7a0254319400f828600548fc91ff06d20374031807d11ba0ffc00780ff03e202b42e285c304f20a242df81b909ce0e5c1f640ad91ba0da419c83ad1476127c8ff825f20ca472415c9209243e11b4323826b015903fe031836906720eb41d48a3b093247fc8fc825f03b2119413680ff040a047c03981b70a8a16a4090845312ce2b1c02a90650182168423c80e8823f151c0a489c519a22b4c80781f7092632ca07fc4910a8e048c0908c96801f01f446e814323fe0374031836906720eb451d849f23f2097c28980ff023e084c0f8800f040a1f2409b87cd0a9215141088e1e826f13441cb83910ff61714329400fa3f2018c0f888dd06d20ce41d68a3b093e2c2c4f98dc120ca472410382b924121f2490f908b071e)) (q (ReplayFast.packedGroup 6 0xd5c0e3863b03c6055c3a2859d1efe0c7434e844705261bdc02641c7870e2704952859d0d1a101418d4157870e101489a8554826b068407f8135098a262428a41359da23a0434e86f7066a143c08881e300fd03fe1bd867881ef0014069c37b0c1902461b487fd00ef28ec025c0d30671010606081c7158900b62bd83c6805715340608ad480470ee42af849f0a7203dc1e2400b86f61312002c00b0042008c8fc800b000a01dc150805d0047012c03b800b057100767fd87f1012d003e0eb81e907f2388c037813522e610dc904400b801647e400740018756043c060877300020522007c00b00ba01dc01680dd001600ac0028e3d06d228ec0078339093216c41dd83a9073a00745b98b15159e151401180c1168a01045a88f7907dd01061be83470992131c05187ee803b00b40058369067228ec2d88e3d001e0eec1ce83a90056001422f80410182043c00e837b16aa009c7b990ef0d3e2de47fa88a5074a2e0200ec20506fa0d1c1a484c90966131c00e8f710d361a8434f87310eaa3fd420892030a42055c1d285ef0c3e0c5433b8b80808300b400280fe805701740208005167200140208e3d001e0dec59a400b808201dc286802d005607ac15d8205000a444c1b6919500160ce424c85b1093e02441d48263077616441d0821525863dcc34d8f77042e1a14011807f03b21cea10bcf730d3e3fd401380c108be043c8578151022e0dec17085ba842b1afc1bd863a83d7010435b800500821214889800b02970dec34c402b809600b410a82bb0a260814002804100ee444c1b6919500160ce424c85b1093e12041d483bb073a00ac1c4814b03d6009c10b822d0d0a008c12ac1d900fd08b6060877306f61b3210bc657131218ea0f5c50f0a5614440f5852c80570db40b7852924ea0fb4263811f005611a446542158082189c2f6800500821214889836d08ce002c19c801b0d320ea4087814883d7043c00d814981823a9208fd29d042e0a0c13980de805b047c8fc802c823f00b4025d141057500b60168e3d005a012c00282a9023e052402e8b72829300b402e804b005a047c154800512ea2c544b9836914760ce424c83a902922d140ec8539164614d4574411f80ba0104002837b162e25e44bb83691476127c19c9107023e2c9c16a91d702322bb208fc1d900fa01cc1b88b7881ef01bc15b88d91dba0396145828501ed00b60208077005a444c032402d80960014154802d098a0f94342872f0d060db48ca83390932127c1d48149220e01fc0ec92970aca14d42ce402d800a010403b845f04aa0db48ca8339023e039403f81d906f61bbc01686de81cb0814072411f876223640f581f1023e14e20f5c06f2156419408fc37b0e65039618b837b02a616ea065c1190195012e02591f901ca012e025811f008200148ff805d1669047e025805d000a01041bd8b388097047c0028041090a1a64025822c823f010413540e5808200148a0848480db0dfc7b54005857e47e415f8e3d00da0014010807701ca07ac08f85a9062503960368005004201dc072863903d50396002802100ee03940f5c37b1ad103961a8833907720cec1ab806d20f21a7c39b869b1eee001403b811f239616a41f583df1aee27a44f38d9b01da127c1378db904a2109a036c2bf23f201dc020800504d2361a002c2bf23f20afc71e821501920afc154806d040a41e408f869b0d421a7434f8f770dd61a447fa90db000a039470985451ece40ec6e481d91bcd03961d38f6706f619146e6406d803e010451d849904da039464a8dd920b644943478e2b03b2010c367806d092103961b48339147616c413683bb073e127c02080cd01ca06ac0648077006a0374289845f03d61fb41c7814a84db28ec24f8369067216c402080cd0192007c1d8826d1bb228ac00c91250b264abc715807d1d4d09b61b48339076228ec24f85b100820334064807713de0dec5198ddd1a3609bc2c9807d05ed085615f91f9057e38f41ab835101920afc154826d040a41e408f86a10eaa0ce419d85b1042a0eec1ce82cf1c2637cc901837d23410b3e1a88339067616c410a80c9023e127c83c869f1fea0d5c28983a706f637dc039837d03b2052a10ac351067241e435087550dd6032408f820506ae0ec410a8e131be6480c1be84b3068e02dc1e588a5240e385a10ac0c9023e0d4419d849f067241e434f8ff506ae010422f8279074e08541bd8a0114060b5467d421586720ec419d85b103b227d467882151bc10aa6206822c84db0104066835706a20afc00f803500ee0ce419d85b1059e0374072857b077606ac1cf82a903d632546ec81d9092209b42a342a98af6144c0a5837d1ba6449471241eb8192117c13c804103d60dec68d41eb88be010406680c90a26076424881111da207ac08b82a906f63abc1bf88a506190b3e1a8833907620cec2d88041019a0d5c00f849f059e3a1c6ec8a2b224a4194715807d03b20854753849109f6345a167c35106760ce402080cd0192117c13c82cf05ee27cc16a8cee85ef033400f855905aa449467f42d58a7207c2167c0c908be09e41a8833b093e0ce41d885b1008203341ab81d90922044476881eb059e045c10a8e2314b60f5a167c0cd1a2234644e880ec857f00d415dc04100ee019215cc37b0d810aa61b48a3b0672127c255826307760e84937421586fa) (ReplayFast.packedGroup 6 0xeec2c8838c81f3000c10c8065004e0524001909b06f6143c07c862b0b3903e689a85651ef2444c1f24027829203040018027027e074c06e826d152a2de47a089c108be043c1d58d5501f201cc1d386c30086088c71e8e1884db04fc000829316e6423478241d38292009c02e813f8d0a0004366402782920304001821904da03740328381027e0a4c8b0802708be043c1d5824d016606dc07c8d3315d6005c1ab904f03a61a347ae90b70c2213dc68440f983d21e3c3c982630af60e4c19d85b101f20eea013cf0316e2009c1ab89c1254a353434a868d0dd63d74386861100a6464c73081f3096613dc17a81d70a6e0c5c708853f205d04fe001821901820524136806500020a4c8b082971c7a0da451d849f067216c413183bb01f2040467c8ae903ee34c207cc3a1242239fc97780f9061604fc143817b21090a5e09084531da201345a842938a0e4562145c45308be19e2136c1490006017484d826d0002450c287426d818219e4296845f021e0eac059826d049a167a136c07f05ea07a42ad8f7908d50526136838102920a2c1fc824b88da3f6c1258181806e06048b0428b8702000c10c8285846a157c1b4916106720e64116841325dd02961c083ff11ba3fc41ba822d09e6435c052855f078909b60a4884f000509ae1d681c10b25052602e814884b711b41fc90152389052612d8351000605241fc83871fe2426c13682911fca0a2a0a4c00304b60d4484d833b067216c41d483ad1fca127c0a4826b01963df434d8043228611ac2b3859e84d73f9419c83ad0676030446e91430e3211ac135906482930ea4060852d0a220a1400d81490b11096e02e80032136096c1fc83871fe209b4148836d22260a2e80d839b0e3e3de4394426d87f20e1c7f8909b11ba0db4889901b0b9e13bc7bc838a84b7426c060919506da097c889849f06720ea41d6826d04b6167c040852d00361dea136c0c111ba0a1488f871904da11aa142c8dd09de1d04136c59304d7015c0e0c6050381096e0608453223e37442c4414186f62b3a071cb2716aa3de458b40b3862e17ec61840758e5601fa020c31f0bea30c2001c005000601d402086ab0166326c7e783b50ffe0d448268e8d223e3ac2059c00501662cec51b86ab019a005c4e08d1d01c63ac4236806d209a0eb43ea848d207a0cec74683510281038e00280b31676270468e80170192007c51b86ab21e2452c0868e8d0922454405640b3800a01743554041800601d407180b30081092e1b4901a8167092c06e80cd02f201941b480b284970334032811d88da1d72020c0e3000601d403291ff00ea038c03280030082037408e813904b604e406e804100ca092c134c121047a11e4391832f0f49096e06681d9045a08f4125cb371a32270464b423d88a604843d5422d87020e4c1cb8339078a0bf208ec07501c601941c0800307fe3fc408e81e90abe0f14056411d87fe3fc4066849103e241bc0d089b712c6047451741a187fe0dd42798ff1014a0a5c802414982020522071c05d000601d4066868b0f9e01d400185ed21361414071902d0c4d038e1df80270242114c34580cd01821aec2c2911f1efa43c41a8869f021a465424f83390e6e01fc1d680a5085641948e482a480eb000c03a80e302d2016c0028615003e078c03f81a1256207442d984570a8506860f180050c2a032406e863f138216cc0ef819582fe0f0a071c0750006016c03180050c2a185c76881e300fe077c0e8810d01c64ac431f40e38c2e0f0c2a1807f0d7216ca03ac00300ea018c11e81e303a2016c0ef811500fe3f3c1da8ffd06a2085c09c80cb1f06065405c85251bd6250c24780e3053e06840818817102a0b2440941a18b3e165412585aa832b01fc04f91d3032a068408180c90b29085e1c388c280eb016c03a40bb8f421ec416887a280eb018c06e80db0006078c03f807501761d1c10b8ed105b1085e33186571382167a05dc1e300fe00540ef80bb045a05e410b422d8242114c00a804d223e04341ab8632842f14ac0bf85108177195c0bf846a80eb000c06d83f9070e07ac1489013067a406c3fe81e30ac2419426b8075042e11bc05d8708842f415420e41eb8ffa078c1178241053a404c19e90d71dde11bc82a41a18f5e1e9c1ea87a88007000c0d0869900ba000c0d080051d56033459a81eb1d4e3a0434e86f7066a0e3474341eb8342000c34c80051d5603343fe81350342000c59a80051d56037464a80170d321ff406480cd06d20e344528ded06723a1c01780d9088e0ea41ab904f0fe6089c349864f2541068600181a104d5012e1b6804b2329068602e800308be0334002837b1d6a2ce40d081eb1d5e04848cb838d1d1507ae0028eb5019a071e3fe813483430dec59c80c9000a3ad406e8c99021e03341b4838d1d160d5c3c6402386d20ce451d849f0956157c011826f11f2228209ac55f00ee28ec255849f0b320f12092d1630a05000e02d8002809b43b47be4003809a000c03186848007013400280630df21ce4001835703421b82001c0c9003e001439c845f000616ec0f1807f022243bc36681570d7e0eac952868f0d261cc40218ff50822088c04490530be617e412d404d80c6013203bc36900ed04262fd85f50249000e08c810521f6054400184bb0d8900b6036802d0211013607b800b034204d4064837b0a1e)))) (q (q (q (ReplayFast.packedGroup 6 0x116002810302320c5c0608069029e1b0c021889d256a02a42a1400f800600ec03f8317000a008c067871b04320ffc05d92191fc629bc0cc8cab001e045403781cb039204cc2378fcd075e01944348045008e417c7de8182817700140118003007601fc18b82190c7e0304086878b245a047c06f80ef053e07e4420854304b202a60eb83c28077008c0018219000a02a401d85710c060c7c7d381d9042612e42a140a9800a008c03ac0d30e7100ee01d80050046033c38d80030432199c032403b8046001401385b3000611bc30b81e9078607642a181f902e244cc7aa90ca804f182c6f18199000a008c067871b1dde0eb42c681e906da46540e090648047000c10c8027007602a401180bb00ea059410c832f08e618a42b1830106560a6c153867520621ff4199407580ea038a05dc0bb019200d401180a90076009c00180f30b42055c02887fd0c32042409e846912161f9409a80730bea34945238a45023221fc7dc83d0827b168406480350a7604d422f8a91152601da09ac90b0fca149482188f305a6214a084c003004e00ec05480bb0432008c01a80f30ffa0e4c1cb8339032602d63fe8e3d026a09c48b08331097a02d205dc023015200ec1c08027000608640ab8165118605ec2d0805d070a02ec4298381118605ec30c87fd084208641c9839706720ee41d88109032604f42e0842f0282458480241938b4e09c409a41098c32042442b417b8ac611cc0ed416587020cbc4ae87630ac618a42398fdf087e11041d1834520ed050621784310a5e0d1a084cb8102122dda079c56308e6076c96f875c81c70cbc3b18708817711a422f8b768047009c01d836906720ec400180a901e647fc1c0855f0732120c51d80e3004605040bd8139036e032410c81f125de13dc20591850e7e458c2f285eb0416083429984c90cee25740b2925f081e02ec1ab820082f700d48b090830762029c0adc4090293157c51d918520c90506149803a827f040c40b901f0f01008e013803b01e6032401a80a90006086422981211d021a7434f86f71fea4b7c19a8155062e16848ff82931d7a008c13c8d2081e700ec013805d01e62de48ff819281e7009c01d829300ba02a400191ff01e6262448e40f38242114c8b08b4512ea28ec255849f052a09bc5744075870201d424340e39c7a00ea055c11903c102a601d80270006086402e92df038e009c01d81d900ba4b7c0f48003071a02a407180c9015603cc04c8e6903ee391a079cdf713123862054c0a906f602ae8ff80c903b202ac04c8e6103ee390a055c1e923fe38444638df2815307a402e81d906f602ac0548b23164a2c747e78351223d02ae8ff8b14815307e47bc8a4116a61a240908fa88133007c079404f83f2013c3ba404b879202ac04c403b80060864032803b0006012c09f807f0e8a426c0a0845f06f616ec08c80a882830c5c2ce850f02323dfc34e869f0dee3fd491981af029d04fe01d8003213607640f480a506f61b8436f8f790ddd012e013803b0006086446c813f00fe420c0ab831709020a2c05384090666012c088885310ca40fc2fd881b02421b32025c72f009504fe01388d9213600ec00181d903d2029409f837b0dc22624366413f83d2076494b806f1ed211dc17484f32062025c8838045051205ec7e640f980de0bbc172809702b6478a052c0a50a1d03ce0d491e7031902962b28f7907c9028e17288ba8077000c10c8065205a009e00180270076029406a805d01ba074c051820715a63334659845f04f2315c89a8c8702d6425c63b869f03d23fd42ab40a383a645843fe814101920da419d83391fbe16c4131857b0c26192c2af8e3d1bda111c05180f30a9e17d440540f3996e322c0b58c7a81ab0e041fc805d0495029601380a501aa270c6688ccd13120e3465940d5814a00ec013805d01aa03e4079837b199503ce740869d0dee0cd407940f9959e2b444c48ac881ab0a4c01d40a58076000c013805d01ba0864052813901aa270c6688207047a09a40ec822c81ab0e0411a9161027e03541a8833901f203241ab89bb19620bf411e40f9a3ca25445688ac905fa114c09083bf110d035606a80c9029211a407c414999aa447c65b413f870211e481040f98a9e089a079c37b195d0356568911f159101d61c080f28077009c001803b042a086403287210c5e1f3a01dc0270cae000c10c80650242426c06a852a804f000c0608149004e03e403a81bf08be043c1d5824d00ba037413682630af6229409f916106d20cec2d8864b00760e9436286911c7a038c00f8017209e490c01c403b97023c3c1ab8b811ab6007c00b803b226a1a341278e70827f04fc81e41bf80ea03e40138149000601745b980171382353c89a8e6303f2088c78281bf209d088e544838c80eb03e401381490182000c3428a4f08be09342dd91350dbe01d40d5c38d0dc101d60fc8f5f1ef21a7c3778ff503d201d207cc0270292030400180f90ffa017406e81d322c2088c22f810f075609b42bd855f06d228ec76f81ab0f1a1e5c3c883dd0f32169426c878b04421e0a136c33907261fd2111c1d3070e030445280a3088e11a45bb8f09002e27041ab904f23d6354a051d1610ffa157c71e8369147637b424f83390b6206ac131864b04460c7c2a787e7044e169405142239cce3c247bc8e1683a740f48ac813f8b62) (ReplayFast.packedGroup 6 0xb6000849d0cd6426c124843480570004015838100ba0da451d895712b2028419c402b846a000424e89e10e0219ac3168435222646541b684330672016c1d691e501864194015802d007a07d403f81d91ef21542016c1c103e242ac15e90e9243d00ae19c83bf22e21c54351802b02720944441402b838202740f84027800219ac0bc843506ae423441782490c5a02e401e83b51f09003e57c82491601000600081e72282003a011c159034e182423c8776803b01740ac400fa3f20192001d1f902b1000600280030046003c013801d00560004022831700ea00b4019845f02220dec54d8a991ab22dfc08c8153019201340fc8f0d01da39ba019c37f08420c5c0028b751aa22a3454785790192040c0a786c3113a39948a38076805b0c5c016837b012d00ae0078027000200ac1bf840500da15540e59108805701d40018047062e00740118005012e0dec5bf80331e95000600e8023000a027c023810d0006008c00e80750002003c002802b062e009c10c80dd0f1622941974001862e001404f80970076000204bc00516ea00cc7a1400180023d2a023c01d004e008c022c0051b223b8200ec027001e00741bf88c30046003c0138075008e00740228005012e04342fe4097800608640078027003a008c03a8047008a0c5c002802b01ba0fe4045805101521e2a022c37f000a2d2c69589c1118632a200ec04700ea009c01180030432001409c801d008a0c5c04b80c9006604fc6ab4097800a2bbc0558b7a808b00140118047003a01d4013800f169606dc0228453232e1ffc7614047801e009c04b804681534134236837f12ba1984336843b1dca0d7c7d84097914a0142023c075004e003c0118003043200140cc802b01ba011418b8047021a334c0198ad4808f1e2c197895d207e11e421292090f261e447dd83d90f3101160028075004600ac013800f00062d2c65481b7002e423401992af1d8616841a8837d1f9500ce064845302423a048758154805b00140398d5901563d2a013c00f0046000c0028027005a07a402e81d9012e00cc22f80470232041405481391f72011406483fa808b08643c9804508e63e92054c219042600143c088110192125a023c00515de03240234033800a2dd40648032812f008c0018219001e0764109805d03d200b40138005017214946f591dd009200cc22f804702322d1c0828811072e203c10e881c808f2bbc67e80991a1900ce5ba8e1501323992016c02d001e01bc94b88d90066025c17480e500ed00ce016800f00ba076494b80231bd6011c7b4806d09fa0734246903d0065011e0018219001e00b40f4805d1bd6012429280f90046076410988d9252e009c00280472416478c17680a9016602b40fc8dcf165239ac0d4812110d902ce2418397116e01da056c875028e22f2054c423072e214c41d821b105100b6013800f0046001401680a9199e316422f8119020a09d40a8805d005502a6013802d001e008c0018005018202a4056805d0166117c1d5825d1ab201044528d5c816713945ba40ad800a008c05480c10272007403a80dd0f0102a608781011aa101d602e800e805b009c007802300ea07640164075804e003c0118003000a07640f4805d0056037403a809f999e0dec66b40758432084c0028075021e00043c281f91cd501d65ba8e651c2a007c1fe40458f261e2c1cb8044808f114c22f8f42808b1e5c022822104661e0a022c785043e1e5a013c00f004e142c0078027008e008c001821903b201740f480050272007402280a900ea223417781b3076a027a054c005015203245c14075863e11a443f83931f9d011e6559219033208441db82670115009e007805d0046009c03a837f07f211b4045904d0522182c30280fb073a011c81e818120c901d6013800f00ba03740028023005607a40018219027200743c080ad0f4a02cc151879d00ea11a43d583970f5a153c10e8cd702463562059c0050c1611e420f823d0752334c6ab916b16f502b618f814d0f5611e403accd902023572013c00f00ba03740028023005607a4001821903b20844054831f08d201d423687e5111a009a03ac00f0422000c10c8075111a1764172921e80eb000c002802303d2003c02e802b03b20844054831f01ba01d2054ce211706026473940758432076410981e9000a1f1c0fc8a190159011e1fc846d06fe03ec12d90ad1f6101163058479231d009e10883ff11ba0dfc236806d011641347ed80fb0c1e0e747d8865306be4bc200ec1190242355a007c023000a01d4007802300060864002802700fe0cbc4ae8045003a16cc3b180ab0c2e0fe42378de3083219847f6843f07063ec200ec3ff00de29bc00e4045800a008c001802700fe003c10c895d062a18fc95380c1008a16cc02381d70329011e002863f0432084c2a181f901dd009e0078315000a008c00180270b6604640ec82f30a861d7c0b78fa71bc6180a013c00500461ce400181e90786009c0ec86030a8607e45208ff3240d003e00280230e72003c069403b8222117c06083ab0165003e00280230e72000c01d807f062e086400785710c0611a47d385f70452244420b8855021a040c31f8cab0b65003e001803b00fe0c5c0028023019e1c6c10c800f0b66046408180ab0c2e0fe423780450c7e205c37f8419061e180430382c3075e49042c98fd90a85)) (q (ReplayFast.packedGroup 6 0x5747658fcf0b761bbc1a88127003219fa009c00b00021ccc52781730d9a016437c800fa11a06aa005c00b00c20002005c001001e0e1c3fe801300a601b410c800b22a607c47f8840106f61a0c397804680170004007800b0026014c03a806d00fe007c03d84f722aa0dec1f286830c7616740d4838d018a143c1ab849a80f7004c029806d043207c203ad13500e901b6000800f00a6036c159806c80eb017c0f840538026003c005800103b2014c03a837b0d060e3405240758002014c036c05f0295014e0ec805f006a0e1c8a983f9026211c48fe8fdb202609c413e87210462036c1cd827f0372083c06281a90f65004e007800b006a0e1c00081e900a601b4092837b002500ee0f481d7070e04bc4d7840510f2175487e8445071a02ba009c00103d201fc0eb87fd0d061cbc2b280131a5a08242ce892d0a1d004e2b2807f003e00d4000863b018a004c055859c802701fc3fe812f20ea21e42ea803b0cf60b040518013063209cc7c687e880db07a4159915122c1014e000805f03d201fc00781d70ffa002c1c380db007e049402985fb00da34b416287510b0a042c428406d800207a40eb805f00fe17ec3fe80350c4e0314089806d058a1d44428406d83d201fc02f86270226075c3fe840520ea21e4095879b005e43f4051816701c20aac0cb405380be1a62023d1890c6d002e0008059001e1cd40d88173001500fe0f482b2801f003c01f80fe801f00fc026800f008e01b4027807500fe0284183847f1e8a186401d893906f60f9428781a900a501d60368047007e0764183837b014901b601f804d0295019e0e1825480a722c41ab84df1251013e29f854f0135011e02681e900fe00fc8a890330142479423f8f450c3200ec49983bf244900fe007804d007e3b2c7fe84991f9e0d449588047009e076403f823509a6020404d81a90bee0c642a79222809f0134000803f1d960ed432d8ffd1f9e07c48c684d3078a08d4265849f009606748538896808f3f3c1a88067000100fe026800f006a014c0ec81d700fe09ec01f804708d6167c2f686570352096408380c510461e1c5098048808f00fc02981d900fe003c02681d7003e025c11a80a1008e01b403a8631024e471c295403f80a6076403f800f009a075c27b906b009e11ac2f686570a5a00640d4825906ae00fc068868f022e1c0c90f82ad05be0284338404f80a613dc835800107fe04ac1e782e703b2003c02681d700fe007c027806d04be02848c480750a560c8419a8fad013901d60d480c5211a063427086950632153c7194053809a003c029809f00fe07a403d800f009a014c04f807f03d200d411a916100e9027e00f809f0ab6167c2f680ab856241f204fc097013e40d41c68046813f0bac193865e812f1614193862680a70134007801f012e07c404f87190ab617b432b822503f214b402983570259027e026809703e22374007801f013e0e347f2835101561a7486a8137211a197a055c6910dee416c19a852a814318f407a409f8d160894027409791ba013400781e900ea01ee2ad846b0bda195c062809880eb0134007838d009e01b403a865f02d614aa03ac0c5211a02642ae406d87a64234288404f8c4e4234282404d80be0002023c5cd211a162201dc5f70bf619ea007c00100b2002c00080590cc606c41c68515077e1cd402f825f001e00ec03d8047089e3de42bf81d9231201fc2148259009a16540fa8248809b0ffc09583cf05ce164c15e8845243e234c165815f11b5011e000805f0076075c76a88670afd0116158804e807b15f4939403b80b21212013c175031e101c0bb400f8002145439a86630c663f3c7fe815d06a212ac24f8595204a4bac2238f868003001400080270e4a47e4007403382e228fc76d9132801f000400280271b7a003c1bd8db6804f009c8fc80270702000401e803309ee018c71e8045003e00ec6cd8d871ad2157c1ab8a55094d00ee0228001004e00cc27b806300760d5c0078e3d06f60e046b28d830abe00640d482cc807700f40078001009900ce01e8033004e0004023803b1aee366c71e80631ad205ac6c3403b8002009c019803d008e00ec007806306f635d46b28d9902d6360a023caf315f238f4031804715e101361bd8d98808f3de457a4045800200cc00782a115fd00f6013835f00c60ce4019800f03a60a4c7ef87fd0326157c05a403b9c7a009a019c05d004d00ae2af8381097a0d941a38533016e10e2013c00f0002056496b86c0801f0004002800f0e4a27b44f5802707f20dfc236805d1f0e2c142a6802b1b120da471e83391ad61d8401d4027800a000400787251b76009c0cc8fcf0ffe00f41a882491b39009e0078001000a36ec4f5872518ca009c582854d002e00cc6c4882f1b3a40f41be91590b620eb471e81c51ad600ee04c8d788067000400780050057018c3924027801e0004002805d0e49003e0078387004e00ac016c8c303c6176a015c11d00ba4b7a013c00f070e0fe47f889b9000203544f087010c5a1544013801f071a195421a843302d617a40f581e3007a1b5c03f4027893a278438087ce801f009c8ff8001033200f41da865b1f9e0d4400780350cd601941248241045e075421a4027801e00d40138381050a018c013c00f000227843168017004d003e001800100563f3c0cc8351007a00b402e87ff001d) (ReplayFast.packedGroup 6 0x397434780430d9e07f403c409d80c600ca035c09700d600cc000837b00c63a82035c09f00d601ec000809d014602940ec8dc70b52396a052c00100e616a46f240a3a0f21a843758205010201ec000837b1c1606a40b6409d813e000404e409f80d600cc000809f03ba0174590409f80d6027c102808120f206a435086eb02da00040f781dd1c69027e03d800103ba371a035c033013e47e483c869b1eee472c03d840d000201aa04fc001012e02763b6809b80ba00ca04bd1f9006502561bd8f3a811f162c201808f115e10ea047c4030de5021e2c784fd09d10206019800106f602048fc8dae81030184019407b9c7a00ce01981e7006601ec2864033800200ca03dc00106f61ad402c800100f6007c245407b80f601d47b8869b1eee07b40ee80010b0612c4267407b80021aa203ac0010082186a036c00100d901be0008daf000636c2036ccc90006331a035c0751c15010600080030081019e00086b480a700045b5404f809e0ca40f38048809f0cb4027832900920de41bb81ef03da077403f835304f61d34109811304b220ca027c32900920ca4286837700b2013c696835900920c4414681ed03ba0d4c2a591cb0dba47cc37b83350645013e02485bd00b20c44146837703de07b40ee807f06a61d34109854b021606a441082b10502250c41a404986f60bc2023c2c705623ecc3c4403f9bd6012200ac5dd0d5207a403f83170d6a186c2a281d70b06495491086e50dd21cb47bb8ff52562457c3128015055a04340a78117243d00ee7e783b506a20622019c37b0d6900ae000800300c60102014c0011e5e3a046d54003806613dc001803b005213a403e92ef09ee00ac0274029806613dc01d9155000200a201dc003007600fc03080470002014c35280331492111c0ec837b0002350c6d582951da5014e01992ef0812101c183804fa2c20522023c06300020dec74e403f806600ec97783691492104c19c403b8006000401484ff000219a401f86a9009e00ec267848b003e06a48dd81f30066076403f8019008e014c3968127064e0344968862480a71c7438584f720d60ffc41882bd02560f3c173825f2312164a023c065007f07440194003806613dc0008003070e00fc385855f201900fe02e80010066000c1c3871d00d63fc2001c05d000200fc0148001043201642ee84ff006600ec0ec902d0006189201fc05d00b61aa201dc1d7006700cc0308033007e00042c184cf000200a4000871d0e1613fc02c805f02e6122c354804f008d00ce01f800100ce00cc01d800100662844031806c806701bc02e806300f602041bd801900023a747bc81a91dfa014c0194081800201d203dc001061101d61bd8e0680df018c037807500f600640d491ed05fe00ca03dc00113fa01b203ac05d000225bc036406f80c6036c036c22d1491019e01f800100520004267858300da1aa47bc806700c901b600084cf0b0617740f1807f00b6122c036872d13821ae431282170cd101b626785dd022a189406e801502fd014e24c903c807f0dec71e805309fe000438e85830d02017c0f48059007e1aa403f848b009e007c0cd83190142174a029ce3d00a60e1c000870b0e3a17742c1868103d241bc03f81a104a5019e84d850880a738f4026c4ff000217743348583024207a403f81df0d52013c0fc8f9c808f06a40d2404182b21ad201dc37b1cad00a61bd8680804f153c3cb40139e6a002c79e400f88c60102005c0bf02423a048758458800b01a4080858680070164050832f0e46001400181f0800b01fc0868059019604e440b400380fe04341ff809520e221040148259124e11ac0908816800300048fc80050006002c1e180470c2a0134355801f000207742a1816b23ce08fa005c1ed0003000c00080050016018439c400b80020184001800501a6002c00f80050006033c007800100be454c23891fd0dfe1aac31f83a9075a005c06280130a620d5c7e2905b022e1a3c34680430d9e3d74386861122da464c2a183bd096607640eb843f00fe0f0c1aa80b109324372009c001001e000c002805f001600d406784a0801f0004030800f000603da007c00b0006000400280610c2e003c2988357211a092431f808f0b65003e0028003000201840078ff70c7d003e00280030002018402f86ab02de033c38d800b003e005c062915106c20f0c19c833b035202641d483ad237600e42a181f30d1e07641ed804300fe021c2d9400b800a0004001805900c21852001c003000201840058733149e003c01386df0fbe000400580270dbe076400780590df2004c3428a4f0d9a112401d85bb024e465c0d5403b949e1ccc03790832156462488340278016009c377800100be1adc02c86f9149e05ac0d540278016000400780590df2007c02f86b700261a14527873303d2075c03f86df03f2009c69684e30b761b8408582b1037a0d5c07886cb022e04a429e40278016000400781d70dbe016402f81e900fe1adc37c8a4f0e661b3417586110b761a7401386f7066a1b82007c00b00261a1435f80470df2003c37786bf018a007c000805f0d6e06d404c81a90d1e019c36f400f8016011c37c80130d0a000402f81e90d6e01fc00786cd0076075c2dd86df0bae07e40b0400f808e002c37c8a4f001d011e02c80008027002c52787330002016437c817300be1b3435b80130d7e))) (q (q (ReplayFast.packedGroup 6 0x2de0008358816b000455b40b3800230e2058c001188102be0008c44815b00045fb40ab80022eea054c001188d02960008aa0814700045f9409f80022aa204ec00117d1026e0008352813300045ee409780022f6a04ac00117bd02360008bd0810b00045eb4083800230ca040c001189101ee0008bee80f3000455e407580022aca037c001065901b6000832880d7000461b40698002252a033c001133d016e00089a280af00044cd4055800226b2029c001133901460009038809b0004191404980020c42022c00105e1010e00089aa8083000416d403b80022662019c001051900a62a486c8804b000402c80230652444c01285bd00661bec81c80290332097c8ca836d0672127c1354029800200a4019c00100b601640118329222600942de8363051a035c0008353065a0de40608056804b0004012835900b20d8c08d802306520cb48168379020200ae68785e6804b0004012807f005300a41bb800100460ca437d90390f9d00a600080230652444c0f782f100b60a340ec854b06a601641b186fb20721d348e586db0cce1b8c237920705b500960008023065240b4000805b00b20d8c1969113004a152c081835306f2030400d825900d2021435787050002444c1a9837904b2016c146805906c60c5c16e82ad00460ca437d903903ba0bc417182db232a0db424f8339075a095c0d140258002040c1468317058e039c0dd82b1000207c40ac837704261d3441b86ed1069008e000840d009200040ac804e803f00045fe401d80160056000805d0651004e000832923f230ea005c0011569001602183748007150414c400180660004002868103ca000401980050026000c799800b1da600545b385a903d2381a00ac0330002001402e8680801700140368013000600cc0008f33040a1514340903b0dc63d747ba8040800b00cc00280550042050c00e82190016444c00a400b8016001200ec001000a007400586a8803b00cc02680058026000c000861b00f200040098003003a014c00281d71cb9001600080130006186c00e805300c236c40f48ed9062e08640dd81f9042600140128d48800b004c00182190376084c0fc8001003e2db430d801d00a601846d881e91db20c5c0028f3707f211b41bf84ff090e482402880a901ba15343e3401f8026000c000805d0c35007600980010006186c0028f37150e2a14826805d16da0ed42cb80611cba153404c40058026000c0028023005600740308029011a3f5434d869d0d9e1a4400f803b00a5007e00080130006001400e8061084200a40cc80671a920234011802b003e07a40eb8ed9008a3972033c02900160072014c01d00c2008c01584210026000c01980011e6636ac0148545040a16a43508e070dd607a481d8ed2803b004c00180010c361084009803300020072015c033000206b401580750d5201360ef80548057000401981ad0026000c031800b1d45008e00280330002008c015804180ba2d9a015c0230026000c0008ff900162db2011c03300021a04816848a803b1a0401580550286075c02640058082019c002800b806638f402a40058082002c03380050422018c02e801d0026000c0008ea316da3b640308db1062e0434035400580820074009800309fe0004030805d00463524037800516d9008e020806100ba03741288421027201ec0058067003a004c019800100aa00840f4856b0102151410287ad004602fc57340818002345424883271665002e00980030016014c71e8040801705f40338041006601ec02a800a80f7018c020400b80ba01ec00e8013000613fc0008b6d1e7e01bc0058ea280f70184020406780ce01b60098003006600040108f3280cf0104031806680d7048405f8a4b1d01019e0098003006600047998013000600cc0008e9d0a8a362c10286a10dd640ec769806703d216a4029406780ce00cc59a8d8b0d363ddc0f481d9162a12c4591406780ba010601980010d020104033806b006a0056009800309fe00cc0008075002a0152035c033000201d4245911300a9019e033800100b6122a033c041003a00cc000801700ea177402a8ed51b1d01060a1802b8066008403a402380d2020a00ec033003a00043128e3d002613fc019805500d900760008cc48027004c8fc8022802700ac011801d02fa00cc0008ea114fe2a0c79880551e760e0402e8b6b00263bfc0b5828f1cb5004e00080331e62008c00e817d00aa3cec0308daf00ba2dac5418a7f00563a841af87ff0cfa406c0098cc6805700740be803300023cc401580551e75008e00e80330046000434040238082000430d817d0066015200ec023003a07b403340239c7a007600e80011c1600cc0008e071372014a00ec001099e00040318e0b000201ac03081ef1c1227fc6eb80531ac6379409d8381003a13ac18b8c71004642d458982610016352a035c0330002381a029c0330002381c02a8e0c80873bb4453403380d600040198097012900ce01991f9000600cc031807b0102050c0008e0b14fe3a84021805d1e6a1de41c68053089a3a0477f869f02d63fd41578e5a8087000c000803314fe010c03181c6808701ac03d80810002026c0218003012e01b40298e0b07c2270400f8f351a8e44d472d83fd00563a8203cc0631d45010e040809b00d600045b6801f199202fc03d8e0d013a3a8c0d48099031a) (ReplayFast.packedGroup 6 0x6c19a87130e6e017c01792b10186499c0924005800e00ac021800700560014024809e800b004c1bf808f000e00ac005846d07f247fc8ab88a51c7a0da406e8ee5147600dc001833909321354034800502960c4c04b8fb1035200c2009c007003a05a4009401d802200aa00cc47300d5001e0158049003a0004031814b00c205240af8161081a002c71e8a3b06d2025c24c84ab093e0ce400c81a907521c1c03d81d9013a01cc003813b00ee020c03e80fd011204e402a80f7029a046c0cf84cd101d00ae02480a900ea036c069802b00c60392015c0d30056018406f402b81a638f403c814301ba03c404c802b025609ec2a3402b801601240548099035201e40a180dd01e2031400b80d303b2038401581290422038c18f854f08d208ac11386e506a21b3c132402b83b201e40a180dd01e2002c06280d300920404015878301ce229423680871476135476f4079a3fe034a03ac37b01ad01a613b8283050e148c320400b8016006c03181468017002c00d809500d20e4c524406980ea01a400d806101f602540248157043219f403c854f063e11a46f68061072e11b447f888d02c606cc42d8885028a089a034c3510036044c03480950702028c052c2fd0671028e1a8801b1bda0252005c00b0092028a047c061011d028e1bd8156811f008c047403d807a0364832833c811f023c030806c811f01840a78051008605cc069408786fe0fe40028365011e021c1e6825b050618d204fc01102a500c63dd84d3098e0df41a58031068e1ef426887c10f6e15a42b5855f0ade027c06d83e90179027e04f801d0101027e04f87c5096e10c43dc86510cb21f0c36887b4813f146432487b3240a1ed204ec04900e6054c08880610291025604a801102a9025602481568057046c015408d86f6020a045c37b010102161bd814880ab012400e80b0809301248fc815901a501268fc80018a26010c20680008087007402281e7032200860128064803b004400e809b06f600840a18008807f077c04d4039824a1ae4090401d802200740198093009200641bd806d03c6017c03f80c300de00bc9588ff7024a07440268121209e1b648d6402f80be078c03f817d085200e200ec37b00420864049801102860192008c37b0007000c04980111c7a041a008c01d23fe0084031801d1c7a000c08b8369020a03242a281430126037400882270fde11a42b58094802303fc08481170a260d5c0468a3b04be4564008837d0926127c1d681c50faa084c021810a803b000c71e80848007018c04985130042050c00e802f022601a403a814706d228ec12f91ff0a8a0ce424c849f01ba05b405283ad0b2600fc03c8469000604540ec80e90426027c021c39703f61f3201fd1ff02da11e42b588a51002114c05a402f8286024c01f80cd027e05041b48a3b04be47fc0648339093e037409783a9075a164c021853f0a823b9401780bb08f218043589209024d010e12f80cd027e28ec24f902506d20ce41d6849923fe144c02191c90836022c1cb838f08f202ec075818a808704bc0be81670922226c14c82470fb100fe2a2823b007e02741b491ff03b20ce407680d10752001a01fc545047606a40a18093019200fc1b491ff067203741d4804306fe0df402a85b906ae047c060800703b2033a02ac45308d202ba021c36906720324063845308d2010c05780550ec2028a063c36906720eb451d849f04be16e41ab80c722c2059408c80c1204a44c2063c3691476031c05e87bf099a067a05ec3970179031e772846d017b13543dc403f819215140a180930ad611e41b48a3b23fe2294810833901ba0df43f787bf23ca13643fd401d804205f4031801d003e03d400c8369147615140d480c9067212645298123017a03cc2b580c7007e22aa063c8a50ad60d5c08e819f0992133445987bf07ba251445640bd863e488c0ec816a81270174012403f806a28ec25585130286086445484d909aa24ac462820303fe00fc3f780c9018e02f40b788e3046e024c861416f8b6e09142e5408980320e9c027c6c7209d00e601280ef018601bc04d80dd0a8d006e0128048801300940ef8064800f0964086801b035202fc0038089030a1ab400486930071001e05f86d30daa1ab434a92b5000e0632000c001009d05b600082d680e30004038416b8002090a0b3c00105690596000899082c300044d2415f8002269a0aec0011341055e0008ab882ab000455d4153800230ea0a8c0011759053e00086fa829b000460e414b800230020a4c0011789051e0008aaa828300045fd413f8002263209ec001173904ee0008b98826f00044bf413580022e52099c001172d04c60008b86825f00045c6412d80022602095c001182504a60008bb0824f00045d24125800216f2091c00117d50486000854a823f00045c7411d8002306208cc0011325045e0008bcc822b0004556411380022532085c001179504260008984820f0004553410580022f52081c001171103fe000898681f7000455240f980022efa07bc001175d03d60008c2e81e7000461f40f180022e6a077c00106f103b60008b9281cf000462140e58002300a071c001189503860008bf081bf00045e340db800230d206bc0011879034e000837681a3000460540cf8002301a065c0011781030e0008362818300045f240bb80022ffa05cc0011785)) (q (ReplayFast.packedGroup 5 0x3cc00880051492111c04780dd01ea0da40658135001602fc0298049071a018c0a9811d003e0d5c2a785b88023003c0018014801f024c0008009000a2924004800500021ff4024808f01ba157c005801108e6004c1d480d906d2006c0318085000211cc00b810f017e0064045800f029605340279190801f17d400787f306ae02b200cc00100320084041401380020024024808f01ba00142af800b0022004c08780bf003a006404180630043009c0a0401d8022002c0008009011e037400980bf088e0eac1364013801201240478084802303b4009800b22820042009c009011e04c409b812d0006000401a80c9000a0374009811f06ae012409d87fd149222941b4803d0fc604f2009c009006a001409b800300020d940e785268013000c00e800d0006007409a80090002004c149811c802702cc0098000803b008402480110012024c005801d00020dec149814c803b08e400e402180020174003401d86f602c200dc00303a60002008c37b027500360248001013e035a004c00301ea0124046400380020024001838114920da400680110076015c052401180020da45248293067200041c083ad0766104c1ba84f509e605940088013a11a0174005401182ba016c2c9400d80060004524847b070238f40048293025a04dc099811f01da04c408181f700160bf41b54003800200341af837d00360024206804900aa000c19c825f1c7a018c7e581610296025c04083ad038a00a403d400d801a00240498011026202e4055800b211a03e2008c093001a0374005801b001200041b48011003a103402a908d002500760388009026603b41df8357030d004600d80011476000425480110299006e000805d0055003600681430056016406f401380020124001808280130004004805d0009002606a8001804a00040028387011e008c036802d0002023c061801b01de02fc0128005070e008c03683f91fe204840ac8051006200243fe807f067a043403281eb024a3ecc15880131f7249ec023401380fe000404780c3003603bc05f8025000a0564022802300da1c2406e804120aa17dc3f04009804a0004002802300da01440a790128003002400080d28013004c0108013001200bc04d4013802601040ac804500be00cc2a7805f0066006c01b81a90136008c0368ecb003a03ba01bc02300da02dc00e80ef1fee3ff47e7806f009a012c26d84d3077e22b2017c05f005d007605b802300da006c11a801c805f00c403f80c3004601b405b802f0332074401c402f804600bc036403183c6008200ec06f211a0132009c159016e028401f802300da014400981790099004e037802300da) (q (ReplayFast.packedGroup 2 0x40308005001200340298007014e101c0ad4007800a000400480610196003402e800b000e02cc22981510236465c183811c8013000c8ff8000800f0014001800123fe03d2002c00100ba0dec0008e3d012e000c0af816100ee01840a4808d0016001c1c687fd029a07dc05840038006003c0008009114a) (ReplayFast.packedGroup 0 0x91f900060004002800900ce014c00680910006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30710 : (runProg 6 (evenMask 217) (s30710,get4 s30710 0) p30710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h70 h71 h78 h98 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u72 := (R (R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78) u102 102)
  have u86 := (R (R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78) u102 102)
  have u22 := (R u86 Z1095 86)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s30710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5038,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1156,Z6390,Z1156,Z1156⟩,⟨(R u101 Z2313 101),(R Z7115 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3187,Z7543,Z3187,Z3187⟩⟩,⟨⟨Z471,Z5264,Z471,Z471⟩,⟨(R u91 Z1387 91),(R Z6643 u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2483 u108 108),(R Z7220 u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3317,Z7642,Z3317,Z3317⟩⟩,⟨⟨Z672,Z5714,Z672,Z672⟩,⟨(R u91 Z1580 91),Z6788,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2775 u22 22) u53 53),Z7323,(R (R Z2775 u22 22) u53 53),(R (R Z2775 u22 22) u53 53)⟩,⟨Z3598,(R Z7780 u108 108),Z3598,Z3598⟩⟩,⟨⟨Z887,(R Z6104 u71 71),Z887,Z887⟩,⟨(R u101 Z1987 101),Z6882,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2935 121),(R Z7427 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5074 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1219,Z6462,Z1219,Z1219⟩,⟨Z2382,(R Z7144 u71 71),Z2382,Z2382⟩,⟨Z3219,Z7566,Z3219,Z3219⟩⟩,⟨⟨(R u27 Z528 27),Z5362,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1424 91),(R Z6731 u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u116 Z2571 116),(R Z7241 u108 108),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3388,(R Z7670 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z733,Z5765,Z733,Z733⟩,⟨Z1641,(R Z6811 u108 108),Z1641,Z1641⟩,⟨(R (R Z2832 u39 39) u53 53),Z7344,(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩,⟨Z3691,Z7807,Z3691,Z3691⟩⟩,⟨⟨(R u91 Z973 91),(R Z6150 u71 71),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2100 121),(R Z7054 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2955 57),Z7462,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4924⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5116 u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u86 (R u72 Z1243 72) 86),Z6503,(R u86 (R u72 Z1243 72) 86),(R u86 (R u72 Z1243 72) 86)⟩,⟨Z2432,(R Z7164 u71 71),Z2432,Z2432⟩,⟨Z3266,(R Z7598 u108 108),Z3266,Z3266⟩⟩,⟨⟨Z578,Z5540,Z578,Z578⟩,⟨Z1495,Z6750,Z1495,Z1495⟩,⟨Z2632,Z7270,Z2632,Z2632⟩,⟨Z3469,Z7702,Z3469,Z3469⟩⟩,⟨⟨(R Z776 u71 71),Z5852,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6831,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2861,Z7376,Z2861,Z2861⟩,⟨Z3786,Z7834,Z3786,Z3786⟩⟩,⟨⟨(R (R (R Z1066 u5 5) u22 22) u53 53),(R Z6206 u108 108),(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,⟨Z2196,(R Z7076 u71 71),Z2196,Z2196⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7489,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4949⟩⟩,⟨⟨⟨(R u72 (R u70 Z394 70) 72),(R Z5168 u78 78),(R u72 (R u70 Z394 70) 72),(R u72 (R u70 Z394 70) 72)⟩,⟨Z1345,Z6596,Z1345,Z1345⟩,⟨Z2450,Z7197,Z2450,Z2450⟩,⟨Z3294,Z7618,Z3294,Z3294⟩⟩,⟨⟨(R Z615 u108 108),Z5610,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1524 u22 22),Z6768,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u116 Z2694 116),Z7298,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3525,Z7721,Z3525,Z3525⟩⟩,⟨⟨(R u72 Z812 72),Z5982,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6860,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 Z2892 116),Z7403,(R u116 Z2892 116),(R u116 Z2892 116)⟩,Z3858⟩,⟨⟨(R u86 Z1134 86),Z6318,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2233,(R Z7095 u71 71),Z2233,Z2233⟩,⟨(R u121 Z3138 121),Z7513,(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5051,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1183,Z6402,Z1183,Z1183⟩,⟨(R u101 Z2322 101),(R Z7120 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3198,(R Z7547 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z482,Z5294,Z482,Z482⟩,⟨(R u91 Z1391 91),Z6662,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2503 57),Z7225,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3326,Z7655,Z3326,Z3326⟩⟩,⟨⟨Z678,Z5735,Z678,Z678⟩,⟨(R u91 Z1590 91),Z6793,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u86 Z2788 86),Z7327,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3613,Z7786,Z3613,Z3613⟩⟩,⟨⟨(R Z906 u22 22),(R Z6118 u71 71),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z2009 u71 71),(R Z7039 u71 71),(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨(R u121 Z2939 121),Z7432,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4909 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5081 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1225 u8 8) u22 22),Z6470,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z7149 u71 71),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3245,(R Z7571 u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u91 Z546 91),Z5374,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1428 91),(R Z6735 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u116 (R u98 Z2579 98) 116),Z7246,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,⟨Z3413,Z7675,Z3413,Z3413⟩⟩,⟨⟨Z742,Z5772,Z742,Z742⟩,⟨Z1652,Z6816,Z1652,Z1652⟩,⟨Z2840,Z7350,Z2840,Z2840⟩,⟨Z3725,Z7815,Z3725,Z3725⟩⟩,⟨⟨Z1001,(R Z6162 u71 71),Z1001,Z1001⟩,⟨Z2117,(R Z7060 u71 71),Z2117,Z2117⟩,⟨(R u121 Z2976 121),Z7467,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4929⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5123 u78 78),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6514,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2436,(R Z7171 u71 71),Z2436,Z2436⟩,⟨Z3271,Z7603,Z3271,Z3271⟩⟩,⟨⟨Z583,Z5562,Z583,Z583⟩,⟨Z1501,Z6755,Z1501,Z1501⟩,⟨(R u116 Z2675 116),(R Z7276 u108 108),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3473,Z7706,Z3473,Z3473⟩⟩,⟨⟨Z781,Z5872,Z781,Z781⟩,⟨(R Z1813 u97 97),Z6836,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2868,(R Z7381 u108 108),Z2868,Z2868⟩,⟨Z3810,Z7841,Z3810,Z3810⟩⟩,⟨⟨(R u86 Z1073 86),Z6236,(R u86 Z1073 86),(R u86 Z1073 86)⟩,⟨(R Z2217 u108 108),(R Z7081 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3074 u52 52),Z7495,(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z4969⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5195,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1356,Z6608,Z1356,Z1356⟩,⟨Z2454,Z7203,Z2454,Z2454⟩,⟨Z3303,Z7624,Z3303,Z3303⟩⟩,⟨⟨Z621,Z5628,Z621,Z621⟩,⟨(R u86 Z1531 86),Z6773,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u116 Z2699 116),Z7304,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3548,Z7726,Z3548,Z3548⟩⟩,⟨⟨(R u72 Z823 72),Z5996,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6864 u108 108),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 Z2897 116),Z7408,(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3862⟩,⟨⟨(R u86 (R u70 Z1138 70) 86),Z6340,(R u86 (R u70 Z1138 70) 86),(R u86 (R u70 Z1138 70) 86)⟩,⟨Z2240,(R (R Z7100 u71 71) u108 108),Z2240,Z2240⟩,⟨(R u121 Z3149 121),Z7517,(R u121 Z3149 121),(R u121 Z3149 121)⟩,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5059 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1196,(R Z6422 u108 108),Z1196,Z1196⟩,⟨(R Z2352 u45 45),(R Z7125 u71 71),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3204,Z7552,Z3204,Z3204⟩⟩,⟨⟨Z489,Z5339,Z489,Z489⟩,⟨(R u27 Z1395 27),Z6670,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2525 121),Z7230,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3353,(R Z7660 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z687,Z5748,Z687,Z687⟩,⟨(R u91 Z1597 91),Z6798,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2800 u102 102),Z7334,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3645,(R Z7797 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u86 Z916 86),(R Z6134 u71 71),(R u86 Z916 86),(R u86 Z916 86)⟩,⟨(R u72 Z2047 72),(R Z7045 u71 71),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u121 Z2944 121),Z7441,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4913 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5087 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1232,Z6482,Z1232,Z1232⟩,⟨Z2414,(R (R Z7153 u71 71) u108 108),Z2414,Z2414⟩,⟨Z3257,Z7576,Z3257,Z3257⟩⟩,⟨⟨(R u91 Z555 91),Z5401,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1455,(R Z6740 u71 71),Z1455,Z1455⟩,⟨(R u98 Z2587 98),Z7260,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3441,Z7680,Z3441,Z3441⟩⟩,⟨⟨Z760,Z5820,Z760,Z760⟩,⟨Z1657,Z6821,Z1657,Z1657⟩,⟨Z2850,Z7364,Z2850,Z2850⟩,⟨Z3743,(R Z7820 u108 108),Z3743,Z3743⟩⟩,⟨⟨(R u116 Z1031 116),Z6178,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u98 Z2152 98),(R Z7066 u71 71),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2980 121),(R Z7472 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4935⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z5136 u78 78),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6526,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2441,Z7176,Z2441,Z2441⟩,⟨Z3276,Z7609,Z3276,Z3276⟩⟩,⟨⟨Z596,Z5588,Z596,Z596⟩,⟨Z1507,Z6759,Z1507,Z1507⟩,⟨(R u116 Z2684 116),Z7284,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3491,Z7711,Z3491,Z3491⟩⟩,⟨⟨(R Z799 u8 8),Z5964,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1818,Z6850,Z1818,Z1818⟩,⟨Z2875,Z7386,Z2875,Z2875⟩,Z3820⟩,⟨⟨(R u86 (R u70 Z1124 70) 86),Z6248,(R u86 (R u70 Z1124 70) 86),(R u86 (R u70 Z1124 70) 86)⟩,⟨Z2222,(R Z7086 u71 71),Z2222,Z2222⟩,⟨(R Z3101 u108 108),Z7501,(R Z3101 u108 108),(R Z3101 u108 108)⟩,Z4980⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5205,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1378 91),Z6620,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2465,(R Z7208 u108 108),Z2465,Z2465⟩,⟨Z3309,Z7631,Z3309,Z3309⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5648,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1539,Z6779,Z1539,Z1539⟩,⟨(R u101 Z2736 101),Z7309,(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3570,(R Z7769 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z836 1),(R Z6004 u108 108),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 Z1896 101),Z6869,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2909,Z7414,Z2909,Z2909⟩,Z3868⟩,⟨⟨(R u86 Z1143 86),Z6354,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2245,(R Z7105 u71 71),Z2245,Z2245⟩,⟨Z3167,(R Z7532 u108 108),Z3167,Z3167⟩,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5064 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,Z6444,Z1201,Z1201⟩,⟨(R (R Z2377 u78 78) u102 102),(R Z7139 u71 71),(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,⟨Z3208,Z7558,Z3208,Z3208⟩⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z5350,(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,⟨(R u27 Z1403 27),Z6702,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2541,Z7235,Z2541,Z2541⟩,⟨Z3382,Z7665,Z3382,Z3382⟩⟩,⟨⟨Z726,Z5752,Z726,Z726⟩,⟨Z1621,Z6806,Z1621,Z1621⟩,⟨Z2824,Z7338,Z2824,Z2824⟩,⟨Z3656,(R Z7802 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z6142 u71 71) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z2058 u102 102),(R Z7050 u71 71),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u57 Z2948 57),Z7455,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4918 u78 78)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5106 u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u86 Z1238 86),Z6490,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2420,(R Z7158 u71 71),Z2420,Z2420⟩,⟨Z3262,Z7583,Z3262,Z3262⟩⟩,⟨⟨Z565,Z5517,Z565,Z565⟩,⟨Z1483,(R Z6745 u71 71),Z1483,Z1483⟩,⟨(R u116 Z2621 116),(R Z7265 u108 108),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3447,Z7697,Z3447,Z3447⟩⟩,⟨⟨(R Z772 u71 71),Z5848,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z6826,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,⟨Z2856,Z7371,Z2856,Z2856⟩,⟨Z3756,(R Z7826 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z1036,Z6190,Z1036,Z1036⟩,⟨(R u98 Z2163 98),(R Z7071 u71 71),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7480,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4945⟩⟩,⟨⟨⟨(R u72 (R u70 Z390 70) 72),(R Z5149 u78 78),(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨Z1324,Z6572,Z1324,Z1324⟩,⟨Z2445,Z7186,Z2445,Z2445⟩,⟨Z3283,(R Z7613 u108 108),Z3283,Z3283⟩⟩,⟨⟨Z608,Z5598,Z608,Z608⟩,⟨Z1516,Z6764,Z1516,Z1516⟩,⟨(R u116 Z2688 116),Z7292,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3517,(R Z7716 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u72 Z808 72),Z5972,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1836,Z6855,Z1836,Z1836⟩,⟨(R u116 Z2886 116),Z7395,(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3828⟩,⟨⟨(R u86 (R u70 Z1129 70) 86),Z6284,(R u86 (R u70 Z1129 70) 86),(R u86 (R u70 Z1129 70) 86)⟩,⟨Z2229,(R Z7090 u71 71),Z2229,Z2229⟩,⟨(R u57 Z3118 57),Z7506,(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4987⟩⟩,⟨⟨⟨Z455,Z5237,Z455,Z455⟩,⟨(R u91 Z1382 91),(R Z6629 u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2475,Z7213,Z2475,Z2475⟩,⟨Z3313,(R Z7636 u108 108),Z3313,Z3313⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z5691,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R u27 Z1560 27),Z6784,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2745 101),Z7314,(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3579,Z7774,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z875 65),Z6020,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6875,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u121 Z2931 121),Z7421,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3880⟩,⟨⟨Z1151,Z6370,Z1151,Z1151⟩,⟨(R u101 Z2304 101),(R Z7110 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3174,Z7537,Z3174,Z3174⟩,Z5032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5039,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1157,Z6392,Z1157,Z1157⟩,⟨(R u101 Z2316 101),(R Z7116 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3192,Z7544,Z3192,Z3192⟩⟩,⟨⟨Z478,Z5269,Z478,Z478⟩,⟨(R u91 Z1388 91),(R Z6644 u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2484 u108 108),Z7221,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3319,Z7652,Z3319,Z3319⟩⟩,⟨⟨Z674,Z5725,Z674,Z674⟩,⟨(R u91 Z1584 91),Z6790,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u86 Z2783 86),Z7324,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3599,Z7782,Z3599,Z3599⟩⟩,⟨⟨Z898,(R Z6110 u71 71),Z898,Z898⟩,⟨(R u101 Z1995 101),Z6883,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2936 121),Z7428,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4905 u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5075 u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1222 u8 8) u22 22),Z6464,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2388,(R (R Z7145 u71 71) u108 108),Z2388,Z2388⟩,⟨Z3234,Z7567,Z3234,Z3234⟩⟩,⟨⟨(R u27 Z531 27),Z5370,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1425 91),(R Z6732 u71 71),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u98 Z2573 98),Z7242,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3390,(R Z7671 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z735,Z5766,Z735,Z735⟩,⟨Z1642,Z6812,Z1642,Z1642⟩,⟨Z2834,Z7345,Z2834,Z2834⟩,⟨Z3694,Z7809,Z3694,Z3694⟩⟩,⟨⟨(R u91 Z977 91),(R Z6152 u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2102 121),(R Z7055 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2973 121),Z7463,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4925⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5117 u78 78),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u72 Z1247 72),Z6504,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2433,(R Z7165 u71 71),Z2433,Z2433⟩,⟨Z3268,Z7599,Z3268,Z3268⟩⟩,⟨⟨Z579,Z5544,Z579,Z579⟩,⟨Z1496,Z6751,Z1496,Z1496⟩,⟨Z2639,Z7271,Z2639,Z2639⟩,⟨Z3470,Z7703,Z3470,Z3470⟩⟩,⟨⟨Z777,Z5869,Z777,Z777⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6832 u108 108),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2862,(R Z7377 u108 108),Z2862,Z2862⟩,⟨Z3787,Z7835,Z3787,Z3787⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u22 22) u53 53),Z6222,(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,⟨Z2207,(R Z7077 u71 71),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7492,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4950⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),(R Z5174 u78 78),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1347,(R Z6602 u108 108),Z1347,Z1347⟩,⟨Z2451,Z7199,Z2451,Z2451⟩,⟨Z3297,Z7620,Z3297,Z3297⟩⟩,⟨⟨(R Z616 u108 108),Z5613,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1526 u22 22),Z6770,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u116 Z2695 116),Z7299,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3545,Z7722,Z3545,Z3545⟩⟩,⟨⟨Z813,Z5984,Z813,Z813⟩,⟨(R u98 Z1848 98),Z6861,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2893,(R Z7404 u108 108),Z2893,Z2893⟩,Z3859⟩,⟨⟨(R u86 (R u70 Z1135 70) 86),Z6320,(R u86 (R u70 Z1135 70) 86),(R u86 (R u70 Z1135 70) 86)⟩,⟨Z2234,(R Z7096 u71 71),Z2234,Z2234⟩,⟨(R u121 Z3142 121),Z7514,(R u121 Z3142 121),(R u121 Z3142 121)⟩,Z5002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5052,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1187,Z6404,Z1187,Z1187⟩,⟨Z2325,(R (R Z7121 u71 71) u108 108),Z2325,Z2325⟩,⟨Z3200,(R Z7549 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z483,Z5329,Z483,Z483⟩,⟨(R u91 Z1392 91),Z6664,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2516 121),Z7226,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3339,Z7657,Z3339,Z3339⟩⟩,⟨⟨Z681,Z5736,Z681,Z681⟩,⟨(R u91 Z1591 91),Z6794,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u86 Z2792 86),Z7329,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3620,Z7788,Z3620,Z3620⟩⟩,⟨⟨(R Z908 u22 22),(R Z6122 u71 71),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z2011,(R Z7040 u71 71),Z2011,Z2011⟩,⟨(R u121 Z2940 121),Z7433,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4910 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5084 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1227 u8 8) u22 22),Z6472,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z2407 u39 39),(R Z7150 u71 71),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3246,Z7572,Z3246,Z3246⟩⟩,⟨⟨(R u91 Z548 91),Z5378,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),(R Z6736 u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u116 (R u98 Z2581 98) 116),Z7247,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,⟨Z3415,Z7676,Z3415,Z3415⟩⟩,⟨⟨Z751,Z5783,Z751,Z751⟩,⟨Z1653,Z6817,Z1653,Z1653⟩,⟨Z2841,Z7351,Z2841,Z2841⟩,⟨Z3726,Z7816,Z3726,Z3726⟩⟩,⟨⟨(R Z1011 u52 52),(R Z6166 u71 71),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z2130,(R (R Z7061 u71 71) u108 108),Z2130,Z2130⟩,⟨(R u121 Z2977 121),(R Z7468 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4930⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5127 u78 78),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6516,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2437,(R Z7172 u71 71),Z2437,Z2437⟩,⟨Z3273,(R Z7605 u108 108),Z3273,Z3273⟩⟩,⟨⟨Z584,Z5568,Z584,Z584⟩,⟨Z1503,Z6756,Z1503,Z1503⟩,⟨(R u116 Z2676 116),Z7278,(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3475,Z7707,Z3475,Z3475⟩⟩,⟨⟨Z789,(R Z5958 u71 71),Z789,Z789⟩,⟨(R Z1814 u97 97),Z6837,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2869,(R Z7382 u108 108),Z2869,Z2869⟩,⟨Z3811,Z7846,Z3811,Z3811⟩⟩,⟨⟨(R u86 Z1077 86),Z6238,(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨(R Z2219 u108 108),(R Z7082 u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3076 u52 52),Z7496,(R Z3076 u52 52),(R Z3076 u52 52)⟩,Z4972⟩⟩,⟨⟨⟨Z429,Z5197,Z429,Z429⟩,⟨Z1357,Z6610,Z1357,Z1357⟩,⟨Z2455,Z7204,Z2455,Z2455⟩,⟨Z3304,Z7625,Z3304,Z3304⟩⟩,⟨⟨Z624,Z5634,Z624,Z624⟩,⟨Z1533,Z6774,Z1533,Z1533⟩,⟨(R u101 Z2729 101),Z7305,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3550,Z7730,Z3550,Z3550⟩⟩,⟨⟨(R Z826 u78 78),Z5998,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u98 Z1857 98),(R Z6866 u108 108),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u116 Z2902 116),Z7409,(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3863⟩,⟨⟨(R u86 Z1139 86),Z6342,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2241,(R Z7101 u71 71),Z2241,Z2241⟩,⟨(R u121 Z3150 121),Z7519,(R u121 Z3150 121),(R u121 Z3150 121)⟩,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5060 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1197 u71 71),Z6438,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z2356,(R Z7126 u71 71),Z2356,Z2356⟩,⟨Z3205,Z7554,Z3205,Z3205⟩⟩,⟨⟨Z495,Z5340,Z495,Z495⟩,⟨(R u27 Z1398 27),Z6672,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2529 121),(R Z7231 u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3355,Z7661,Z3355,Z3355⟩⟩,⟨⟨Z690,Z5749,Z690,Z690⟩,⟨(R u91 Z1598 91),(R Z6799 u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2806,Z7335,Z2806,Z2806⟩,⟨Z3647,(R Z7798 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u86 Z920 86),(R Z6136 u71 71),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u72 Z2055 72),(R (R Z7046 u71 71) u108 108),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2945 121),Z7443,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4914 u78 78)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z5102 u78 78),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u72 Z1233 72),Z6484,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2415,(R (R Z7155 u71 71) u108 108),Z2415,Z2415⟩,⟨Z3258,Z7580,Z3258,Z3258⟩⟩,⟨⟨(R u91 Z557 91),Z5412,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1470,(R (R Z6741 u71 71) u108 108),Z1470,Z1470⟩,⟨Z2594,Z7262,Z2594,Z2594⟩,⟨Z3443,Z7681,Z3443,Z3443⟩⟩,⟨⟨Z763,Z5821,Z763,Z763⟩,⟨Z1658,(R Z6822 u108 108),Z1658,Z1658⟩,⟨Z2853,Z7365,Z2853,Z2853⟩,⟨Z3750,(R Z7821 u108 108),Z3750,Z3750⟩⟩,⟨⟨(R u116 Z1033 116),Z6180,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u98 Z2160 98),(R Z7068 u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2981 121),Z7474,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4938⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z5141 u78 78),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1307,Z6530,Z1307,Z1307⟩,⟨Z2442,Z7180,Z2442,Z2442⟩,⟨Z3277,Z7610,Z3277,Z3277⟩⟩,⟨⟨Z602,Z5590,Z602,Z602⟩,⟨Z1510,Z6761,Z1510,Z1510⟩,⟨(R u116 Z2685 116),Z7285,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3493,(R Z7712 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R Z801 u8 8),Z5966,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1823,Z6851,Z1823,Z1823⟩,⟨Z2879,Z7387,Z2879,Z2879⟩,Z3823⟩,⟨⟨(R u86 Z1125 86),Z6250,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2224,(R Z7087 u71 71),Z2224,Z2224⟩,⟨Z3105,Z7503,Z3105,Z3105⟩,Z4981⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5224,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),Z6622,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2469,Z7209,Z2469,Z2469⟩,⟨Z3310,Z7632,Z3310,Z3310⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z5656,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u86 Z1541 86),Z6780,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u101 Z2738 101),Z7311,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3574,Z7770,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z840 1),Z6006,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 Z1901 101),Z6871,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2926 57),Z7415,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3874⟩,⟨⟨Z1148,Z6356,Z1148,Z1148⟩,⟨Z2246,(R Z7106 u71 71),Z2246,Z2246⟩,⟨Z3168,Z7533,Z3168,Z3168⟩,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5066 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1206,Z6450,Z1206,Z1206⟩,⟨(R (R Z2379 u78 78) u102 102),(R Z7140 u71 71),(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,⟨Z3209,Z7560,Z3209,Z3209⟩⟩,⟨⟨(R Z509 u66 66),Z5352,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1421 91),Z6704,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2562 u34 34) u52 52),Z7236,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,⟨Z3384,Z7666,Z3384,Z3384⟩⟩,⟨⟨Z728,Z5761,Z728,Z728⟩,⟨Z1622,Z6807,Z1622,Z1622⟩,⟨(R (R Z2827 u39 39) u53 53),Z7340,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩,⟨Z3658,Z7803,Z3658,Z3658⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z6144 u71 71) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u57 Z2080 57),(R Z7051 u71 71),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2950 57),Z7458,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4919 u78 78)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5108 u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u86 (R u72 Z1239 72) 86),Z6492,(R u86 (R u72 Z1239 72) 86),(R u86 (R u72 Z1239 72) 86)⟩,⟨Z2429,(R Z7160 u71 71),Z2429,Z2429⟩,⟨Z3263,Z7585,Z3263,Z3263⟩⟩,⟨⟨Z567,Z5532,Z567,Z567⟩,⟨Z1487,(R Z6746 u71 71),Z1487,Z1487⟩,⟨(R u116 Z2623 116),Z7266,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3449,(R Z7698 u108 108),Z3449,Z3449⟩⟩,⟨⟨Z773,Z5849,Z773,Z773⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z6827,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,⟨Z2857,Z7372,Z2857,Z2857⟩,⟨Z3757,(R Z7830 u108 108),Z3757,Z3757⟩⟩,⟨⟨Z1042,Z6200,Z1042,Z1042⟩,⟨(R Z2166 u108 108),(R Z7073 u71 71),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7481,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4946⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(R Z5153 u78 78),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1329,Z6584,Z1329,Z1329⟩,⟨Z2446,Z7190,Z2446,Z2446⟩,⟨Z3291,(R Z7615 u108 108),Z3291,Z3291⟩⟩,⟨⟨Z612,Z5600,Z612,Z612⟩,⟨Z1519,Z6765,Z1519,Z1519⟩,⟨(R u116 Z2689 116),Z7293,(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3519,(R Z7717 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z809,Z5974,Z809,Z809⟩,⟨(R (R Z1841 u34 34) u52 52),(R Z6856 u108 108),(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,⟨Z2887,Z7396,Z2887,Z2887⟩,Z3829⟩,⟨⟨(R u86 Z1130 86),Z6294,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z2230,(R Z7092 u71 71),Z2230,Z2230⟩,⟨(R u121 Z3132 121),Z7507,(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4991⟩⟩,⟨⟨⟨Z459,Z5239,Z459,Z459⟩,⟨(R u91 Z1383 91),(R Z6631 u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2476,Z7214,Z2476,Z2476⟩,⟨Z3314,Z7637,Z3314,Z3314⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z5709,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R u27 Z1565 27),Z6785,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2746 101),Z7317,(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3589,Z7775,Z3589,Z3589⟩⟩,⟨⟨Z878,Z6022,Z878,Z878⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6876,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u121 Z2932 121),Z7423,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3881⟩,⟨⟨Z1152,Z6372,Z1152,Z1152⟩,⟨(R u101 Z2307 101),(R (R Z7111 u71 71) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3178,(R Z7539 u108 108),Z3178,Z3178⟩,Z5033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5040,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1158,Z6394,Z1158,Z1158⟩,⟨(R u101 Z2317 101),(R Z7117 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3194,Z7545,Z3194,Z3194⟩⟩,⟨⟨Z480,Z5273,Z480,Z480⟩,⟨(R u91 Z1389 91),(R Z6646 u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2486 u108 108),Z7222,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3320,(R Z7653 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z675,Z5729,Z675,Z675⟩,⟨(R u91 Z1585 91),Z6791,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2784,(R Z7325 u108 108),Z2784,Z2784⟩,⟨Z3603,Z7784,Z3603,Z3603⟩⟩,⟨⟨(R Z904 u22 22),(R Z6114 u71 71),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1996 101),(R Z7037 u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2937 121),Z7429,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4907 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5076 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1223 u22 22),(R Z6466 u108 108),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z7146 u71 71),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3239,Z7569,Z3239,Z3239⟩⟩,⟨⟨(R u91 Z541 91),Z5371,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1426 91),(R Z6733 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u98 Z2577 98),Z7243,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3403,(R Z7672 u108 108),Z3403,Z3403⟩⟩,⟨⟨Z738,Z5770,Z738,Z738⟩,⟨Z1648,Z6813,Z1648,Z1648⟩,⟨Z2837,Z7347,Z2837,Z2837⟩,⟨Z3696,Z7810,Z3696,Z3696⟩⟩,⟨⟨Z989,(R Z6158 u71 71),Z989,Z989⟩,⟨(R u121 Z2106 121),(R Z7056 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2974 121),Z7465,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4926⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5119 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6510,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2434,(R Z7166 u71 71),Z2434,Z2434⟩,⟨Z3269,Z7600,Z3269,Z3269⟩⟩,⟨⟨Z580,Z5547,Z580,Z580⟩,⟨Z1498,Z6752,Z1498,Z1498⟩,⟨Z2646,(R Z7272 u108 108),Z2646,Z2646⟩,⟨Z3471,Z7704,Z3471,Z3471⟩⟩,⟨⟨Z778,Z5870,Z778,Z778⟩,⟨Z1799,Z6833,Z1799,Z1799⟩,⟨Z2863,(R Z7378 u108 108),Z2863,Z2863⟩,⟨Z3789,Z7836,Z3789,Z3789⟩⟩,⟨⟨(R u86 Z1069 86),Z6224,(R u86 Z1069 86),(R u86 Z1069 86)⟩,⟨Z2209,(R Z7079 u71 71),Z2209,Z2209⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7493,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4951⟩⟩,⟨⟨⟨(R u72 (R Z404 u71 71) 72),(R Z5176 u78 78),(R u72 (R Z404 u71 71) 72),(R u72 (R Z404 u71 71) 72)⟩,⟨Z1354,(R Z6604 u108 108),Z1354,Z1354⟩,⟨Z2452,Z7200,Z2452,Z2452⟩,⟨Z3299,Z7621,Z3299,Z3299⟩⟩,⟨⟨(R Z617 u108 108),Z5615,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u86 Z1528 86),Z6771,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u116 Z2696 116),(R Z7300 u108 108),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3546,Z7724,Z3546,Z3546⟩⟩,⟨⟨(R u72 Z820 72),Z5986,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u116 Z1850 116),Z6862,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2894,Z7405,Z2894,Z2894⟩,Z3860⟩,⟨⟨(R u86 Z1136 86),Z6326,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2238,(R Z7098 u71 71),Z2238,Z2238⟩,⟨(R u121 Z3143 121),(R Z7515 u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z5005⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z5053,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1189,Z6418,Z1189,Z1189⟩,⟨Z2329,(R Z7122 u71 71),Z2329,Z2329⟩,⟨Z3201,(R Z7550 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z484,Z5333,Z484,Z484⟩,⟨(R u91 Z1393 91),Z6666,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2519 121),Z7227,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3351,Z7658,Z3351,Z3351⟩⟩,⟨⟨Z683,Z5737,Z683,Z683⟩,⟨(R u91 Z1592 91),Z6795,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u86 Z2794 86),Z7330,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3642,Z7794,Z3642,Z3642⟩⟩,⟨⟨(R Z909 u22 22),(R Z6124 u71 71),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R (R Z2036 u8 8) u39 39),(R Z7041 u71 71),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u121 Z2941 121),Z7436,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4911 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5085 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1229 86),Z6474,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2409,(R Z7151 u71 71),Z2409,Z2409⟩,⟨Z3247,Z7573,Z3247,Z3247⟩⟩,⟨⟨(R u91 Z550 91),Z5393,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1447,(R Z6737 u71 71),Z1447,Z1447⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7257,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,⟨Z3417,Z7677,Z3417,Z3417⟩⟩,⟨⟨Z753,Z5785,Z753,Z753⟩,⟨Z1654,Z6818,Z1654,Z1654⟩,⟨Z2842,Z7352,Z2842,Z2842⟩,⟨Z3727,Z7817,Z3727,Z3727⟩⟩,⟨⟨(R u116 Z1022 116),(R Z6168 u71 71),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u98 Z2148 98),(R Z7062 u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2978 121),(R Z7469 u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4933⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5128 u78 78),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6522,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2439,Z7174,Z2439,Z2439⟩,⟨Z3274,Z7606,Z3274,Z3274⟩⟩,⟨⟨Z592,Z5581,Z592,Z592⟩,⟨Z1504,(R Z6757 u108 108),Z1504,Z1504⟩,⟨(R u116 Z2677 116),Z7280,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3488,Z7709,Z3488,Z3488⟩⟩,⟨⟨Z793,(R Z5960 u71 71),Z793,Z793⟩,⟨(R Z1815 u97 97),Z6838,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2873,Z7383,Z2873,Z2873⟩,⟨Z3817,Z7847,Z3817,Z3817⟩⟩,⟨⟨Z1086,Z6240,Z1086,Z1086⟩,⟨(R Z2220 u108 108),(R Z7083 u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u116 Z3089 116),Z7498,(R u116 Z3089 116),(R u116 Z3089 116)⟩,Z4975⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5201,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z6612,Z1358,Z1358⟩,⟨Z2463,Z7206,Z2463,Z2463⟩,⟨Z3305,Z7626,Z3305,Z3305⟩⟩,⟨⟨(R Z639 u5 5),Z5636,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u86 Z1535 86),Z6776,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u101 Z2732 101),Z7307,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3564,Z7731,Z3564,Z3564⟩⟩,⟨⟨Z830,Z6000,Z830,Z830⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6867 u108 108),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 Z2903 116),Z7410,(R u116 Z2903 116),(R u116 Z2903 116)⟩,Z3864⟩,⟨⟨(R u86 (R u70 Z1140 70) 86),Z6344,(R u86 (R u70 Z1140 70) 86),(R u86 (R u70 Z1140 70) 86)⟩,⟨Z2242,(R Z7102 u71 71),Z2242,Z2242⟩,⟨Z3155,Z7521,Z3155,Z3155⟩,Z5014⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R Z5061 u78 78),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R Z1198 u71 71),Z6440,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z2361,(R Z7127 u71 71),Z2361,Z2361⟩,⟨Z3206,Z7555,Z3206,Z3206⟩⟩,⟨⟨Z501,Z5341,Z501,Z501⟩,⟨(R u27 Z1399 27),Z6678,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2532 121),Z7232,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3357,Z7662,Z3357,Z3357⟩⟩,⟨⟨(R Z695 u6 6),Z5750,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1606,Z6800,Z1606,Z1606⟩,⟨Z2813,(R Z7336 u108 108),Z2813,Z2813⟩,⟨Z3651,(R Z7800 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u86 Z927 86),(R Z6138 u71 71),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u72 Z2056 72),(R Z7047 u71 71),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2946,Z7453,Z2946,Z2946⟩,(R Z4915 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5103 u78 78),Z141,Z141⟩,⟨(R u72 Z1235 72),Z6486,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2416,(R (R Z7156 u71 71) u108 108),Z2416,Z2416⟩,⟨Z3259,(R Z7581 u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z558 91),Z5415,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1473,(R Z6742 u71 71),Z1473,Z1473⟩,⟨(R Z2616 u52 52),Z7263,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3445,Z7685,Z3445,Z3445⟩⟩,⟨⟨Z766,Z5832,Z766,Z766⟩,⟨(R u98 Z1752 98),Z6823,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2854,Z7367,Z2854,Z2854⟩,⟨Z3752,(R Z7824 u108 108),Z3752,Z3752⟩⟩,⟨⟨(R u116 Z1034 116),Z6186,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u98 Z2161 98),(R Z7069 u71 71),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2982 121),Z7476,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4941⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z5144 u78 78),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1318,Z6532,Z1318,Z1318⟩,⟨Z2443,Z7182,Z2443,Z2443⟩,⟨Z3279,Z7611,Z3279,Z3279⟩⟩,⟨⟨Z603,Z5591,Z603,Z603⟩,⟨Z1512,Z6762,Z1512,Z1512⟩,⟨(R u116 Z2686 116),Z7286,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3495,(R Z7713 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z802 u8 8),Z5968,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1825,Z6853,Z1825,Z1825⟩,⟨(R Z2881 u52 52),Z7389,(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3824⟩,⟨⟨(R u86 Z1126 86),Z6262,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2226,(R (R Z7088 u71 71) u108 108),Z2226,Z2226⟩,⟨(R u57 Z3106 57),Z7504,(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4983⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5228,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1380 91),Z6624,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2470,Z7210,Z2470,Z2470⟩,⟨Z3311,Z7634,Z3311,Z3311⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z5670,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u86 Z1544 86),Z6781,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u101 Z2740 101),Z7312,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3575,Z7771,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z859 65),Z6008,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6872,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨(R u57 Z2927 57),Z7417,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3875⟩,⟨⟨Z1149,Z6358,Z1149,Z1149⟩,⟨Z2247,(R Z7107 u71 71),Z2247,Z2247⟩,⟨Z3172,Z7534,Z3172,Z3172⟩,Z5022⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5069 u78 78),Z88,Z88⟩,⟨Z1208,Z6452,Z1208,Z1208⟩,⟨(R (R Z2380 u78 78) u102 102),(R Z7142 u71 71),(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨Z3210,Z7564,Z3210,Z3210⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z5356,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨(R u91 Z1422 91),Z6708,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u116 Z2568 116),Z7237,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3385,(R Z7667 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z729,Z5762,Z729,Z729⟩,⟨Z1623,Z6809,Z1623,Z1623⟩,⟨(R (R Z2829 u39 39) u53 53),Z7341,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩,⟨Z3689,Z7805,Z3689,Z3689⟩⟩,⟨⟨(R u91 Z967 91),(R Z6146 u71 71),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2093 121),(R Z7052 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2953 57),Z7459,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4921⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5111 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u86 (R u72 Z1241 72) 86),Z6501,(R u86 (R u72 Z1241 72) 86),(R u86 (R u72 Z1241 72) 86)⟩,⟨Z2430,(R Z7161 u71 71),Z2430,Z2430⟩,⟨Z3264,Z7587,Z3264,Z3264⟩⟩,⟨⟨Z570,Z5535,Z570,Z570⟩,⟨Z1493,(R Z6747 u71 71),Z1493,Z1493⟩,⟨(R u116 Z2626 116),Z7267,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3454,Z7699,Z3454,Z3454⟩⟩,⟨⟨(R Z774 u71 71),Z5850,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),Z6828,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,⟨Z2858,Z7374,Z2858,Z2858⟩,⟨Z3763,(R Z7831 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R (R Z1063 u5 5) u22 22),Z6202,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨Z2170,(R Z7074 u71 71),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7486,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4947⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(R Z5155 u78 78),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1330,Z6590,Z1330,Z1330⟩,⟨Z2447,Z7193,Z2447,Z2447⟩,⟨Z3292,(R Z7616 u108 108),Z3292,Z3292⟩⟩,⟨⟨(R Z613 u108 108),Z5601,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1521 u22 22),Z6766,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u116 Z2691 116),Z7294,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3521,Z7718,Z3521,Z3521⟩⟩,⟨⟨Z810,Z5978,Z810,Z810⟩,⟨(R (R Z1842 u34 34) u52 52),Z6857,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u116 Z2890 116),Z7397,(R u116 Z2890 116),(R u116 Z2890 116)⟩,Z3830⟩,⟨⟨(R u86 (R u70 Z1131 70) 86),Z6302,(R u86 (R u70 Z1131 70) 86),(R u86 (R u70 Z1131 70) 86)⟩,⟨Z2231,(R Z7093 u71 71),Z2231,Z2231⟩,⟨(R u121 Z3136 121),Z7509,(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4992⟩⟩,⟨⟨⟨Z462,Z5243,Z462,Z462⟩,⟨(R u91 Z1384 91),(R Z6641 u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2477,Z7215,Z2477,Z2477⟩,⟨Z3315,Z7638,Z3315,Z3315⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z5710,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u27 Z1566 27),(R Z6786 u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2748,Z7318,Z2748,Z2748⟩,⟨Z3591,(R Z7776 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z883,Z6026,Z883,Z883⟩,⟨(R u101 Z1985 101),Z6877,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2933 121),Z7425,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3882⟩,⟨⟨Z1154,(R Z6374 u108 108),Z1154,Z1154⟩,⟨(R u101 Z2310 101),(R Z7112 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3180,Z7540,Z3180,Z3180⟩,Z5036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5041,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1164,Z6398,Z1164,Z1164⟩,⟨(R u101 Z2320 101),(R Z7119 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3196,(R Z7546 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z481,Z5285,Z481,Z481⟩,⟨(R u91 Z1390 91),(R Z6648 u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2487 u108 108),Z7224,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3321,Z7654,Z3321,Z3321⟩⟩,⟨⟨Z677,Z5734,Z677,Z677⟩,⟨(R u91 Z1586 91),Z6792,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u86 Z2786 86),Z7326,(R u86 Z2786 86),(R u86 Z2786 86)⟩,⟨Z3604,Z7785,Z3604,Z3604⟩⟩,⟨⟨(R Z905 u22 22),(R Z6116 u71 71),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 Z1998 101),(R Z7038 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2938 121),Z7431,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4908 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5077 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z6468 u108 108),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z7147 u71 71),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3240,Z7570,Z3240,Z3240⟩⟩,⟨⟨(R u91 Z544 91),Z5372,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),(R Z6734 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u116 Z2578 116),Z7245,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3412,Z7673,Z3412,Z3412⟩⟩,⟨⟨Z739,Z5771,Z739,Z739⟩,⟨Z1651,Z6815,Z1651,Z1651⟩,⟨Z2839,Z7348,Z2839,Z2839⟩,⟨Z3719,Z7811,Z3719,Z3719⟩⟩,⟨⟨Z995,(R Z6160 u71 71),Z995,Z995⟩,⟨(R Z2112 u97 97),(R Z7057 u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2975 121),Z7466,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4928⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5120 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6512,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2435,(R Z7170 u71 71),Z2435,Z2435⟩,⟨Z3270,Z7602,Z3270,Z3270⟩⟩,⟨⟨Z582,Z5550,Z582,Z582⟩,⟨Z1500,Z6753,Z1500,Z1500⟩,⟨(R u116 Z2674 116),(R Z7275 u108 108),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3472,(R Z7705 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z780,Z5871,Z780,Z780⟩,⟨(R Z1812 u97 97),Z6834,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2867,(R Z7380 u108 108),Z2867,Z2867⟩,⟨Z3792,Z7840,Z3792,Z3792⟩⟩,⟨⟨(R u86 Z1070 86),Z6234,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z2214,(R Z7080 u71 71),Z2214,Z2214⟩,⟨Z3052,(R Z7494 u108 108),Z3052,Z3052⟩,Z4968⟩⟩,⟨⟨⟨Z406,Z5194,Z406,Z406⟩,⟨Z1355,Z6606,Z1355,Z1355⟩,⟨Z2453,Z7202,Z2453,Z2453⟩,⟨Z3301,Z7622,Z3301,Z3301⟩⟩,⟨⟨Z618,Z5625,Z618,Z618⟩,⟨Z1530,(R Z6772 u108 108),Z1530,Z1530⟩,⟨(R u116 Z2698 116),Z7301,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3547,Z7725,Z3547,Z3547⟩⟩,⟨⟨(R u72 Z821 72),Z5988,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u116 Z1854 116),(R Z6863 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2896 116),Z7406,(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3861⟩,⟨⟨(R u86 (R u70 Z1137 70) 86),Z6338,(R u86 (R u70 Z1137 70) 86),(R u86 (R u70 Z1137 70) 86)⟩,⟨Z2239,(R Z7099 u71 71),Z2239,Z2239⟩,⟨(R u121 Z3144 121),Z7516,(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5057 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1195 u71 71),Z6420,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z2345,(R Z7123 u71 71),Z2345,Z2345⟩,⟨Z3203,(R Z7551 u108 108),Z3203,Z3203⟩⟩,⟨⟨Z485,Z5338,Z485,Z485⟩,⟨Z1394,Z6668,Z1394,Z1394⟩,⟨(R u121 Z2523 121),Z7229,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3352,Z7659,Z3352,Z3352⟩⟩,⟨⟨Z684,Z5747,Z684,Z684⟩,⟨(R u91 Z1596 91),Z6797,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u86 Z2797 86),Z7332,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3644,Z7795,Z3644,Z3644⟩⟩,⟨⟨(R u86 Z914 86),(R Z6126 u71 71),(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R u72 Z2046 72),(R Z7044 u71 71),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u121 Z2942 121),Z7439,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5086 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 (R u72 Z1230 72) 86),Z6476,(R u86 (R u72 Z1230 72) 86),(R u86 (R u72 Z1230 72) 86)⟩,⟨Z2411,(R (R Z7152 u71 71) u108 108),Z2411,Z2411⟩,⟨Z3251,Z7575,Z3251,Z3251⟩⟩,⟨⟨(R u91 Z554 91),Z5400,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1449,(R Z6739 u71 71),Z1449,Z1449⟩,⟨(R u98 Z2584 98),Z7259,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3418,Z7679,Z3418,Z3418⟩⟩,⟨⟨Z754,Z5819,Z754,Z754⟩,⟨Z1656,Z6820,Z1656,Z1656⟩,⟨Z2843,Z7362,Z2843,Z2843⟩,⟨Z3729,(R Z7818 u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u116 Z1025 116),Z6174,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2150,(R Z7065 u71 71),Z2150,Z2150⟩,⟨(R u121 Z2979 121),(R Z7471 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4934⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z5131 u78 78),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6524,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2440,Z7175,Z2440,Z2440⟩,⟨Z3275,Z7607,Z3275,Z3275⟩⟩,⟨⟨Z593,Z5582,Z593,Z593⟩,⟨Z1506,Z6758,Z1506,Z1506⟩,⟨(R u116 Z2681 116),Z7281,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3489,Z7710,Z3489,Z3489⟩⟩,⟨⟨(R Z798 u8 8),Z5962,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1817 u97 97),Z6848,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2874,Z7385,Z2874,Z2874⟩,⟨Z3818,Z7852,Z3818,Z3818⟩⟩,⟨⟨(R Z1094 u69 69),Z6246,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R Z2221 u108 108),(R Z7084 u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u116 Z3096 116),Z7499,(R u116 Z3096 116),(R u116 Z3096 116)⟩,Z4978⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5204,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1377 27),Z6618,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2464,Z7207,Z2464,Z2464⟩,⟨Z3308,Z7630,Z3308,Z3308⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z5647,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u86 Z1537 86),Z6777,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u101 Z2734 101),Z7308,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3568,Z7732,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z833 1),(R Z6002 u108 108),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 Z1895 101),(R Z6868 u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2904 116),Z7411,(R u116 Z2904 116),(R u116 Z2904 116)⟩,Z3866⟩,⟨⟨(R u86 (R u70 Z1141 70) 86),Z6350,(R u86 (R u70 Z1141 70) 86),(R u86 (R u70 Z1141 70) 86)⟩,⟨Z2243,(R Z7104 u71 71),Z2243,Z2243⟩,⟨Z3158,Z7531,Z3158,Z3158⟩,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5062 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1199 u71 71),Z6442,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2367,(R Z7137 u71 71),Z2367,Z2367⟩,⟨Z3207,Z7556,Z3207,Z3207⟩⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z5345,(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,⟨(R u27 Z1401 27),Z6680,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2537 u97 97),Z7233,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3359,Z7664,Z3359,Z3359⟩⟩,⟨⟨Z724,Z5751,Z724,Z724⟩,⟨Z1620,Z6803,Z1620,Z1620⟩,⟨Z2815,Z7337,Z2815,Z2815⟩,⟨Z3654,(R Z7801 u108 108),Z3654,Z3654⟩⟩,⟨⟨(R Z933 u66 66),(R Z6140 u71 71),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u72 Z2057 72),(R Z7048 u71 71),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u57 Z2947 57),(R Z7454 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4917 u78 78)⟩⟩,⟨⟨⟨Z161,(R Z5104 u78 78),Z161,Z161⟩,⟨(R u72 Z1237 72),Z6488,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2417,(R (R Z7157 u71 71) u108 108),Z2417,Z2417⟩,⟨Z3260,Z7582,Z3260,Z3260⟩⟩,⟨⟨Z560,Z5417,Z560,Z560⟩,⟨Z1481,(R Z6743 u71 71),Z1481,Z1481⟩,⟨(R Z2618 u52 52),Z7264,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3446,Z7686,Z3446,Z3446⟩⟩,⟨⟨(R Z771 u71 71),Z5847,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6824,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2855,(R Z7370 u108 108),Z2855,Z2855⟩,⟨Z3754,(R Z7825 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u116 Z1035 116),Z6188,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2162,(R Z7070 u71 71),Z2162,Z2162⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7477,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4942⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R Z5146 u78 78),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1321,Z6570,Z1321,Z1321⟩,⟨Z2444,Z7185,Z2444,Z2444⟩,⟨Z3282,(R Z7612 u108 108),Z3282,Z3282⟩⟩,⟨⟨Z605,Z5594,Z605,Z605⟩,⟨Z1513,Z6763,Z1513,Z1513⟩,⟨(R u116 Z2687 116),Z7290,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3512,(R Z7715 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R Z803 u8 8),Z5970,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1827,Z6854,Z1827,Z1827⟩,⟨(R Z2884 u52 52),Z7390,(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3825⟩,⟨⟨(R u86 (R u70 Z1127 70) 86),Z6282,(R u86 (R u70 Z1127 70) 86),(R u86 (R u70 Z1127 70) 86)⟩,⟨Z2228,(R Z7089 u71 71),Z2228,Z2228⟩,⟨(R u57 Z3112 57),(R Z7505 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4984⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5231,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1381 91),Z6626,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2471,Z7212,Z2471,Z2471⟩,⟨Z3312,Z7635,Z3312,Z3312⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z5689,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R Z1549 u78 78),Z6782,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u101 Z2742 101),(R Z7313 u108 108),(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3577,Z7773,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z866 65),Z6018,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6873,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u121 Z2930 121),Z7420,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3879⟩,⟨⟨Z1150,Z6360,Z1150,Z1150⟩,⟨Z2249,(R Z7109 u71 71),Z2249,Z2249⟩,⟨Z3173,Z7536,Z3173,Z3173⟩,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z5070 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1210,Z6458,Z1210,Z1210⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z7143 u71 71),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3211,Z7565,Z3211,Z3211⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z5361,(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨(R u91 Z1423 91),Z6710,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7240,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,⟨Z3386,(R Z7668 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z732,Z5764,Z732,Z732⟩,⟨Z1626,Z6810,Z1626,Z1626⟩,⟨(R (R Z2830 u39 39) u53 53),Z7342,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩,⟨Z3690,Z7806,Z3690,Z3690⟩⟩,⟨⟨(R u91 Z970 91),(R Z6148 u71 71),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u121 Z2096 121),(R Z7053 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2954 57),(R Z7461 u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4923⟩⟩,⟨⟨⟨Z165,(R Z5112 u78 78),Z165,Z165⟩,⟨(R u86 Z1242 86),Z6502,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2431,(R Z7162 u71 71),Z2431,Z2431⟩,⟨Z3265,Z7597,Z3265,Z3265⟩⟩,⟨⟨Z576,Z5538,Z576,Z576⟩,⟨Z1494,Z6748,Z1494,Z1494⟩,⟨(R u116 Z2630 116),Z7269,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3456,Z7700,Z3456,Z3456⟩⟩,⟨⟨(R Z775 u71 71),Z5851,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1765,Z6830,Z1765,Z1765⟩,⟨Z2859,Z7375,Z2859,Z2859⟩,⟨Z3776,(R Z7832 u108 108),Z3776,Z3776⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u22 22) u53 53),Z6204,(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨Z2175,(R (R Z7075 u71 71) u108 108),Z2175,Z2175⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7487,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4948⟩⟩,⟨⟨⟨(R u72 (R u70 Z393 70) 72),(R Z5165 u78 78),(R u72 (R u70 Z393 70) 72),(R u72 (R u70 Z393 70) 72)⟩,⟨Z1331,Z6592,Z1331,Z1331⟩,⟨Z2448,Z7194,Z2448,Z2448⟩,⟨Z3293,(R Z7617 u108 108),Z3293,Z3293⟩⟩,⟨⟨(R Z614 u108 108),Z5609,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1522 u22 22),Z6767,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u116 Z2692 116),Z7295,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3524,Z7720,Z3524,Z3524⟩⟩,⟨⟨(R u72 Z811 72),Z5980,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u98 Z1845 98),Z6858,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 Z2891 116),Z7402,(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3854⟩,⟨⟨(R u86 (R u70 Z1133 70) 86),Z6306,(R u86 (R u70 Z1133 70) 86),(R u86 (R u70 Z1133 70) 86)⟩,⟨Z2232,(R Z7094 u71 71),Z2232,Z2232⟩,⟨(R u121 Z3137 121),Z7510,(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4995⟩⟩,⟨⟨⟨Z465,Z5261,Z465,Z465⟩,⟨(R u91 Z1385 91),(R Z6642 u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2482 u108 108),Z7219,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3316,Z7640,Z3316,Z3316⟩⟩,⟨⟨(R Z670 u69 69),Z5713,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1570 27),Z6787,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2753,Z7320,Z2753,Z2753⟩,⟨Z3595,(R Z7779 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z885,(R Z6102 u71 71),Z885,Z885⟩,⟨(R u101 Z1986 101),Z6881,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2934 121),Z7426,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3883⟩,⟨⟨Z1155,(R Z6376 u108 108),Z1155,Z1155⟩,⟨(R u101 Z2311 101),(R Z7113 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3181,Z7541,Z3181,Z3181⟩,Z5037⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30710 ok30710)
