import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s44483 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114833147) (lf 720657309608706068) (lf 155653)) (node (lf 123708011454621) (lf 3342703) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570810925) (lf 9150359765465805717532) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701903) (lf 135799618797588) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 5301854223) (lf 70927023611969) (lf 8707601881097975398432) (lf 5301854223)) (node (lf 97318121824421) (lf 1035935127148740636) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 9297942726354516951070) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1062957276212330564) (lf 15906676933) (lf 15906676933))) (node (node (lf 10330428900450345598996) (lf 3424537) (lf 1071946878650286116) (lf 10330428900450345598996)) (node (lf 1071961176731410598) (lf 1080971124630487086) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1062970472097415308) (lf 1144009971320029230) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110016824881924623630434348) (lf 7231862344203410636812) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 121506572230805) (lf 3342661) (lf 1153030364848586822) (lf 121506572230805)) (node (lf 319511) (lf 1035951072684589152) (lf 319511) (lf 319511)) (node (lf 9076798001593970114710) (lf 1144052852273938504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811091) (lf 882795691481792526) (lf 811091) (lf 811091)))) (node (node (node (lf 1335443) (lf 68727329366077) (lf 891794094777925652) (lf 1335443)) (node (lf 1351717) (lf 3539321) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 8412526031313100505116) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918371161129118) (lf 891811143248035872) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 10134659219) (lf 141304359002305) (lf 1062937480237908000) (lf 10134659219)) (node (lf 12550774947) (lf 1035935127282958366) (lf 12550774947) (lf 12550774947)) (node (lf 127008023109831) (lf 9298113863140357341214) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007335) (lf 140749501890640) (lf 15504007335) (lf 15504007335))) (node (node (lf 12416458905) (lf 3195173) (lf 9445615768031868780592) (lf 12416458905)) (node (lf 7583834161) (lf 1144021519816441908) (lf 7583834161) (lf 7583834161)) (node (lf 6510223439) (lf 1116991671688036404) (lf 6510223439) (lf 6510223439)) (node (lf 69826572574823) (lf 882782498147827724) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 52229017165847) (lf 3162451) (lf 52229017165847) (lf 52229017165847)) (node (lf 1515577) (lf 1144040762276560998) (lf 1515577) (lf 1515577)) (node (lf 136354475966616) (lf 720652914179440652) (lf 136354475966616) (lf 136354475966616)) (node (lf 9224480056518695862450) (lf 1153018270220419086) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 11074117765) (lf 1153060609204256988) (lf 720660606801412122) (lf 11074117765)) (node (lf 95119098552453) (lf 3309953) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738221944865) (lf 1144000075715379228) (lf 35738221944865) (lf 35738221944865)) (node (lf 12987084341976450596896) (lf 882803945067020336) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 83418980840616371656237060) (lf 9482770506747171569856) (lf 1062937480238071840) (lf 83418980840616371656237060)) (node (lf 33538124849165) (lf 1035935127954047016) (lf 33538124849165) (lf 33538124849165)) (node (lf 647179) (lf 9150395803058917769260) (lf 647179) (lf 647179)) (node (lf 1117024664420122792) (lf 999876089398542348) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 981871590655615122) (lf 3375413) (lf 9445804919216218685488) (lf 981871590655615122)) (node (lf 1080969475564880040) (lf 1026927930309902400) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 51132995510293) (lf 9372062981116543303732) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372026984762097385646) (lf 81367887151118) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 855771900802187414) (lf 3162463) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12953526425) (lf 9372026936926361485336) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 98416222961678) (lf 1810525) (lf 1810525)) (node (lf 16712114357) (lf 108857020432398) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 92369178378372) (lf 140203773386943) (lf 990876586591354906) (lf 92369178378372)) (node (lf 11745435815) (lf 1116999920173121560) (lf 11745435815) (lf 11745435815)) (node (lf 141300197630113) (lf 8855464061865049227292) (lf 141300197630113) (lf 141300197630113)) (node (lf 8634112179769926238370) (lf 1153018270221000752) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 2080579607) (lf 3293453) (lf 8191147092427720228900) (lf 2080579607)) (node (lf 26941189316623) (lf 1080971124496269356) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448837) (lf 9371954890327439704108) (lf 5436448837) (lf 5436448837)) (node (lf 16846282987) (lf 693631313797922828) (lf 16846282987) (lf 16846282987))) (node (node (lf 33537319477269) (lf 3522875) (lf 1071978764487606332) (lf 33537319477269)) (node (lf 64324987297813) (lf 963886881576763476) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295802005) (lf 9298239982621621616704) (lf 14295802005) (lf 14295802005)) (node (lf 13577380161132188794928) (lf 1062934181702746126) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 35736342732825) (lf 3359079) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026797) (lf 6420223628153316507676) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218701) (lf 135802974158862) (lf 139103322218701) (lf 139103322218701)) (node (lf 2039929) (lf 1071978764487606286) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548871) (lf 17114816747) (lf 6493992585651732906004) (lf 548871)) (node (lf 8265006124671624773784) (lf 3359091) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 95509714830349899919687724) (lf 783712101901647900) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 105785658228184424664186958) (lf 1071938082557026324) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 3288457229) (lf 70926889525345) (lf 7305703374689027883040) (lf 3288457229)) (node (lf 1384615) (lf 1144021518205829148) (lf 1384615) (lf 1384615)) (node (lf 97926681115943859833552900) (lf 8264952079822667284510) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1112511167039520838) (lf 15369543845) (lf 15369543845))) (node (node (lf 1261038684137005078) (lf 3162395) (lf 96762392444976) (lf 1261038684137005078)) (node (lf 3288719401) (lf 878304193998700596) (lf 3288719401) (lf 3288719401)) (node (lf 7449747535) (lf 7084387492795500675124) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091621) (lf 7231916387398939181068) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 121506840682637) (lf 3375433) (lf 1071977664975962192) (lf 121506840682637)) (node (lf 1515687) (lf 1135030264486920288) (lf 1515687) (lf 1515687)) (node (lf 16711950551) (lf 9372026976508780085344) (lf 16711950551) (lf 16711950551)) (node (lf 2007267) (lf 999889283538255886) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1089541) (lf 141304224768237) (lf 7305793440084505690132) (lf 1089541)) (node (lf 55528357437477) (lf 3391869) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 7084387479601361141788) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051153) (lf 1112511164489383968) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 14161207443) (lf 141304358772929) (lf 882793493264105504) (lf 14161207443)) (node (lf 102266259734690) (lf 1144021518340046878) (lf 102266259734690) (lf 102266259734690)) (node (lf 1035945575395639430) (lf 9371954882630858309662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870067985174806694) (lf 1071986461069115443) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269787) (lf 3326245) (lf 990888681219424304) (lf 1269787)) (node (lf 132503030849709) (lf 963877535123947578) (lf 132503030849709) (lf 132503030849709)) (node (lf 7583965257) (lf 9298113875234985246772) (lf 7583965257) (lf 7583965257)) (node (lf 110621361578709332567834702) (lf 891789697402585100) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 34636696870927) (lf 3490133) (lf 34636696870927) (lf 34636696870927)) (node (lf 8120639541) (lf 1135043458626453624) (lf 8120639541) (lf 8120639541)) (node (lf 6376087635) (lf 1112485874379390988) (lf 6376087635) (lf 6376087635)) (node (lf 8121131093) (lf 120952453562382) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 13221798021) (lf 69826438225983) (lf 8117288053041151606810) (lf 13221798021)) (node (lf 125906229502117) (lf 878294296514854936) (lf 125906229502117) (lf 125906229502117)) (node (lf 96716463925156082222497824) (lf 9150539909450900865052) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 123710025212065) (lf 96765009854512) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 99516339658901) (lf 3162371) (lf 8707854082677108604960) (lf 99516339658901)) (node (lf 11879686309) (lf 1144021519011135528) (lf 11879686309) (lf 11879686309)) (node (lf 1695949) (lf 9297996777246626889772) (lf 1695949) (lf 1695949)) (node (lf 136355549839528) (lf 5682263784414951669772) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 1286173) (lf 3506485) (lf 999906875724562492) (lf 1286173)) (node (lf 483379) (lf 1135014321366990912) (lf 483379) (lf 483379)) (node (lf 12544308438262509879316) (lf 1144016568389795898) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856946257) (lf 990873288056143886) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 999903581619609750) (lf 3318163) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1531963) (lf 6641539521041959993372) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 135800423710734) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547861) (lf 1071965570347876366) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 122891) (lf 9445881518900173848766) (lf 891797393983979546) (lf 122891)) (node (lf 15503581351) (lf 878288799225069596) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231053472) (lf 9150666010240467468316) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 59930162274341) (lf 107760126033980) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10671562903) (lf 3244303) (lf 882795691481989156) (lf 10671562903)) (node (lf 61026184060943) (lf 1144008871808360492) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241755205) (lf 9372026947921477763116) (lf 6241755205) (lf 6241755205)) (node (lf 1941613) (lf 6493974566855176880140) (lf 1941613) (lf 1941613))) (node (node (lf 51131384602653) (lf 3326269) (lf 8781541999571487998020) (lf 51131384602653)) (node (lf 101716973625493) (lf 1080980471888609364) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 9372081002112122585152) (lf 1761367) (lf 1761367)) (node (lf 17248952559) (lf 792721498568917006) (lf 17248952559) (lf 17248952559))) (node (node (lf 4362346521) (lf 3539303) (lf 4362346521) (lf 4362346521)) (node (lf 33539064504349) (lf 8855193845887406506012) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053652125) (lf 16576544782) (lf 139103053652125) (lf 139103053652125)) (node (lf 1693423836756623416) (lf 5903651739295679725588) (lf 1693423836756623416) (lf 1693423836756623416))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9372081034554964132026) (lf 7231916391796985692180) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 3228021) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 8412499009715336232988) (lf 1564735) (lf 1564735)) (node (lf 140202833862871) (lf 1112519960179884058) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 5436219407) (lf 70926621089857) (lf 8707655924293503942688) (lf 5436219407)) (node (lf 12416524453) (lf 878300893987373086) (lf 12416524453) (lf 12416524453)) (node (lf 1026932878448541828) (lf 9297969747952281223198) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 135804450734160) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10268893333) (lf 3293467) (lf 1071953475719888944) (lf 10268893333)) (node (lf 35737416605737) (lf 963877534721294388) (lf 35737416605737) (lf 35737416605737)) (node (lf 5302181903) (lf 9297996781644673400884) (lf 5302181903) (lf 5302181903)) (node (lf 139104127590573) (lf 8191147079233580695564) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 990879889489084564) (lf 3244363) (lf 1153043558988234832) (lf 990879889489084564)) (node (lf 1466535) (lf 1035953271707844708) (lf 1466535) (lf 1466535)) (node (lf 15101239449) (lf 9372063014101892137072) (lf 15101239449) (lf 15101239449)) (node (lf 2023651) (lf 96761050169358) (lf 2023651) (lf 2023651)))) (node (node (node (lf 2483200005) (lf 141304224719069) (lf 891794095449096212) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 3383707) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 8855274910680699322396) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 1071955128343183392) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 29139004497941) (lf 141304224686305) (lf 891800692518862880) (lf 29139004497941)) (node (lf 128655344124066) (lf 878304193193394216) (lf 128655344124066) (lf 128655344124066)) (node (lf 180325276262470) (lf 8264916056523206393896) (lf 180325276262470) (lf 180325276262470)) (node (lf 16712081639) (lf 720652908340822028) (lf 16712081639) (lf 16712081639))) (node (node (lf 85232590831888008332066826) (lf 3457321) (lf 1153018270220681264) (lf 85232590831888008332066826)) (node (lf 106114751766697) (lf 1080971125435793466) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107603027) (lf 9150593965840568942644) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058031) (lf 1071933684510752780) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86441664369572614550765582) (lf 3473751) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 3825541145) (lf 8855139800492854706200) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 76971183071244) (lf 14832853203) (lf 14832853203)) (node (lf 8389566517) (lf 140746078781454) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1368199) (lf 141304358985967) (lf 792718200839471130) (lf 1368199)) (node (lf 8412526037914533249156) (lf 878304192119652376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268019740704) (lf 8855401011470265925660) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 17248821469) (lf 1112511165563125808) (lf 17248821469) (lf 17248821469))) (node (node (lf 117110136348821) (lf 3326211) (lf 9445732852826087604256) (lf 117110136348821)) (node (lf 15906218149) (lf 878304193461829676) (lf 15906218149) (lf 15906218149)) (node (lf 1695939) (lf 1008900880974020652) (lf 1695939) (lf 1695939)) (node (lf 8255283307) (lf 7231790286609372577804) (lf 8255283307) (lf 8255283307))) (node (node (lf 51129505521691) (lf 3424567) (lf 108857020432444) (lf 51129505521691)) (node (lf 1532083) (lf 123151745351747) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 9298239979323086733370) (lf 14295916741) (lf 14295916741)) (node (lf 62129856716849) (lf 720660604922314766) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214846493) (lf 3490145) (lf 2214846493) (lf 2214846493)) (node (lf 94905178124558541550665754) (lf 7895918118056491204636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105180088500219139439820828) (lf 98418102239246) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 991351) (lf 129749620490254) (lf 991351) (lf 991351)))) (node (node (node (lf 81000834017453136196747268) (lf 70927023841393) (lf 1153006175592775706) (lf 81000834017453136196747268)) (node (lf 26940786663461) (lf 878300893853155356) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 9372062967922403770396) (lf 565315) (lf 565315)) (node (lf 13134604257418382180388) (lf 16576544828) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 14429642899) (lf 3178773) (lf 882795692287361060) (lf 14429642899)) (node (lf 91277957943850287122137102) (lf 878307492130979886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241755149) (lf 7822230230848925761582) (lf 6241755149) (lf 6241755149)) (node (lf 68726792478765) (lf 720652911562194956) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 51131384569869) (lf 3440961) (lf 1071964470836330564) (lf 51131384569869)) (node (lf 1098979476296319124) (lf 1008923977362178134) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12618104422856248573974) (lf 1135030259721961544) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16175177905) (lf 87966299193358) (lf 16175177905) (lf 16175177905))) (node (node (lf 88521357631641) (lf 3260781) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570860061) (lf 6420241642551826022428) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811278492) (lf 129754385448974) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17249018041) (lf 7305604288900155785236) (lf 17249018041) (lf 17249018041))))) (node (node (node (node (lf 1597573) (lf 70926889492573) (lf 8191147083631627206676) (lf 1597573)) (node (lf 1351843) (lf 3424633) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 6862999529118679597084) (lf 8523358271) (lf 8523358271)) (node (lf 140202699514015) (lf 98417028595744) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 5436219425) (lf 116061638510497148122693696) (lf 891800691847692320) (lf 5436219425)) (node (lf 1450153) (lf 954870333990141982) (lf 1450153) (lf 1450153)) (node (lf 56630687899719) (lf 9298023791147809767454) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238163494748198) (lf 135805524607056) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10805780629) (lf 3359007) (lf 8117450194722365145136) (lf 10805780629)) (node (lf 7583703085) (lf 1080971125033140276) (lf 7583703085) (lf 7583703085)) (node (lf 14966972615) (lf 9298023803242437673012) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007368015970476) (lf 882782497342455820) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1302559) (lf 3178833) (lf 9445732885811436437596) (lf 1302559)) (node (lf 2023615) (lf 1144039662764933220) (lf 2023615) (lf 2023615)) (node (lf 123159665344664) (lf 98415686041612) (lf 123159665344664) (lf 123159665344664)) (node (lf 2056371) (lf 990888681219162126) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1220741) (lf 1153060609606975724) (lf 1071938082557263892) (lf 1220741)) (node (lf 95119098552483) (lf 3506559) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325151) (lf 8855301932278463594524) (lf 17114325151) (lf 17114325151)) (node (lf 70925010313249) (lf 1062947929356861476) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 83417800140907063963435012) (lf 141303956119745) (lf 8781541979780278698016) (lf 83417800140907063963435012)) (node (lf 59926672416805) (lf 963877533915988008) (lf 59926672416805) (lf 59926672416805)) (node (lf 876621) (lf 6862999537914772619308) (lf 876621) (lf 876621)) (node (lf 16175112361) (lf 882782497342078988) (lf 16175112361) (lf 16175112361))) (node (node (lf 102815008792731) (lf 3457327) (lf 8781650074967428808752) (lf 102815008792731)) (node (lf 864788446912544936) (lf 107215269199936) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1744981) (lf 9371972909123995729972) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 693635708220506126) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 122606352326807) (lf 3244381) (lf 122606352326807) (lf 122606352326807)) (node (lf 12416622761) (lf 9150395792063801491480) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 1112511163147206668) (lf 16846151899) (lf 16846151899)) (node (lf 112434676557187076642734132) (lf 999906875724562446) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 11342651525) (lf 141304358887615) (lf 8707655920994969059354) (lf 11342651525)) (node (lf 3154452519) (lf 1008913529116033048) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744801) (lf 8855446047466539712540) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564941984) (lf 1071955129416925232) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7822230218758660702340) (lf 3178765) (lf 7231916400593078714404) (lf 7822230218758660702340)) (node (lf 130304007577741) (lf 963877534184423468) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925315) (lf 9298113870836938735660) (lf 1925315) (lf 1925315)) (node (lf 15906726115) (lf 5903651734897633214476) (lf 15906726115) (lf 15906726115))) (node (node (lf 33537051025421) (lf 3359035) (lf 130849266335804) (lf 33537051025421)) (node (lf 33538930286629) (lf 131954482479176) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832804037) (lf 9150593972437638709312) (lf 14832804037) (lf 14832804037)) (node (lf 70926083956785) (lf 891797393312530446) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 4362346527) (lf 3391845) (lf 4362346527) (lf 4362346527)) (node (lf 138001528610971) (lf 9150296715071022415900) (lf 138001528610971) (lf 138001528610971)) (node (lf 105181121531399715324264476) (lf 12012978190) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2040055) (lf 1062970465587003406) (lf 2040055) (lf 2040055)))) (node (node (node (lf 112161729912964) (lf 70927023808609) (lf 7305649331493499338784) (lf 112161729912964)) (node (lf 1333091880732508196) (lf 954870333855924252) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1614019) (lf 8264916051025648255006) (lf 1614019) (lf 1614019)) (node (lf 130307497681093) (lf 1112497972765573188) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 7895918115861830975622) (lf 3293461) (lf 891802891542118436) (lf 7895918115861830975622)) (node (lf 131403519221927) (lf 1008913530592428078) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758931085) (lf 8855274920576303972398) (lf 13758931085) (lf 13758931085)) (node (lf 68726792429613) (lf 8781370831999322030092) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 88521223397525) (lf 3195205) (lf 990900775847329862) (lf 88521223397525)) (node (lf 466983) (lf 1135024766928781398) (lf 466983) (lf 466983)) (node (lf 14967038151) (lf 1144040757645852744) (lf 14967038151) (lf 14967038151)) (node (lf 1007733) (lf 1071944679626637326) (lf 1007733) (lf 1007733))) (node (node (lf 123705863954585) (lf 3211631) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221912093) (lf 7822194192156302082076) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690034775) (lf 140749501890574) (lf 53332690034775) (lf 53332690034775)) (node (lf 8389615675) (lf 6493974571253223391252) (lf 8389615675) (lf 8389615675)))))) (node (node (node (node (node (lf 286725) (lf 16980599019) (lf 8117288049742616723476) (lf 286725)) (node (lf 123708011454617) (lf 3441009) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570810909) (lf 9297933718055750565916) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701855) (lf 1112511163684077588) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 5301985295) (lf 70926889590897) (lf 9445471644047699640352) (lf 5301985295)) (node (lf 11342766245) (lf 1080971123422527516) (lf 11342766245) (lf 11342766245)) (node (lf 55531042054213) (lf 7084360459103108497438) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676901) (lf 1071964470836232243) (lf 15906676901) (lf 15906676901))) (node (node (lf 1261025489527685140) (lf 3473689) (lf 1153011673150914596) (lf 1261025489527685140)) (node (lf 1450033) (lf 1116999921649516590) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 9298167915131978907694) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 738667310071709708) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 121506572230797) (lf 3162439) (lf 8781650087062056714310) (lf 121506572230797)) (node (lf 93696104730989123072213014) (lf 1080987063388209163) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255893) (lf 9150621006130030886998) (lf 15101255893) (lf 15101255893)) (node (lf 111830139851395718072385586) (lf 891802890870751246) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597587) (lf 68726792364093) (lf 81369229656084) (lf 1597587)) (node (lf 29139809902627) (lf 3187075) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523341871) (lf 8855247889082935050268) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918370892693662) (lf 87966299349024) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 10403094675) (lf 141304358969537) (lf 1071944679626866720) (lf 10403094675)) (node (lf 15772000419) (lf 1080971123556745246) (lf 15772000419) (lf 15772000419)) (node (lf 127008023044231) (lf 8486511167091189219358) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 140754065293392) (lf 16040911047) (lf 16040911047))) (node (node (lf 1319065) (lf 3227941) (lf 891809488611885104) (lf 1319065)) (node (lf 91882494649641645491191848) (lf 878307492936286266) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7583965263) (lf 1135006070465953844) (lf 7583965263) (lf 7583965263)) (node (lf 62129856897071) (lf 8117450174931155845132) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 52229017165839) (lf 3375445) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543157) (lf 1117024662070427760) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 1112477078286237708) (lf 1794139) (lf 1794139)) (node (lf 2007157) (lf 107756703416334) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221601413) (lf 2089087) (lf 7231844337501482516506) (lf 13221601413)) (node (lf 125905692598437) (lf 107214463729675) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862567473) (lf 8265096193911231774748) (lf 70922862567473) (lf 70922862567473)) (node (lf 12987084341976316379168) (lf 891811144321777712) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 86321931657363) (lf 9482770506746634698944) (lf 1071944679627030560) (lf 86321931657363)) (node (lf 59927477723173) (lf 1080971124227833896) (lf 59927477723173) (lf 59927477723173)) (node (lf 876611) (lf 9297969755648862617644) (lf 876611) (lf 876611)) (node (lf 131956832239784) (lf 1062926485121253388) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 981886983952629915) (lf 3391797) (lf 891820483057057852) (lf 981886983952629915)) (node (lf 1080969475564863656) (lf 1035935129564659776) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 64327135043605) (lf 8265006138411358617658) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372022478413690945710) (lf 882786895388639246) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 999887088878043286) (lf 3211615) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 16711688377) (lf 6198817663272125448220) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057755) (lf 98416625664014) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549861) (lf 990900775847247886) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11275534470) (lf 9445881521099734106334) (lf 999883785980313626) (lf 11275534470)) (node (lf 11342766215) (lf 1135014318682636312) (lf 11342766215) (lf 11342766215)) (node (lf 869299194036617376) (lf 9150611967044938924060) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876069) (lf 1153057306105086000) (lf 1876069) (lf 1876069))) (node (node (lf 5838675991) (lf 3326221) (lf 8707655926492527198244) (lf 5838675991)) (node (lf 61026184060967) (lf 1116999921515298860) (lf 61026184060967) (lf 61026184060967)) (node (lf 6241787981) (lf 8855464070661142249516) (lf 6241787981) (lf 6241787981)) (node (lf 1958123) (lf 8117261023746805940236) (lf 1958123) (lf 1958123))) (node (node (lf 51129505521685) (lf 3195197) (lf 891820483728162884) (lf 51129505521685)) (node (lf 93091568025198314593337380) (lf 1008922877850550356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416725) (lf 9372026958916594040896) (lf 16443416725) (lf 16443416725)) (node (lf 16175194349) (lf 1071941381091704846) (lf 16175194349) (lf 16175194349))) (node (node (lf 4362346525) (lf 3408231) (lf 4362346525) (lf 4362346525)) (node (lf 35738222026781) (lf 6862945485923151052828) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 5369126926) (lf 139103322218653) (lf 139103322218653)) (node (lf 1693423836756623476) (lf 1153043558988234766) (lf 1693423836756623476) (lf 1693423836756623476))))) (node (node (node (node (lf 286731) (lf 17114816731) (lf 7231862348601457147924) (lf 286731)) (node (lf 1008911880453079196) (lf 3391859) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 95509714830349899919622172) (lf 7822203199355556839452) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105784551419033653416149022) (lf 806241100657721370) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 5435940877) (lf 70926889525313) (lf 792721500716531744) (lf 5435940877)) (node (lf 101716705222821) (lf 878294296917508126) (lf 101716705222821) (lf 101716705222821)) (node (lf 125908377247941) (lf 8412526032412612132894) (lf 125908377247941) (lf 125908377247941)) (node (lf 134706081079461) (lf 1071965570347876403) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1261038684137005076) (lf 3195163) (lf 990888681219260464) (lf 1261038684137005076)) (node (lf 4362477615) (lf 878307492533633076) (lf 4362477615) (lf 4362477615)) (node (lf 5436465167) (lf 7822257255745224917044) (lf 5436465167) (lf 5436465167)) (node (lf 132507057823917) (lf 7305703363693911605260) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 121506572181645) (lf 3457353) (lf 1153042459476590672) (lf 121506572181645)) (node (lf 1515671) (lf 1144037459110920203) (lf 1515671) (lf 1515671)) (node (lf 15101255833) (lf 9372063005305799114848) (lf 15101255833) (lf 15101255833)) (node (lf 2007251) (lf 1062939679260966926) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1409392645) (lf 141304224768221) (lf 882786896194338836) (lf 1409392645)) (node (lf 55528894308389) (lf 3416479) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 7822257242551085383708) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329693) (lf 1062947929088426016) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 14161240211) (lf 141304224751857) (lf 8117450185926272122912) (lf 14161240211)) (node (lf 128654538801314) (lf 878296496611885096) (lf 128654538801314) (lf 128654538801314)) (node (lf 44535120453701) (lf 9298239963929923944478) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175128805) (lf 1153051258992459884) (lf 16175128805) (lf 16175128805))) (node (node (lf 32437673631771) (lf 3375401) (lf 999895880608383024) (lf 32437673631771)) (node (lf 106114751783081) (lf 1008913531397734458) (lf 106114751783081) (lf 106114751783081)) (node (lf 7584096337) (lf 8412679166894570913844) (lf 7584096337) (lf 7584096337)) (node (lf 110620845065368920025317422) (lf 990868890010124300) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 52228882915343) (lf 3539285) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362543145) (lf 1144050657881211000) (lf 4362543145) (lf 4362543145)) (node (lf 8255168603) (lf 98415686418444) (lf 8255168603) (lf 8255168603)) (node (lf 8121131061) (lf 122052099407886) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1105927) (lf 115457138711704186634747966) (lf 8707583863400931000346) (lf 1105927)) (node (lf 6641602578041397330052) (lf 878296495538143256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288241712) (lf 9298113862040845713436) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 17248821471) (lf 135801497845808) (lf 17248821471) (lf 17248821471))) (node (node (lf 117108525703317) (lf 3195139) (lf 8781641058972081029152) (lf 117108525703317)) (node (lf 11879686285) (lf 878297596391964716) (lf 11879686285) (lf 11879686285)) (node (lf 1679555) (lf 8855301941074556616748) (lf 1679555) (lf 1679555)) (node (lf 1925227) (lf 5903624713299868942348) (lf 1925227) (lf 1925227))) (node (node (lf 18143888236565) (lf 3522869) (lf 1062957271447273532) (lf 18143888236565)) (node (lf 417827) (lf 1144021520621748288) (lf 417827) (lf 417827)) (node (lf 12544308434414017740820) (lf 8855446063959214129210) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129856946225) (lf 1062930883167813646) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 999903581552459926) (lf 3342687) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638710399003) (lf 7084261378811794538524) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057693) (lf 90163376324622) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547829) (lf 1153030364848504846) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 221195) (lf 9408965512754617893054) (lf 990876586591518746) (lf 221195)) (node (lf 15503515783) (lf 878294296783290396) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933327044768) (lf 9298239962830412316700) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13134604257418382426180) (lf 5369200691) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 10268893319) (lf 3260687) (lf 90165322678308) (lf 10268893319)) (node (lf 61026049777679) (lf 1144021519279570988) (lf 61026049777679) (lf 61026049777679)) (node (lf 7315497029) (lf 9372080991117006307372) (lf 7315497029) (lf 7315497029)) (node (lf 68727060930667) (lf 720652910220017676) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 33537050976269) (lf 3350935) (lf 990899676335702084) (lf 33537050976269)) (node (lf 134702322458773) (lf 1117009268907638868) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641470535) (lf 1144030862041055304) (lf 52232641470535) (lf 52232641470535)) (node (lf 16175194289) (lf 87964957016078) (lf 16175194289) (lf 16175194289))) (node (node (lf 6509830169) (lf 3178861) (lf 6509830169) (lf 6509830169)) (node (lf 68723570860085) (lf 9150341751067296202780) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811344076) (lf 120958292295694) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2040053) (lf 6493947549655459119124) (lf 2040053) (lf 2040053))))) (node (node (node (node (lf 1106053) (lf 2072701) (lf 7305703368091958116372) (lf 1106053)) (node (lf 2617548835) (lf 3252619) (lf 2617548835) (lf 2617548835)) (node (lf 4362592315) (lf 9150368772665060474908) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862815) (lf 806234503990509600) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 3288604685) (lf 70926620958785) (lf 8781442900588476366880) (lf 3288604685)) (node (lf 1384613) (lf 878304192522305566) (lf 1384613) (lf 1384613)) (node (lf 1026937276495052932) (lf 9371756724247253647390) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 122057803939920) (lf 1892455) (lf 1892455))) (node (node (lf 10805780631) (lf 3326235) (lf 1153018270220517424) (lf 10805780631)) (node (lf 3288703017) (lf 1008913530995081268) (lf 3288703017) (lf 3288703017)) (node (lf 7449862223) (lf 7822284277342989189172) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007368016167116) (lf 8707655913298387664908) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 990879889489084556) (lf 3260747) (lf 1071986461069115472) (lf 990879889489084556)) (node (lf 1466519) (lf 1080989267981631588) (lf 1466519) (lf 1466519)) (node (lf 16711852185) (lf 9372081028500401651824) (lf 16711852185) (lf 16711852185)) (node (lf 2023635) (lf 882802288551657486) (lf 2023635) (lf 2023635)))) (node (node (node (lf 4630683653) (lf 141304224653533) (lf 990873288056635412) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 3408255) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 9150422815860589019164) (lf 17114325179) (lf 17114325179)) (node (lf 70925010329633) (lf 806241101328810020) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 46731190542357) (lf 141304224686273) (lf 8117459193125526880288) (lf 46731190542357)) (node (lf 1417261) (lf 878307491728326696) (lf 1417261) (lf 1417261)) (node (lf 647245) (lf 1144006672785145896) (lf 647245) (lf 647245)) (node (lf 16175128745) (lf 738667307118739468) (lf 16175128745) (lf 16175128745))) (node (node (lf 85232590957989897477251082) (lf 3506473) (lf 8191345257408394657840) (lf 85232590957989897477251082)) (node (lf 132503030833321) (lf 1116999922454822970) (lf 132503030833321) (lf 132503030833321)) (node (lf 102157552558725185994768402) (lf 9298167918430513791028) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140203907735727) (lf 1152998479011381260) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88521357615255) (lf 3490135) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639529) (lf 9297870665461944008728) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 98415686582284) (lf 16846135515) (lf 16846135515)) (node (lf 7852564565) (lf 891820483057057806) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1630343) (lf 141304358985951) (lf 7231916395095520575514) (lf 1630343)) (node (lf 8412526040113556504708) (lf 878307490654584856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228420168508112928) (lf 9371909845535072895004) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15101304993) (lf 1062947930162167856) (lf 15101304993) (lf 15101304993))) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 8781713116566119088160) (lf 6641530511650192507012)) (node (lf 15906218125) (lf 878307491996762156) (lf 15906218125) (lf 15906218125)) (node (lf 1794255) (lf 1080958476085690412) (lf 1794255) (lf 1794255)) (node (lf 7449960547) (lf 7305577262904345001996) (lf 7449960547) (lf 7449960547))) (node (node (lf 15944730714125) (lf 3473719) (lf 120952453726268) (lf 15944730714125)) (node (lf 1466531) (lf 123158389325896) (lf 1466531) (lf 1466531)) (node (lf 14295916693) (lf 1144019866924679232) (lf 14295916693) (lf 14295916693)) (node (lf 70926084186193) (lf 792718200033984526) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 35736342749213) (lf 3514795) (lf 35736342749213) (lf 35736342749213)) (node (lf 11585104751532957909018) (lf 8264852999531353325596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105181121531399715726983196) (lf 96765009592334) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1040503) (lf 130849266335758) (lf 1040503) (lf 1040503)))) (node (node (node (lf 112711552966797) (lf 70927023841377) (lf 6493992592248802672672) (lf 112711552966797)) (node (lf 31339370061861) (lf 878304192388087836) (lf 31339370061861) (lf 31339370061861)) (node (lf 581699) (lf 9372080982320913285148) (lf 581699) (lf 581699)) (node (lf 15906676963) (lf 129754385449020) (lf 15906676963) (lf 15906676963))) (node (node (lf 10671546503) (lf 3195157) (lf 8117450188125295378468) (lf 10671546503)) (node (lf 11879702695) (lf 107214061240366) (lf 11879702695) (lf 11879702695)) (node (lf 7315496973) (lf 8412526041208705155118) (lf 7315496973) (lf 7315496973)) (node (lf 68727060930661) (lf 8117288045344570212364) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 85835946946058649289785356) (lf 3522881) (lf 1153029265336959044) (lf 85835946946058649289785356)) (node (lf 9002839869819446395028) (lf 1026938375871692886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038163) (lf 1144037459110920264) (lf 14967038163) (lf 14967038163)) (node (lf 141303419347121) (lf 990879885126008846) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 106113677910173) (lf 3309933) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221977645) (lf 6641602571436743295004) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298154428528259072156) (lf 130849266098190) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2039993) (lf 693635711844433940) (lf 2039993) (lf 2039993))))) (node (node (node (node (lf 1204359) (lf 70926889492541) (lf 8707655917696434176020) (lf 1204359)) (node (lf 15235063971) (lf 3449251) (lf 15235063971) (lf 15235063971)) (node (lf 4228341807) (lf 7084360458003596869660) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194702) (lf 135800423940128) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1204243) (lf 141304359002361) (lf 87966299422752) (lf 1204243)) (node (lf 1515689) (lf 1008893184392585246) (lf 1515689) (lf 1515689)) (node (lf 98530627489893313900199942) (lf 9371810767442782191646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012120989734) (lf 130849266335795) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 10805780629) (lf 3473695) (lf 8191237171017337569328) (lf 10805780629)) (node (lf 4362477609) (lf 1116999922052169780) (lf 4362477609) (lf 4362477609)) (node (lf 16040714439) (lf 9371810779537410097204) (lf 16040714439) (lf 16040714439)) (node (lf 9298226494919463764140) (lf 76971183144972) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 18144022454295) (lf 3211601) (lf 18144022454295) (lf 18144022454295)) (node (lf 1368215) (lf 1080990367493259366) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227672) (lf 135799081385996) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1859795) (lf 999895880608120846) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1351813) (lf 1153060609606975708) (lf 1153002877057892372) (lf 1351813)) (node (lf 99517145063587) (lf 3539327) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 9298023790048298139676) (lf 1581121) (lf 1581121)) (node (lf 70925010214945) (lf 1071946878650048548) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 83418980732527781374738436) (lf 141303419248833) (lf 9445624766435030515744) (lf 83418980732527781374738436)) (node (lf 33538393350157) (lf 1008898681950724136) (lf 33538393350157) (lf 33538393350157)) (node (lf 647235) (lf 7084360466799689891884) (lf 647235) (lf 647235)) (node (lf 16711983273) (lf 891789696731037708) (lf 16711983273) (lf 16711983273))) (node (node (lf 102814874558611) (lf 3522863) (lf 9445732861622180626480) (lf 102814874558611)) (node (lf 8855301943827497320616) (lf 954870336271843392) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 51132995624981) (lf 9150666023434607001652) (lf 51132995624981) (lf 51132995624981)) (node (lf 9372026984762366017710) (lf 720657306387382286) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 122608365609119) (lf 3277149) (lf 122608365609119) (lf 122608365609119)) (node (lf 12416622745) (lf 9298023787849274884120) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 1062947927746248716) (lf 14967070875) (lf 14967070875)) (node (lf 16980582645) (lf 1062957271447273486) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 92369178378372) (lf 141304358756543) (lf 9445525683944693301274) (lf 92369178378372)) (node (lf 6912548903) (lf 1026927927625547800) (lf 6912548903) (lf 6912548903)) (node (lf 106115288670369) (lf 9150593952646429409308) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 1112519961656279088) (lf 6913040483) (lf 6913040483))) (node (node (lf 7822230220957683957892) (lf 3195149) (lf 7305703376888051138596) (lf 7822230220957683957892)) (node (lf 130303739076749) (lf 1008913530458210348) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925339) (lf 9371909854331165917228) (lf 1925339) (lf 1925339)) (node (lf 16846266603) (lf 6493947545257412608012) (lf 16846266603) (lf 16846266603))) (node (node (lf 51129237069837) (lf 3391803) (lf 140746078945340) (lf 51129237069837)) (node (lf 33538930286613) (lf 136352529055816) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482325) (lf 9298167925027583557696) (lf 16443482325) (lf 16443482325)) (node (lf 13577380161132323242064) (lf 84667764260878) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 6509830175) (lf 3457381) (lf 6509830175) (lf 6509830175)) (node (lf 16845856923) (lf 9297870667660967264284) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218715) (lf 107764152565774) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089207) (lf 1071977664975962126) (lf 2089207) (lf 2089207)))) (node (node (node (lf 112161730035853) (lf 70927023808577) (lf 738678305187987488) (lf 112161730035853)) (node (lf 1333096278779019300) (lf 963877533110681628) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1630403) (lf 9371720695450234617886) (lf 1630403) (lf 1630403)) (node (lf 130307497681061) (lf 107764152664132) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1253401) (lf 3326229) (lf 990882084149657636) (lf 1253401)) (node (lf 131404458762415) (lf 1026927929101942830) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906611405) (lf 9150422825756193669166) (lf 15906611405) (lf 15906611405)) (node (lf 110016824881924623630630988) (lf 9445453618654073847820) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 88521223397517) (lf 3227973) (lf 999907975236288582) (lf 88521223397517)) (node (lf 466967) (lf 1144031966183538774) (lf 466967) (lf 466967)) (node (lf 14967038103) (lf 1135039055815114824) (lf 14967038103) (lf 14967038103)) (node (lf 958547) (lf 1153009474127265806) (lf 958547) (lf 958547))) (node (node (lf 123708011454623) (lf 3260783) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311917) (lf 8264916049926136627228) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701915) (lf 806241100255068180) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523833451) (lf 720657308266528788) (lf 8523833451) (lf 8523833451)))))) (node (node (node (node (node (lf 155655) (lf 16980599003) (lf 8191075026037589147668) (lf 155655)) (node (lf 864779649745649816) (lf 3457393) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723570745373) (lf 9371720694350722990108) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364451415) (lf 1062947928283119636) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81605370723245044522893318) (lf 70926889590881) (lf 792721499374354464) (lf 81605370723245044522893318)) (node (lf 11879653543) (lf 1116999920441557020) (lf 11879653543) (lf 11879653543)) (node (lf 97926090784102505085681668) (lf 810734799177547806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 1112519962998456388) (lf 16443547845) (lf 16443547845))) (node (node (lf 10330428900450345598996) (lf 3490073) (lf 882802288551755824) (lf 10330428900450345598996)) (node (lf 3288719405) (lf 1135014320159031342) (lf 3288719405) (lf 3288719405)) (node (lf 5436465223) (lf 9298239972726016966702) (lf 5436465223) (lf 5436465223)) (node (lf 110016824881924623227781164) (lf 8707601870102859120652) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 88521223348365) (lf 3211591) (lf 999920069864292432) (lf 88521223348365)) (node (lf 1515699) (lf 1080987068958376032) (lf 1515699) (lf 1515699)) (node (lf 16711868629) (lf 9150666047623862812768) (lf 16711868629) (lf 16711868629)) (node (lf 2023669) (lf 90165322481678) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597603) (lf 114852675792889672658419772) (lf 990873288056471572) (lf 1597603)) (node (lf 55528894275619) (lf 3219847) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523341855) (lf 9297969746852769595420) (lf 8523341855) (lf 8523341855)) (node (lf 9371950412022486253726) (lf 98417028759584) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 14161191059) (lf 141304358904033) (lf 1153009474127495200) (lf 14161191059)) (node (lf 15772115117) (lf 1116999920575774750) (lf 15772115117) (lf 15772115117)) (node (lf 963883583311200390) (lf 8855446048566051340318) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 1062970470351863900) (lf 16040911015) (lf 16040911015))) (node (node (lf 12416458905) (lf 3260709) (lf 8707755012281399296048) (lf 12416458905)) (node (lf 97318524526761) (lf 107214866546746) (lf 97318524526761) (lf 97318524526761)) (node (lf 7583965261) (lf 1144013269854912564) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574767) (lf 8707745985290935238668) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 17044242358287) (lf 3391829) (lf 17044242358287) (lf 17044242358287)) (node (lf 3825639465) (lf 1135039060579942512) (lf 3825639465) (lf 3825639465)) (node (lf 6376104027) (lf 806234502648332300) (lf 6376104027) (lf 6376104027)) (node (lf 8389599349) (lf 108856349261838) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 11074183301) (lf 70927023726687) (lf 7305631313796454940698) (lf 11074183301)) (node (lf 125906229469349) (lf 878287699444989976) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567457) (lf 8412670146501176623132) (lf 70922862567457) (lf 70922862567457)) (node (lf 15101321437) (lf 96762392371248) (lf 15101321437) (lf 15101321437))) (node (node (lf 99516071190675) (lf 9482770504547611443392) (lf 1153009474127659040) (lf 99516071190675)) (node (lf 59926403915789) (lf 1116999921246863400) (lf 59926403915789) (lf 59926403915789)) (node (lf 876635) (lf 9371756731943835041836) (lf 876635) (lf 876635)) (node (lf 136354878750888) (lf 1071933684510212108) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 981886983818403986) (lf 3424565) (lf 107757508788284) (lf 981886983818403986)) (node (lf 1466419) (lf 1080971125838446656) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879364) (lf 8855301948771138011194) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1974385) (lf 891794094777597966) (lf 1974385) (lf 1974385))) (node (node (lf 8191210140627843104918) (lf 3277151) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 6346391615862070296604) (lf 12416524441) (lf 12416524441)) (node (lf 51133398294557) (lf 87964353036302) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980549845) (lf 999907975236206606) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 11275534468) (lf 9445881521099734106302) (lf 882790194729222170) (lf 11275534468)) (node (lf 15503532199) (lf 1144021517937393688) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620231119024) (lf 9298185919634883772444) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930162520101) (lf 107756703416371) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 5838725143) (lf 3162383) (lf 8781442902787499622436) (lf 5838725143)) (node (lf 34637904994319) (lf 1135001672419401772) (lf 34637904994319) (lf 34637904994319)) (node (lf 7315529805) (lf 9298185928430976794668) (lf 7315529805) (lf 7315529805)) (node (lf 1925347) (lf 8781343810401557757964) (lf 1925347) (lf 1925347))) (node (node (lf 33537319477261) (lf 3277117) (lf 8117459212916736180292) (lf 33537319477261)) (node (lf 93091568025198314593337364) (lf 1026937276360065108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 9298276011418640646208) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363565) (lf 1153006175592333326) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6509830173) (lf 3424615) (lf 6509830173) (lf 6509830173)) (node (lf 68723839311931) (lf 7822176177757792567324) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510330736797) (lf 12013142030) (lf 121510330736797) (lf 121510330736797)) (node (lf 13872528070710259515448) (lf 1071986461069115406) (lf 13872528070710259515448) (lf 13872528070710259515448))))) (node (node (node (node (lf 286739) (lf 17114816699) (lf 738671708118220820) (lf 286739)) (node (lf 1008911880453079192) (lf 3424627) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 95509714816837451367415836) (lf 7895990175650529263644) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105785658228184424664121374) (lf 98416626106394) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 3288604687) (lf 70926889394241) (lf 8117360113933724549152) (lf 3288604687)) (node (lf 11879653541) (lf 878296495940796446) (lf 11879653541) (lf 11879653541)) (node (lf 1026937276964839618) (lf 8486313008707584557086) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130307497435301) (lf 1112519963132674118) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 88520954929301) (lf 3244315) (lf 999895880608219184) (lf 88520954929301)) (node (lf 62126769446959) (lf 107214463893556) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989319) (lf 8264979113515059462196) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091597) (lf 792710505600253964) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 720662262378037388) (lf 3162443) (lf 1062971565098647632) (lf 720662262378037388)) (node (lf 2023609) (lf 1144037459110920259) (lf 2023609) (lf 2023609)) (node (lf 16711868569) (lf 9372026978707803340900) (lf 16711868569) (lf 16711868569)) (node (lf 2007219) (lf 1071946878649925646) (lf 2007219) (lf 2007219)))) (node (node (node (lf 2483134469) (lf 139105067180253) (lf 8117450179329202356244) (lf 2483134469)) (node (lf 55528894341157) (lf 3539325) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 8264979100320919928860) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051105) (lf 1112518861070893088) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 7748434236364146507923) (lf 141304224751841) (lf 8707745996286051516448) (lf 7748434236364146507923)) (node (lf 128655344124076) (lf 878297596123529256) (lf 128655344124076) (lf 128655344124076)) (node (lf 1477224663142154308) (lf 9372026940224896368670) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16711999717) (lf 666609712007069708) (lf 16711999717) (lf 16711999717))) (node (node (lf 50031738740763) (lf 3408169) (lf 1062946276331094064) (lf 50031738740763)) (node (lf 132503030849705) (lf 1026927929907249210) (lf 132503030849705) (lf 132503030849705)) (node (lf 101553901350691461298487368) (lf 8412724202890844700724) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110621361578709332567638062) (lf 999876089399083020) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 52228882882575) (lf 3359063) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362543129) (lf 1144052856904466556) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 135799081762828) (lf 6376087579) (lf 6376087579)) (node (lf 8389566565) (lf 129749620326414) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4764852231) (lf 115457138711704186634616894) (lf 8781370839695903424538) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 878297595049787416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268288241696) (lf 9371900838335818137628) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15101321377) (lf 990890336124108848) (lf 15101321377) (lf 15101321377))) (node (node (lf 99516071190661) (lf 3227907) (lf 9445723845626832846880) (lf 99516071190661)) (node (lf 15906250925) (lf 810742495423397932) (lf 15906250925) (lf 15906250925)) (node (lf 1794253) (lf 9298023798844391161900) (lf 1794253) (lf 1794253)) (node (lf 7449976939) (lf 6493920523659648335884) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143888236557) (lf 3359031) (lf 1071964470836232252) (lf 18143888236557)) (node (lf 417811) (lf 116561319460936) (lf 417811) (lf 417811)) (node (lf 12544308438262509764628) (lf 9298167921729048674362) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 70926084202577) (lf 1071938082556772366) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1318945) (lf 3408225) (lf 1318945) (lf 1318945)) (node (lf 67624059232283) (lf 711654507863588892) (lf 67624059232283) (lf 67624059232283)) (node (lf 68725718556701) (lf 98417296834574) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443416757) (lf 120952453726222) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1155085) (lf 2105473) (lf 999883785980477466) (lf 1155085)) (node (lf 8486285992611741450374) (lf 878296495806578716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027619828400288) (lf 9372026939125384740892) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 13134604257418382426148) (lf 12013142076) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 14429659287) (lf 3293455) (lf 999889283538452516) (lf 14429659287)) (node (lf 11142112670088899641358) (lf 878300895061114926) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5167947789) (lf 7084360467899201519662) (lf 5167947789) (lf 5167947789)) (node (lf 68726792478821) (lf 7231844329804901122060) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 51129237020685) (lf 3375425) (lf 999906875724660804) (lf 51129237020685)) (node (lf 828761849185206420) (lf 1135023667417153620) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104422856248672278) (lf 1144031961552699464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419363505) (lf 882793492458504206) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 53330676293657) (lf 3195245) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064438813) (lf 9297915703657241051164) (lf 33539064438813) (lf 33539064438813)) (node (lf 8265136760400524181660) (lf 122057803939854) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2105593) (lf 693635710502256660) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1204357) (lf 70926889607277) (lf 792714903646765076) (lf 1204357)) (node (lf 6644080675) (lf 3375481) (lf 6644080675) (lf 6644080675)) (node (lf 4362592303) (lf 9297942725255005323292) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612319) (lf 806241101060374560) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 5436088333) (lf 70926084087873) (lf 9445525687243228184608) (lf 5436088333)) (node (lf 12416589993) (lf 878307491057238046) (lf 12416589993) (lf 12416589993)) (node (lf 8412670172895966150788) (lf 8265006123018195828766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219142) (lf 135804584968272) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 10805780631) (lf 3391773) (lf 7305793455477668479024) (lf 10805780631)) (node (lf 4362477613) (lf 1026927929504596020) (lf 4362477613) (lf 4362477613)) (node (lf 6375989263) (lf 8265006135112823734324) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007368016167084) (lf 8781442889593360089100) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 990878240020267148) (lf 3293515) (lf 1153051255569743952) (lf 990878240020267148)) (node (lf 1564839) (lf 1117018065000661092) (lf 1564839) (lf 1564839)) (node (lf 16711950489) (lf 9372081032898448162936) (lf 16711950489) (lf 16711950489)) (node (lf 2056419) (lf 891809487940616206) (lf 2056419) (lf 2056419)))) (node (node (node (lf 4630814725) (lf 139104664527069) (lf 999880487445594132) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 3441023) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 9297996768450533867548) (lf 12819226783) (lf 12819226783)) (node (lf 70925010313297) (lf 98417297031204) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 46732801155093) (lf 141304224555201) (lf 8191246169420499304480) (lf 46732801155093)) (node (lf 33538393350181) (lf 107213658587176) (lf 33538393350181) (lf 33538393350181)) (node (lf 630851) (lf 9372026945722454507560) (lf 630851) (lf 630851)) (node (lf 16711999657) (lf 792710503452491788) (lf 16711999657) (lf 16711999657))) (node (node (lf 85232590957988797898440714) (lf 3522857) (lf 8707854091473201627184) (lf 85232590957988797898440714)) (node (lf 132504104607917) (lf 1135014320964337722) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150867) (lf 9371954894725486215220) (lf 14430150867) (lf 14430150867)) (node (lf 132507191861423) (lf 8707854071681992327180) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 105014166282395) (lf 3178845) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639513) (lf 8264952076524132401176) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 76973800554508) (lf 14832853147) (lf 14832853147)) (node (lf 7852564533) (lf 107757508788238) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 13355901063) (lf 141304358985919) (lf 792718202181648410) (lf 13355901063)) (node (lf 8412526040113757855876) (lf 107212584845336) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691323553) (lf 8412724189696705167388) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345474209) (lf 1112518862144634928) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 7822122132367603810436) (lf 3547567) (lf 9445795903220870905888) (lf 7822122132367603810436)) (node (lf 97318390243469) (lf 107213927022636) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925327) (lf 1135001672419442732) (lf 1925327) (lf 1925327)) (node (lf 8255299691) (lf 666609716033650700) (lf 8255299691) (lf 8255299691))) (node (node (lf 33537051025429) (lf 3506487) (lf 122052099571772) (lf 33537051025429)) (node (lf 1466515) (lf 125357412614216) (lf 1466515) (lf 1466515)) (node (lf 121510330785989) (lf 9298113881832055013440) (lf 121510330785989) (lf 121510330785989)) (node (lf 70926084186161) (lf 84666422083598) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 2214846489) (lf 3539297) (lf 2214846489) (lf 2214846489)) (node (lf 12819325083) (lf 8412426952121298173980) (lf 12819325083) (lf 12819325083)) (node (lf 105181121531399715726917660) (lf 135801497583630) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 974951) (lf 140746078945294) (lf 974951) (lf 974951)))) (node (node (node (lf 94568470126724) (lf 70927023841345) (lf 738678303845810208) (lf 94568470126724)) (node (lf 10920724719606218145828) (lf 878307490923020316) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 680003) (lf 6641602572536254922782) (lf 680003) (lf 680003)) (node (lf 15369789637) (lf 130849266171955) (lf 15369789637) (lf 15369789637))) (node (node (lf 14429708439) (lf 3227925) (lf 8191237164420267802660) (lf 14429708439)) (node (lf 12819243183) (lf 954870335063883822) (lf 12819243183) (lf 12819243183)) (node (lf 14832738501) (lf 8855247898978539700270) (lf 14832738501) (lf 14832738501)) (node (lf 62129722662957) (lf 8191075021639542636556) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 85837127663781805736280084) (lf 3547567) (lf 8707854102468317904964) (lf 85837127663781805736280084)) (node (lf 1098977826827436180) (lf 1080981571400237142) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430134471) (lf 1080989262411497544) (lf 14430134471) (lf 14430134471)) (node (lf 17248952497) (lf 999887084514967566) (lf 17248952497) (lf 17248952497))) (node (node (lf 123705863954589) (lf 3342701) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221977629) (lf 6862963500321660567580) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976408625308) (lf 130853897093134) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056315) (lf 8117261028144852451348) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335431) (lf 70926889361469) (lf 9445525680646158417940) (lf 1335431)) (node (lf 1368227) (lf 3473785) (lf 1368227) (lf 1368227)) (node (lf 4228341791) (lf 7896017197248293535772) (lf 4228341791) (lf 4228341791)) (node (lf 8265145767599913156766) (lf 882803943993278496) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1812111379) (lf 141304359002353) (lf 990879885126238240) (lf 1812111379)) (node (lf 12550791341) (lf 1008913529518686238) (lf 12550791341) (lf 12550791341)) (node (lf 98531217785703672605851654) (lf 1008893184392626206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911075) (lf 130853897093200) (lf 16040911075) (lf 16040911075))) (node (node (lf 12416393365) (lf 3490079) (lf 8707746005082144538672) (lf 12416393365)) (node (lf 62126769446953) (lf 1135006070465912884) (lf 62126769446953) (lf 62126769446953)) (node (lf 16040845519) (lf 1008905279020531764) (lf 16040845519) (lf 16040845519)) (node (lf 9298240007367613317292) (lf 990868890009960460) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 18144022454287) (lf 3244369) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023575) (lf 1117019164512288870) (lf 2023575) (lf 2023575)) (node (lf 136353804877976) (lf 720652909616037900) (lf 136353804877976) (lf 136353804877976)) (node (lf 1859763) (lf 1062946276330831886) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1613957) (lf 1153060609606910172) (lf 6051252716781923729434) (lf 1613957)) (node (lf 99517413499043) (lf 3211649) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356260897) (lf 9371810766343270563868) (lf 35738356260897) (lf 35738356260897)) (node (lf 12986944728738600452128) (lf 98418102337584) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 83418980840616371656237074) (lf 9482770506747171700960) (lf 990879885126402080) (lf 83418980840616371656237074)) (node (lf 59927477755949) (lf 1008913530189774888) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 8264952087519248678956) (lf 745551) (lf 745551)) (node (lf 16712081577) (lf 76971182768140) (lf 16712081577) (lf 16712081577))) (node (node (lf 102815008776339) (lf 3211569) (lf 8781713125362212110384) (lf 102815008776339)) (node (lf 1080961229026328744) (lf 963877535526600768) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 46734814781461) (lf 9298239976024551850036) (lf 46734814781461) (lf 46734814781461)) (node (lf 8855513644349823500462) (lf 738671705165299726) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 122606218076311) (lf 3293533) (lf 122606218076311) (lf 122606218076311)) (node (lf 16711622837) (lf 1143997876692123672) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 1071933684510515212) (lf 14698569883) (lf 14698569883)) (node (lf 16712114405) (lf 1071964470836232206) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 10201645188) (lf 140204578824415) (lf 882790193923850266) (lf 10201645188)) (node (lf 6912598055) (lf 1035935126880305176) (lf 6912598055) (lf 6912598055)) (node (lf 141300197695665) (lf 9298167905236374257692) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 1153018270220443696) (lf 15504023779) (lf 15504023779))) (node (node (lf 7822230220957885309060) (lf 3244301) (lf 792723699739787300) (lf 7822230220957885309060)) (node (lf 1062946280693858444) (lf 1026927928967725100) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1053962173398220994) (lf 8412724198492798189612) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1941739) (lf 693631312455745548) (lf 1941739) (lf 1941739))) (node (node (lf 51131384569883) (lf 3440955) (lf 999920069864292412) (lf 51131384569883)) (node (lf 31339638464533) (lf 138551552344136) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832803989) (lf 9371954901322555981888) (lf 14832803989) (lf 14832803989)) (node (lf 13577380161132323242032) (lf 990876586591076366) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 53330676293663) (lf 3506533) (lf 53330676293663) (lf 53330676293663)) (node (lf 1126004372998078618) (lf 9371657643955939688476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218709) (lf 135802839924750) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023655) (lf 1153042459476590606) (lf 2023655) (lf 2023655)))) (node (node (node (lf 918828892453707908) (lf 70927023743073) (lf 8117306070738196004896) (lf 918828892453707908)) (node (lf 1333096279248805926) (lf 1008913529384468508) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1728707) (lf 6641611579735509680158) (lf 1728707) (lf 1728707)) (node (lf 125909316706469) (lf 135802840023108) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 18143619768341) (lf 3375385) (lf 999889283538616356) (lf 18143619768341)) (node (lf 16040452263) (lf 1035935128356700206) (lf 16040452263) (lf 16040452263)) (node (lf 14832738445) (lf 8412580084404233699374) (lf 14832738445) (lf 14832738445)) (node (lf 110016824881924623630630956) (lf 6493992581253686394892) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 121506840682651) (lf 3260741) (lf 1062958370958999622) (lf 121506840682651)) (node (lf 516135) (lf 1026943873429831776) (lf 516135) (lf 516135)) (node (lf 14430036119) (lf 1144046255204073544) (lf 14430036119) (lf 14430036119)) (node (lf 1007715) (lf 792723697592205326) (lf 1007715) (lf 1007715))) (node (node (lf 106113677893785) (lf 3285391) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311901) (lf 8412490002516081475612) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701911) (lf 882803943187972116) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833403) (lf 7231844334202947633172) (lf 8523833403) (lf 8523833403)))))) (node (node (node (node (node (lf 286727) (lf 16980598971) (lf 8707583860102396117012) (lf 286727)) (node (lf 1008894837821505688) (lf 3482023) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 95507501207548606221221916) (lf 6862972507520915324956) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825364418591) (lf 1112518860265586708) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 2214715405) (lf 70926889590849) (lf 7231916398394055458848) (lf 2214715405)) (node (lf 11879653543) (lf 1135014318951071772) (lf 11879653543) (lf 11879653543)) (node (lf 97926681079912863791333380) (lf 7896017198347805163550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 108863664291910) (lf 16443547813) (lf 16443547813))) (node (node (lf 1261038683667218452) (lf 3522841) (lf 891809487940714544) (lf 1261038683667218452)) (node (lf 35737416622121) (lf 1144021519413788718) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376005711) (lf 9372026949020989390894) (lf 6376005711) (lf 6376005711)) (node (lf 130307900350637) (lf 792710504258076684) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 121506840682645) (lf 3342663) (lf 1062970465587003472) (lf 121506840682645)) (node (lf 1564857) (lf 1117015865977405536) (lf 1564857) (lf 1564857)) (node (lf 14430150809) (lf 9298240000213807661152) (lf 14430150809) (lf 14430150809)) (node (lf 2056437) (lf 990882084149297166) (lf 2056437) (lf 2056437)))) (node (node (node (lf 873787397950718084) (lf 114852675792889672658288700) (lf 999880487445430292) (lf 873787397950718084)) (node (lf 29140078370853) (lf 3375485) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575611) (lf 9371756723147742019612) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 135800424103968) (lf 1843297) (lf 1843297))) (node (node (lf 10403111059) (lf 141304358904001) (lf 7305793446681575456800) (lf 10403111059)) (node (lf 15772115119) (lf 1135014319085289502) (lf 15772115119) (lf 15772115119)) (node (lf 1035941177349128326) (lf 9298167906335885885470) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15503777959) (lf 1071977664975962163) (lf 15503777959) (lf 15503777959))) (node (node (lf 1515673) (lf 3309861) (lf 9445624775231123537968) (lf 1515673)) (node (lf 106114751783085) (lf 954870335869190202) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223433) (lf 8412670159695316156468) (lf 6510223433) (lf 6510223433)) (node (lf 69826438291503) (lf 8781532961585907662860) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 52228882915351) (lf 3473749) (lf 52228882915351) (lf 52228882915351)) (node (lf 3825639449) (lf 1144046259834699888) (lf 3825639449) (lf 3825639449)) (node (lf 6241869851) (lf 806241099718197260) (lf 6241869851) (lf 6241869851)) (node (lf 8121131109) (lf 5369200654) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 13221666949) (lf 69827243663455) (lf 720660608143589402) (lf 13221666949)) (node (lf 99517413499013) (lf 878288798956634136) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862469153) (lf 8855392004271011168284) (lf 70922862469153) (lf 70922862469153)) (node (lf 141302345490653) (lf 98418102501424) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 86321931657349) (lf 9482761497348356702400) (lf 8191345248612301635616) (lf 86321931657349)) (node (lf 59927477723149) (lf 1135014319756378152) (lf 59927477723149) (lf 59927477723149)) (node (lf 99740291233317385855844362) (lf 7084387488397454164012) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 136355549855912) (lf 1152998479010840588) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 981886983952621714) (lf 3473717) (lf 990899676335603772) (lf 981886983952621714)) (node (lf 434227) (lf 1116999922857476160) (lf 434227) (lf 434227)) (node (lf 12544200348022960848916) (lf 9298023806540972556346) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 70926084202605) (lf 81369229328398) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 999903581619609754) (lf 3293535) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 16711622825) (lf 6420178592157042720796) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 98417028366350) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549813) (lf 1062958370958917646) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 106507) (lf 9445881521099733975230) (lf 8117450182627737239578) (lf 106507)) (node (lf 15503515811) (lf 711654507528044572) (lf 15503515811) (lf 15503515811)) (node (lf 1153027620231119008) (lf 9371972895929856196636) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 55531981545509) (lf 107764152565820) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10268893331) (lf 3211535) (lf 9445525689442251440164) (lf 10268893331)) (node (lf 61027123601455) (lf 1135014320024813612) (lf 61027123601455) (lf 61027123601455)) (node (lf 5436448781) (lf 9298239971626505338924) (lf 5436448781) (lf 5436448781)) (node (lf 2056427) (lf 6051252709085342334988) (lf 2056427) (lf 2056427))) (node (node (lf 51129505521677) (lf 3309885) (lf 8707755023276515573828) (lf 51129505521677)) (node (lf 93091568007182266614972436) (lf 1035944475614822484) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002017000365523092) (lf 9372062987713613070400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 738678302235164686) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 53330676293661) (lf 3457383) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504365) (lf 8264898035527627112476) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053717661) (lf 7986610190) (lf 139103053717661) (lf 139103053717661)) (node (lf 1693419988264583224) (lf 1153051255569743886) (lf 1693419988264583224) (lf 1693419988264583224))))) (node (node (node (node (lf 548883) (lf 16846119099) (lf 792714902304587796) (lf 548883)) (node (lf 1008911880453062808) (lf 3539315) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 95509714830349899516968988) (lf 8264925057125391384604) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658223678075989245982) (lf 1071941381091909658) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 5436088335) (lf 70926621089889) (lf 8191147090228696973344) (lf 5436088335)) (node (lf 11879653541) (lf 878297595452440606) (lf 11879653541) (lf 11879653541)) (node (lf 954875284410613892) (lf 8855247890182446678046) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 134705543946405) (lf 120958292295760) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10268893333) (lf 3277083) (lf 1062946276330930224) (lf 10268893333)) (node (lf 7583703087) (lf 954870335466537012) (lf 7583703087) (lf 7583703087)) (node (lf 7449731143) (lf 8855274923874838855732) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091565) (lf 8117360102938608271372) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 8117288054694580748428) (lf 3195211) (lf 1071978764487606352) (lf 8117288054694580748428)) (node (lf 1564851) (lf 1144037463741677664) (lf 1564851) (lf 1564851)) (node (lf 16711950549) (lf 9298276037806919712880) (lf 16711950549) (lf 16711950549)) (node (lf 2056439) (lf 1153011673150554126) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630618117) (lf 141304224719085) (lf 8191237155624174780436) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 3359103) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 8412553052910864777244) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329681) (lf 1071944679626792992) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 1220629) (lf 141304224751809) (lf 8781532972581023940640) (lf 1220629)) (node (lf 128655344107682) (lf 878300894658461736) (lf 128655344107682) (lf 128655344107682)) (node (lf 180324806475844) (lf 9372080983420424912926) (lf 180324806475844) (lf 180324806475844)) (node (lf 15504023721) (lf 693631310173945868) (lf 15504023721) (lf 15504023721))) (node (node (lf 85231410240267290920763402) (lf 3424553) (lf 1071953475720052784) (lf 85231410240267290920763402)) (node (lf 132504104607919) (lf 1035935129162006586) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 8855446060660679245876) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 1062926485121794060) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 86441664369572614550798358) (lf 3424599) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120705081) (lf 6346382606463792283672) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 882803942651101196) (lf 14967087323) (lf 14967087323)) (node (lf 8389566549) (lf 130849266171918) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1237127) (lf 115457138711701987074490430) (lf 738675006653104154) (lf 1237127)) (node (lf 8412490009117514285188) (lf 878300893584719896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268288176160) (lf 8265105201110486532124) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 141302345490593) (lf 999897535378866224) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 117110136316053) (lf 3260675) (lf 8781650066171335786528) (lf 117110136316053)) (node (lf 11611185293) (lf 878300894926897196) (lf 11611185293) (lf 11611185293)) (node (lf 1925325) (lf 9371810775139363586092) (lf 1925325) (lf 1925325)) (node (lf 7315742819) (lf 666609714691473420) (lf 7315742819) (lf 7315742819))) (node (node (lf 33537319477275) (lf 3408183) (lf 1153029265336860732) (lf 33537319477275)) (node (lf 1482931) (lf 117660831105096) (lf 1482931) (lf 1482931)) (node (lf 14832804051) (lf 9150666026733141884986) (lf 14832804051) (lf 14832804051)) (node (lf 70926084202545) (lf 1153002877057400846) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 18144022470681) (lf 3440993) (lf 18144022470681) (lf 18144022470681)) (node (lf 11585104751533025091634) (lf 7822131141761518780444) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105181121531399715726983244) (lf 96760446189582) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9298276040562678857908) (lf 122052099571726) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 3020136461) (lf 70927023841401) (lf 1071941381092147226) (lf 3020136461)) (node (lf 1384489) (lf 878297595318222876) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 9298275991627431346204) (lf 1597507) (lf 1597507)) (node (lf 13134604253569890156580) (lf 7986610236) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 10671546515) (lf 3326223) (lf 1062939679261163556) (lf 10671546515)) (node (lf 11142328850567662002214) (lf 878304193596047406) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7315628109) (lf 810743595270570030) (lf 7315628109) (lf 7315628109)) (node (lf 59930565189677) (lf 7305631306099873546252) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 51131384569877) (lf 3408193) (lf 1062957271447371844) (lf 51131384569877)) (node (lf 1098979476296319140) (lf 1144030866671910996) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12618104419007622332438) (lf 1080987063388209224) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248952557) (lf 891800691847462926) (lf 17248952557) (lf 17248952557))) (node (node (lf 6510092321) (lf 3244397) (lf 6510092321) (lf 6510092321)) (node (lf 68723570860077) (lf 9371702679952213475356) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811344028) (lf 135804584968206) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249018041) (lf 7231817312605183361044) (lf 17249018041) (lf 17249018041))))) (node (node (node (node (lf 1335429) (lf 70926889558125) (lf 8117360107336654782484) (lf 1335429)) (node (lf 11208532131) (lf 3408249) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 9371729701549977747484) (lf 4362592287) (lf 4362592287)) (node (lf 140202699579551) (lf 1112485875721568288) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 5436219405) (lf 116061638510497148659695712) (lf 882793492458733600) (lf 5436219405)) (node (lf 12416589993) (lf 107212987498526) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 8412580075608140677150) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 129754385449040) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1253527) (lf 3490077) (lf 882802289357127728) (lf 1253527)) (node (lf 62126769446957) (lf 1035935128759353396) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731087) (lf 8855301945472603127860) (lf 7449731087) (lf 7449731087)) (node (lf 8855504637150434525356) (lf 9445525676248111906828) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 990879889489035404) (lf 3342667) (lf 1153052355081388112) (lf 990879889489035404)) (node (lf 1564823) (lf 1135032463510175844) (lf 1564823) (lf 1564823)) (node (lf 136354475983060) (lf 16576307214) (lf 136354475983060) (lf 136354475983060)) (node (lf 2056403) (lf 96762392346638) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1155205) (lf 9445872513900345131228) (lf 1062930883168305172) (lf 1155205)) (node (lf 88255274414894044227608580) (lf 3473791) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 9371783744745506291740) (lf 17114325167) (lf 17114325167)) (node (lf 53332555735073) (lf 98417297195044) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 46732801187861) (lf 141303956250817) (lf 8707755003485306273824) (lf 46732801187861)) (node (lf 26941055082509) (lf 954870334661230632) (lf 26941055082509) (lf 26941055082509)) (node (lf 745549) (lf 9371729710346070769708) (lf 745549) (lf 745549)) (node (lf 16712081637) (lf 76969840590860) (lf 16712081637) (lf 16712081637))) (node (node (lf 85232590957989897410068490) (lf 3440943) (lf 9445723854422925869104) (lf 85232590957989897410068490)) (node (lf 132504104607913) (lf 1144021520219095098) (lf 132504104607913) (lf 132504104607913)) (node (lf 8043744303020015894674) (lf 9298185932829023305780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 8781650055176219508748) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 122606352326811) (lf 3195229) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526453) (lf 8855247886883911794712) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 135799081926668) (lf 14967070931) (lf 14967070931)) (node (lf 7852433461) (lf 990899676335603726) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11342651527) (lf 141304358887647) (lf 8117360110635189665818) (lf 11342651527)) (node (lf 1368103) (lf 954870333587488792) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 8486511165991677591580) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821409) (lf 1071953475719815216) (lf 17248821409) (lf 17248821409))) (node (node (lf 7822230220957885309074) (lf 3383707) (lf 792723698397610020) (lf 7822230220957885309074)) (node (lf 130304007577765) (lf 954870334929666092) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794243) (lf 1144008871808401452) (lf 1794243) (lf 1794243)) (node (lf 16040960235) (lf 8117234002149041668108) (lf 16040960235) (lf 16040960235))) (node (node (lf 51129237069845) (lf 3522871) (lf 129749620490300) (lf 51129237069845)) (node (lf 1482805) (lf 126456924258376) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 8855446067257749012544) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129722499121) (lf 882790193923571726) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 35736342749209) (lf 3375461) (lf 35736342749209) (lf 35736342749209)) (node (lf 16845889723) (lf 8855148809891132719132) (lf 16845889723) (lf 16845889723)) (node (lf 105181121517887267174711324) (lf 4026949646) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 974935) (lf 999920069864292366) (lf 974935) (lf 974935)))) (node (node (node (lf 112160656171140) (lf 70927023808625) (lf 7231862355198526914592) (lf 112160656171140)) (node (lf 10920724719606218145828) (lf 107212853280796) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 811075) (lf 7895981169550786134046) (lf 811075) (lf 811075)) (node (lf 15369789605) (lf 135805658841148) (lf 15369789605) (lf 15369789605))) (node (node (lf 14429642887) (lf 3277077) (lf 8707745998485074772004) (lf 14429642887)) (node (lf 16040468655) (lf 963877534318641198) (lf 16040468655) (lf 16040468655)) (node (lf 15906480325) (lf 9150395804158429397038) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930605) (lf 8707583855704349605900) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 85837127663781805736280076) (lf 3178821) (lf 8781713136357328388164) (lf 85837127663781805736280076)) (node (lf 516153) (lf 1117010368419266646) (lf 516153) (lf 516153)) (node (lf 14430134423) (lf 1144039658134208584) (lf 14430134423) (lf 14430134423)) (node (lf 1153054011731837104) (lf 1062937480237678606) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 106113677910169) (lf 3162479) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311925) (lf 7084324429206577840156) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 140746078707726) (lf 1826911) (lf 1826911)) (node (lf 8523849851) (lf 6051252713483388846100) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1597575) (lf 68727329366109) (lf 882786895388966932) (lf 1597575)) (node (lf 1859747) (lf 3506553) (lf 1859747) (lf 1859747)) (node (lf 8523341883) (lf 8264952078723155656732) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161194654) (lf 1112496870838009888) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1812127763) (lf 141304359002337) (lf 999887084515196960) (lf 1812127763)) (node (lf 15772016813) (lf 1026927928028200990) (lf 15772016813) (lf 15772016813)) (node (lf 98531217821735768159698950) (lf 1144001175227007006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007367) (lf 135805658841168) (lf 15504007367) (lf 15504007367))) (node (node (lf 1253525) (lf 3178789) (lf 8781532981377116962864) (lf 1253525)) (node (lf 7583703081) (lf 1135014320561684532) (lf 7583703081) (lf 7583703081)) (node (lf 130856783569094) (lf 1080962874132201524) (lf 130856783569094) (lf 130856783569094)) (node (lf 1957999) (lf 999876089398919180) (lf 1957999) (lf 1957999))) (node (node (lf 52229017165851) (lf 3293521) (lf 52229017165851) (lf 52229017165851)) (node (lf 9076653869361316282518) (lf 1135033563021803622) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 136354475983000) (lf 806232303625043980) (lf 136354475983000) (lf 136354475983000)) (node (lf 1728691) (lf 1071953475719790606) (lf 1728691) (lf 1728691)))) (node (node (node (lf 10000375941) (lf 1139548161054703836) (lf 6493974574551758274586) (lf 10000375941)) (node (lf 99517413531813) (lf 3277185) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862583857) (lf 1080949679992668188) (lf 70922862583857) (lf 70922862583857)) (node (lf 12987084341976450695200) (lf 135801497681968) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 83418980840616371454885892) (lf 9482770506747171700928) (lf 999887084515360800) (lf 83418980840616371454885892)) (node (lf 59926672416781) (lf 1026927928699289640) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 8855247897879028072492) (lf 876623) (lf 876623)) (node (lf 136355549855972) (lf 990868890009583628) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 837756402579759250) (lf 3309873) (lf 9445795912016963928112) (lf 837756402579759250)) (node (lf 1080969475564880044) (lf 1008913531800387648) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 64327672045637) (lf 9372026952319524274228) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372026984762365821102) (lf 792714901499052046) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 122608365592731) (lf 3342685) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953526441) (lf 9298239960631389061144) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 1112519959240359948) (lf 16846119067) (lf 16846119067)) (node (lf 16712114389) (lf 1153029265336860686) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 11275387012) (lf 140204578824383) (lf 84667764539418) (lf 11275387012)) (node (lf 11342766243) (lf 1080971123154092056) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695649) (lf 9371954881531346681884) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772459235) (lf 1153019922709741616) (lf 15772459235) (lf 15772459235))) (node (node (lf 1237015) (lf 3260685) (lf 8117360116132747804708) (lf 1237015)) (node (lf 1433647) (lf 1035935128222482476) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8855446056262632734764) (lf 1679437) (lf 1679437)) (node (lf 16040943843) (lf 7231817308207136849932) (lf 16040943843) (lf 16040943843))) (node (node (lf 18143888187405) (lf 3506491) (lf 1062971565098647612) (lf 18143888187405)) (node (lf 33538661720085) (lf 139651063988296) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443416773) (lf 9150666030031676768320) (lf 16443416773) (lf 16443416773)) (node (lf 13577380161132323012656) (lf 999883785980035086) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 2214830105) (lf 3539301) (lf 2214830105) (lf 2214830105)) (node (lf 35738222026805) (lf 6346436651858344083484) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890928797) (lf 108863664209934) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023639) (lf 1062971565098647566) (lf 2023639) (lf 2023639)))) (node (node (node (lf 3154370575) (lf 70927023743041) (lf 8191093047033168429088) (lf 3154370575)) (node (lf 1333096279248805924) (lf 1026927927893983260) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1859779) (lf 8855220868584682405918) (lf 1859779) (lf 1859779)) (node (lf 16443613413) (lf 1112511166905303108) (lf 16443613413) (lf 16443613413))) (node (node (lf 31338296188949) (lf 3408153) (lf 1062939679261327396) (lf 31338296188949)) (node (lf 16040583343) (lf 1080959575597277230) (lf 16040583343) (lf 16040583343)) (node (lf 15906480269) (lf 1080959575597318190) (lf 15906480269) (lf 15906480269)) (node (lf 110016382146554406048989228) (lf 738667308729532428) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86322065875085) (lf 3293509) (lf 1071965570347958342) (lf 86322065875085)) (node (lf 516119) (lf 1035951066443415619) (lf 516119) (lf 516119)) (node (lf 122609976533143) (lf 1144050653250650184) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007699) (lf 90163980304398) (lf 1007699) (lf 1007699))) (node (node (lf 123705863938201) (lf 3309935) (lf 123705863938201) (lf 123705863938201)) (node (lf 33538661785629) (lf 8855211860285916020764) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690001951) (lf 98416223453204) (lf 53332690001951) (lf 53332690001951)) (node (lf 8255135803) (lf 7305631310497920057364) (lf 8255135803) (lf 8255135803)))))))
set_option maxRecDepth 524288 in
private def p44483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25ac4714521897e12cc2858507260a3f240cc8fc71f8a3e9438089eb13e2288c4fe89091376148404b80991d763dbc01b81b71eb24c5c0a4815d00ee13f47e15317898212f425981310baa02747e191ef1e894c5608c80d4a62716bc27e818b0c8e4c462ae85ec936f28944db52fb8dc60ac401284dc9f93142c28493050a0e140c25f84bd09664bec7e48fc71f8a3f2c7d2930710ae1c047e189f113fa26ec9888f6f0c9e18842dd8f5902ba14842ea5311897a12cc31b9300a61f27c4986d1df0ba94c2e167824aa61316bc31053078b5e215c3238620a60b3f1c15e8fa4a5f721b428385090a16140c25f84bd09664bec38089f113fa26ec290809701323dbc7e48fc51d763e9498180371f8617540b7814902ba3d1403b8f59099a4812981c64909fa06242d786210bda17c442e87c510714c060b485d4a5ff11e427c80430d12124297ec0a310814bee2858fc6a5f31b8c15852f781464bd62dd8140a5e713f40c48076a5e31f7c3ed8624a5df133426492ed8fbe1f6c30d52eb899613248fc52e986ae0942487c9fd121d4b9e10c82dca5cb1db439f52e384320ac2970c8570c414b7e02984a6a5bb133c26487690d461ce296dc219049d4b662b080d4a5af1fb43b488c6a5ab1c04969d2c513794b4622c845f073d46de8db8700a59f1a8c253493f939224fa966c04709ea159424752cb89f61b7426e52c984b60902963c4f3005601c48db86fea58b27244f946238092124a30fc62309a6187a961c4d509b61872917c7db086648ba433c7db10cd4b064038838a57f00f424952bd8fee1f4c438872510954aee1a780c907760dc295cc657041d4ade1c5838703954ad632485f0932f265c26352b392f2266a958c42d08c94abe2ca805ca55b0f0492ec3bf00b528be92e8a2ea55728944f652a98aba0632953c42d114e11aa1e8c34902560f42952c34907a14a8e1c5838703814a865188a2ea53f3ad404a8f96a53b16b40d58130a53708042345299813a04c24bcca2512f14a5e09891bb11b14a56471896b13014a4e0459130a523047c02e494594362512947c0b506c925665188958a51b3cfc80a808b1d994a2e7b69289811642a2943c15b1fdd4a164b78448a5073ff4768814d1fdd4a0633987a0a4ff0394297856ea4fb1f6c3088867072e160293dc0b124f348dc1b252778eb21d543a79192a4eb048c10452738a9e1e82921c7d10752490a938c12300b949be21b873ca48b1f0c922526d877e10b419b8464a4d7033c2f652698fa21ea42b687e7135b49744d6494b82de3b8a46ac8d512950d961a38364a4cf1f6c4008862a4cb28ac4d252639dde3bb42558ef0a4c34944083525f869e0edc3e38370a4bb28c450a524d87661f449264931940e24c292dc3b708c94966387883ca4af25c450cca1b143149563e1883aa4a70424928c8d3143d0dd61a78374a49f200441c524d84fa1f9c925c931140e2872924c34f076e0dc2923c70f107149163848838a4871f9c1b192419286285a91fc4390381071e2ae80da8387070c1cb81c69fdb3fb40ad9024a47b1f1c41d523b900220ea4b9c8d512e5240650d8900a47302bc08249e7940e279a91bd2330209282651588fe91af235c5048782a46b486447e5233928623fa918c96f128728ac4a1522f901a219a4a6c8d7129a0e0a497c971143624ba4f0ca3113c148b608291c38706470c47e4a05940e2812915c799073d48a61d8827d021224c45038902a44f20043d0522592da1122911c7db086e219c434879905f20e7a482c12300c1234e4698904a4430d443ed880d0f410dbe1a7836e86e70d3c1b9521fa23a206488c521d823e018290dc7f9079f0d241e75219946226b290bc80110c9485636e920ea427194c908c11b030e083a907c219055548364be88f793fa23da420c5b502810db61a7836c907b21043c3883ca4171f1441f446d8706470c4b6446988da0e1c23452099aba36244488d8aa40f357c6c788751b2148160518140a4070624900c04300ed47fe0c291faa3fb032c8fdc03f00ed117622e8457073d47e62bc84a4a3ef0b6c27f804100f147d64f791f3942625ea8f8c39508c915c63eb8570a3df13f401f818b00ed46a602191a8a3db0bc449bc383126e286c4a844a788f6129a8f5c04309f201e28f4c2d500f124e65038938a3cf0bdc39e51e5876e119a8f1c5d523c3237c8efc9fd1375477623884eb0cd200d424351db8232034a8ecc03508e2121c11a91d792fe249e4e48926a3ab16dc3d051d3886a0e7a8e8c5bb09b9473e4118702a39b007400b91cb8532017a8e4ca2b1415260e5118982a38f007400b805ea38b1d2c37f51c3946225328e0c28d00bd46fe149805e818f10e440080c691cb288c47251bd82260e7a8ddca23121146e64858a2511cd46de4f989c911c146d646e89239426248a8d9c37b06fe11328d8c5c70f5e209a4e8c9d313a115b6297856ca35f17240f2863e818f1f6c309889f10cd030e06180c7004d46b63ee8265073d46ae219880d07b9467e3d986f5233d46a627c8490a34f105c0ee84508e6f1f6c39b91a584d21aa28d1c72304ba0bba8d0c58101da16828cfc65b0cd946761d18347045a0fcc1b14297852e0a1c1cf4d838faa1f5c6c14cfb8826105467d519b87460f7c22542418cb61a5a11cc2390482009a3f1c7d10fc52ee61d183ad1771) (q (ReplayFast.packedGroup 6 0x12ee37387a08107020c282934b0976020c288850d0a0a3f3c7e88965036e3d6c260814902b205540ae8ebd1e8e3f3427e86490b5e4c42260c5050a2214347e781b71eb6066415e850f1fa6130425f84bd096627b44f98fcd10461c044f589f1144627f448489bb253204c42eb8f47013614e40c2803f262927ce28285110a1a3f3c2878fd313da06dc7ad8199057a12fc25984fd031242e4409870113d6288c4849299193127b60db8f5b03320af425f84b31d7a4c74380881310363f54327934692cb020c28785110a0a3f4c2868fcf0976140c4b2814913da3af44f98fcd02ba05bc7ad92f71e8d27b60a4815902d605c47ad8f4725fa3f324b2c0830a2214147e882bd0a1e3f4c2868fcf0976140c25f84bd096627b475e89f31f9a208c38089f113fa25944dd85d50c4e4d8421d840b081e0f24371935b1f0a0d7c9af8f46a6c3048c106535f830a046c103535d8886102a9adc2cf2607086415749f3a60e4c0a4f6c2bd0606130425f84bd09664d6c7e688230e0227b44f889f3144a27f44e4893d12ca26ec47085d50bae01c43138539005200ac0168f471f0a0464106843b0816103c1e4835701b21b8c10c801b26a20ac29adc503098212fc25986490b5e4c1c99e8fd510361c044f989c911c201c40159359030e3d1a4f2ca1b13c94d66105820726af0f04232534d8c8a4c4225dc0830a0a12ec9a5c5111f4d4c3e9878700a68b1b8c9714a0b94161e0a25dc0830976143428285111f9d12ee0418505097614447e853258dc61cfa25dd3450976020c28785110a0a12fc25e84b3057a4c94220934b1f9a3f4c41181690e0227ac4f88a2313fa24244b289bb081e175c2ea83570a7218e47ea8857269a4d4c7a385411f6a4d5623c84f90086123a9a9c03f02fe028c06d534d8a1e14442828fd30332140c26084bd1eb604c494c809b1e8e00fc37180d9269a03a421a81c0a6a3016c16f826f06454d3e08f80d8a697110415e850f0a22141428184c1097e12f4259934b1bd237947e68fd310461c044f589f1144627f448489651376103c2eb85d506ae14e431386391faa215c310861f09b616ec2bd8f5b269a0bf417f839f03b604c404d9299006e049c06c8f46a69b1da439f534b8292053c0b0816920d64bdc8195343803a093a992c0830a2214147b8531391762ffa48ec9d3123912ee04185110a1a141425d8fcea5f71f1c96044bb8c8a12ea64cd1ef1e8d2eee64c81d51775480e0a78ee08977020c28785110a1a14141818503097e12cc9018469268613f47e78fd31fa23dc47ea85af057a110440d870113d627c451189fd1212259425d819925f605240a781610be217b47ad8f470f8a028c41c880702894bee28685050a223f3c2d7850f1fa637946f484fd0a06102c1e492fb26263d6a97dc50d0a0a14447e785af0a1e3f4c27e850325323d1c371818b14ea137225dc5af09fa188497d840b029217c42f687c509754bee27e83c90dc64bec26e873316894c4e0c18c3b14ea05142f684dd01561f148bd52cd88f24b32901c0830a2214147e880830a1e144428685050a0612fc25982bd264a1c044f589f1144627f44848965268a13f46f48de51f9e3f4c7b885af260e11040cc93131e8e058494c840b1eb60f240c181450be2008c0558831240532062ab8c810f414d260498f30a64b020c28785110a1a14142818813268a13f47e78fd30b5e4c929a3c85721754d1604193438a2214149a0cebd01263dc2982c5d1256b26dc4cd518393da28944cd4083810645442858fa491e7289447950b5817e23d650988f4939f28644e750699212288c4bb49af943626ba818c21904a1320623f86e509b9282637386e50f41020e0418813141240c48be9069103632048c084fd0b5e191c2f585f10312060c32385af0a063f0428b917f260e215c982861aa063020c28590b5206142ee3b487ed117942d6283850b1412020c40984fd216a06247e290b98b5e4ad285aca0909fa141c28480831026140c04c90b7217242d440d918321754c9698388570be217ac30d8183260b03d40e0842b0b0a2302901d17b09b9460e2d7864710ae17ac30d85850ed222f28bdc6e10dbe1e82834d17d104645e2818cfc710463f0a640d17b0a2a3f02504d1630a16025c75d49a592f645fc289917a92f7142428391828a4328244d240838a42020c8a844bb8b5e4c1c92786208107480c2909325260a12fc259917d1f821c040408517010614544f589ef13e245fc8bd8a23142627f401b890912f626ec25d9179206241a40bd80750b7605ec0db850325c2050c41e829d190140c601b84c1097a12cc0ae92990262175c818809b0a72061498a52038a42458e79480891f8112ee25d84b309fa062432485af240617b403b91630a7200a402084890cd243e299fc21f05614b8632792e0a67b2184310533b8f121e5441f533990ae1cfa99bc7bb107d4cd602082cf00f94cce23f87a0a6631b8c99653258a424c940468fc0a65f1b8c26e532d859e483a995c21904954c660bd931900ed4ca649e8963944a258a993c3c108c54c9629090b0a64718ac2ea532186ae08da98fc3bf08c94c7626084bd096627ac4f98a23139224244708131000201c298dd2d104194c662668140a533130425e9298a62f14e42eb530b808208649855305857a45f27e4c53901b13d664fe896491c7) (ReplayFast.packedGroup 6 0x27417484ef0d9a13e48f593d921d600c49d3847322a2014c02e93a1091e03ec33185390dfe02ec9edc8fb13e94e9e04e85a709de01a4366898d132e254c4fc891313d61cb496489fd0e021ff420f8819079e4e9c3e953d9944a0b3c78d53d7a2b24f148ab86cd27954f5616593c8a79f455c36693c5144a3c6c9e58037279e4f4e1658074a79f289478d915709de01a4366817b20be169c9e6914508e2254c4f593cea7a319a487553cf944a3c6c8ab84ef0e021bfc40c866922b643ac230877505aa28aa900c4f924014f3616591eaa79701a45128f1b056647ac8a293c9006e01d40c293c70066408a9e4c14900f601d42668015007e0504811815720bd4f1e238915709de289478d817b030a417c81185a70a82254c4bb89b527121be42eb45a3a3d6451423889970b46169c82f817b0282005403a53c5944a3c6c97b9152a787010487546a38e8a1d548ad8857141a1a8c26d8738a7830bdc1a053bf8cae167a9dec46104194eee8a893b980a6146a9dbc17924094ed622693b392b625ba9d8c7430c3e1a4c2b4849ea5cf4b9c8ad53af8b4a265a9d6c217004d4eae36582df273d4ea62d38132a74f258451d53a582da00ac03853a382f24682347c67d0d1e1e829c5c5bb14194e262a08488a67b0034119530782260a5a94ec627253a1752975c6930d7d4b9e2d185a5141a4552970c2c9049d4b3e029805e801f46ec2d38131001e254a964c5a7258f027409a529d9032195c8ad529788aa4e22771c1191dc549fe090820ea48716b45084225844a2322512ca251f4d47e60918206a343028c06a519b8d4a09b2640c6e325f24b9c1564a418d9a0ba43964a3f83fa018a518c29700c528ae1478342944b2894514c08922112896181938a94470d446404a1b80ce4b1a509c7df234128460159296941f1eac9214a0d8a3a4b82505c51d2679281e3eb927e93fb01ac94e49d38faa4b22426c51923f109063ea82408d331f5434c469b8faa1a6a34ac7d50d291a5e3ea8696890b11c4242448988e21222243c471090d0f4e1a483d28adb1f5c2b647e98fa21fa23f2c7d10fc91f9e3e887e68adf1f5c2b747d38fa62132427c7d3109d212e3e9884a893f11cc24f413780d604da097c06b025d04d60358134826701ac099449d88e61272098c06b02610d8e1a3836286cf0d1c1b3408580d2021224dc47309352696209919a80e3019c038497b92f626924c8c05325d525ee282897a8a37146c96749758a3a4c1a4b0c97512c124ee4ba893a926b25d449a490792ea241a4b5ca1b1321253e50d894e91a325ac468496992d625a2494c96b1251244e4b5891291f725ac47d48ef92d623ba4c6ca251319232e51288ca9243289449049b393a626ca4d4c9d31351245e4e9891693b7281c4ed498b940e262a4fbca2b141527665158a28939328ac4ec495b9456256a48aca2b1229246651889189383272452049679392259a4d0c9fd147d1ee650987b8919b284c4664533944614ca4a9ca2312a5232651188c8932b288c4fb4993944627023dcca110f711e0e5078782932328343c14533934214ca263c993098d263e4c884c6931b263c2634955932a131a4a9c98d098d0e0e4aa838292a3254c1c1494f92a20e0a467c94f0705004646780109197232c00848d191a20042466c8cd002123264648010a74300f424852bf88f24afa95ec4232579485e3ed92168c4711e4311526d914e49b2431c7db10c52ee61d78bb890d71f6c43548658fb6219229bc47d0a6d123e23c848e90d31f6c43440ad86aa02b21b8c34f06e146963ee91a48d531f74354519d8f6a4672254c47b0951129623d84a48cc311fc330448d88f2123224ac4790929124e23c8492892311e424845818fbe160290ac2d12429360e3e88d82a35311e48d449c593fa271294bc06702a6027494b8070854300841508144a73f0b24907539d84961f2c924539b851e093a9b3c5b326cd4e660d9839ea72f014c9cac119007201729c9c03d239527fe4e489fea72319d434287a0a71f2114396538d8246083a9bac4fd26e94e2e9b89108a6ff04649bf538988b64e029c3c045049d4e060279380a70b115417d8340a7071a4c361538180a20e7a9bfd37b01a94df6366872ca6f7006c02d5379a3ea1bfa9bbc03700ed4dd6165807aa6e713d423c8559007a123a9b8c12300cb0a64031c063002601929b7c7c310714db637182f70555472641185d484ab0e0c3c191c9129d093612a801704994dae3e1883ea6d30ee406953678b621e824d2c9a50a1a143c8c75365a5a61c0a9b1c29b073d480e9b1816524054d8e7788159208d4d86018835f017d255e1c1897512ad4cde461933711894d2e3f685a0921728944855347a68e05740b49046a68f42f40a7906aa67f1b9499f531d8d921b1c32e86a8a08341047758edd02a23c72820d041029a059c8305041a13a056c82048db944a236a98ac47d09b9453e29c85a09e93451c40c914e9e733d240ae816f1e713d267a481551eb946ae1a891aaa6232cfc5a58879168d26ee4dd89fd12f94c3e4118700a5ef00dc979529981b20652771c03900b532062f885ed100e1f1464043dd86a210c41ee4c99993205940a781691dc5326664c817102ba3b6264ccef302b241224f9c4bf097a12cc411930e93db18e42ea496586a20f72484c81b10463f72260c35701b1))) (q (ReplayFast.packedGroup 6 0xdc03a82cf21d619a401a82cb22120acc03b84cb08e213bc0348e6d1ce225fc4bb92c5124e23948dd895312d60214366915b06120b7c8ac8233001a084497c83c9086204dc82f81b3027a009c028938125a2048495c4a0d80224f14172915709de01a40cc8a251e3605240bd818503ea07c429d9023122628348a284710de2265a506c04323d60acc16582cf22122834025805c941b455c27791bb136a13e40218199121e23ac9eb85d71032456c409905f013a43ac018890d00d2021416f830f05d2456450684c3119a084497c91ab2175283648892c504461bfa2d1d3c300e914ee0a4817b030a417c8118361813a04c2172c5a70b4a417c0db915480233e9c17284cf099a1324008847122ae4f1427793a7144a3c6c7368e7100d2168c46891090a76408c01f920520be169c67282b3059e43ac01a8669141a254c08c8205040e10ec3138361091225fc4be92c5127e477c4b585cf22b61bac22f88a908b222ec9c093510e7d28364f5896b22b6046c5064ce58b4614ec8118a251e36336601f80748a77289478d93a70b462344884801122ae4f1427780330a764f2415982cf21d619a49c4897f258a25ac8ad8123141b195c10349878f92159a4b5c4ef10321d54382453ba78a00440198a251e36168c8ab84ef0a76131401b8075059e43ac334938912fa477c94e91f891a30b2c139801700e914ee00880330b4601a42389157278a13bc9d38a251e3600dc03a93cb05960b3c88490eb0cd24e244bf8977258a14ec4a945a385ca133c266801109024f142e093a7144a3c6c8ab814902f60614039905f2046169c04e85410b461bbc37892c913fa0f248aa82af26b6283410f90eb22b620f4334881919ca33643e486908de3150401984ef121a46ec8f989b527121bb42eb46ef8a8200cc27786f10dde175c4dd93888b47455c9d393c500220b942678149144a3c6c039817b20be061481188cb221202742d38069099a11c427793c70b46254c48989eb13fa4fbc8aa8a0d22b5232e019809d0b4e13bc17b939f055a43ac1e48669026a15fe83493888a774fbc9734533a712122481183618a72046406a835d80360172172cfa7002211c48ab93c509de4e9c5128f1b1cd639bc034803723fe01dc03c9023029205ec16780330a82417c87585a7013a19a49c4897712fa46ec4a988f723be4b244fe81310d9e1b4405f929d0bae10748aa836110320f3c8ad895d10ae25ac30f85690a6509ce165936c84e325dc2d3895280233e9c5128f1b228a00440a492008447198c8d44011944a3c6c8a280112401044e28e91d081771d1439f4011a74e0044025804d0a364542008d3a7002211cc9dd4011944a3c6c0c2902323d60b3c8758031274e1b8c9e284f900864f5c9ef9109056605ec82f809d0b4e01a48ab84ef039a39b47358e6f1ce215fc36786d102260b7c17282e100224fac8aa89bf13fa4a742e8890d0c5623d48ad80bf024602ec106805d01be014496841a9806209ca089c6d10d9e02742d38271022604c48dc80848227084c1088031013a169c0e681a50352044c09a8911121a249c47a8223017609ce11b80bf0cc614e424a40bb91ea00c41ae836112ae0e0c3c188d30a76042405d4223842600c4139822307064f8405c411387920f3c97c895d05fe0bf44a783a127020e7c089805c84e31b44018809d0b4e01a427788d11192232c4df891f11ce02140d281a927e209c411986630dda4c5c24a4011944a3c6c27c93a70dc611e428e84dd0b6e16e48ab857f0da2061481191eb059e43ac01893df22120acc0bd905f013a4f142d38069008613bc7358e6f05be0b9417093eb130e26fc94e93b1042200449f8890f034a04c29d8c51d0dc64be48d5896527620e5c8a880ad27e7014c01353f1806202744648011123e243c96483cf12ba253c1ae8273045d15fe5128f1b030a408c8f582cf21d600c49d386e327be4424159817b20be02749e285a700d2010c27c915709de26344cb8953130a244c46889eb136a27f410893ef253a45548ad88570c3e15a428e847909ba16dc9f8915100a615fc0568026a7e3127c34984910e72198c3a286fea7df13bc40c87550e014fb62c384a4a7d7027448988d1259208441e482b0a7d303ec05d53a7a74e3e9a9f3c6b927cb048c03153e191a604229e3ca251e3605ec0c2905f204601ac01993c6a7ab289497b8f1aa74f455c8ac8a251e364f149d3874b22124f548ab874b22121d1c8ad846127c2195c10553e3936a17429f0d1570e9644249e284ef00d21b345128f1b02f6061482f90230b4e4f7c8a28471006615044a98977136a4e2437985d6a7bf28949e68f1aa7af14e424753a7a2ae45649e284ef00d21b345128f1b27ae4e9c0a493c92402451401b8077099a4f8482f9205204600cc16793dea7c311c40a484ef1cda39c42d3815712a6408c4f581190e021bfc10288190cd2456c875829308be11649ecd38100b54e9e9d393d722b2455c9e284ef0d9a289478d9201228a4f6482f80372632028c8118033279e4f7e875866927bb1bfc8fa9388a79f00dc9e753d9a4024514238915909de01a436685a712a627ac37f8669006e43ac9e7c2cf00e94e9e8ab9159278a4f3c88493d7144a3c6c0bd905f030a408c17493d9228a11c49d353d9944a3c6c8ab9159278a4f3c88493d702f6417c0c29023006e) (q (ReplayFast.packedGroup 6 0x522e008909b1f4e0234884948b0afe51d4a29c08505be3c6ca338073099e514aa45d4671f4e0134a44c99122a151d6008909b033a51d482f5467a8ce3e9aa43c03f02fe01daa3acf1b02fe004484d8199034648142dd9154a8cf004484d8f1b0afe00fca3354698baa189c2d0534d8b5e062c9a6546184920dba8acc17f240115fe008909b1f4e15fca30502380ba045c9b1457fa8d245148118f1b28ea13f48a9854109fe455c26784df1f4e01a401984710022426c2bf948722aa14548de85a5136a26e44a991f30d9a4e248ac866905ee4e7c87554879e36133401b8e6d1ce20a6402f80630036049c9c081bf0282051c039842f084e0ce22bfd153204600cc78d80112136417c0c8819d0afd52161508026a907014c426547f806e51faa3ad4751f4d520627e947f830601daa3ec4e90a8228fc4dd91bca8f7206431c85d8a8f30ea43f254758022426ca3a9460a8ef03a402e53d1806e01722bfc5a70afe168c9e854759e3651ce01b9462909b11ec4265471813a512aa37c80d08662192a36c431028928fe0198a3ea8d70b6403c54699f4e3c6c02184f90022426ca33c08d28cd131e8ef84c6a8cf01e4a32c2cb221123b64ff88eca8c70b2c03c5461811a4422a2fc68904a1517602184f923d1516e33491c49e373c6c7d354598c8a17aaa2bc4fb0e2d4c5e137822ea38b1b348e245bf807a11e427b93a1091e19e498b85bf25cd4d8e1449362a8ab049c08b839ea8a7473415553e3a3764f8aa28c51312a55076a0e807091f723ec4df544f824e0dc28dec62d237916fe2df84dca89b028c0a24961891e124433a92e68f0725843c1544b833e51262d68130a88f19442f549a793b6269a78dcf1b0022021c84d4533808e13dc2995445823a4e02a21c01d04a151064a6892b04f950fe39f86ab0e85487601c921ca34306048d0543d814600e4a1dc55d023e0352a1cc6dd059a1dc438b54378ae614daa1ac6cd0e461bfa970c21925c150ce36b8112a863087c330542f85560abc130842f060150ae31585ce94531a048d442db89fe0b6c020807c80230044514942b09fe0b4c03d542d91ee237aa15c12328563e9a112c225017d50ae032910901123c6a508c1ab142150a617982aaa823017c00e9410a84f034c3e680d4a84b157406b54238ca6081aa10c6550be1507e1dc836ea83b4a54243541b8db6506636c87a0a82f034c06a94158f9a0dbaa09c7cb06e95046125824f0d160dc2990c53909064c8406b540fa6ce1e8436d84dca81b16fc1ed8144a5b3011c96c5387a70e0dc206ec5690935035e06e801501ad502e2d985b512c9502636e82cd0555501e27d8713262b20d44169367262a1e82a02c4fb0cfe19cc9b385f10bda20b493947678dae0b5c3b34a29802228a4a01c4ff280300dc9efc2d300f128fe27493de94533e9c78d8a2900220b3451f53ff859a0a649fec77106794fee01d805ca7f313dc34093a081031b7416680809cdf00f473753f7852e016a9fac9fd20bd4fc627d88330e254fbe01e93eb824639ba9efc54109094f761dc87cd06e14f5e3f68657118d4f5646388c52797200443553c98866203443552818cfe4a029e3c89b10754f1626484d50e2d1d9e3b38716a78700dc03c53bb91ee02fa9d8c90f098d4e9e3318716a6a31b5c3b18716a69716b44cb891302614c5e36d86d925cf15442af87a0a5bb07f402e4a3f8ee20a6451f8342a37b16942e84121824246f296bc2f5073d4ae64c18976a53b1a0c12751f98ee21a0c38b506989ee01243468490944b10bc4b248cb843e1e82351c0d106e114ee01e85338ac2123a25ec7c5107512ce19582aa844716bc28c92ca810313dc3b886810e2d00467d38a251e360204900914527aa454c00884bf097a12cc8ab85170a2214548ac915122aa14ec0cc81b720be23449e7910921d6088c01a86690afe408c8fd803f0d4614cc4f7457f8afe0b92351d3ef22b6215c96e45a380820b5403a453b802214548aa851122a2145c8ac8a251e360204900914527aa454c28184bf0966455c46891090d46088c9e790eb006a19a48e886ff204627bc01f8533a3e614ca111c2b30572168a09ac0530526016a040cfa7144a3c6c0c2902302924f548a980110a0612fc25e84b322ae145c288851522b245448aa86e308f602040cc81f503e614ec48891bb258a26d4834914509f247ac26e82b3059616e430a910904464fbc37f915b0e8a4cda040c0110a2e456428a91550a2245445128f1b030a408c0bd905f02924f548a98503097e12cc8ab8081228a04d446591090d464744331866921d6010416782190526093a8e8c03327b9232e37182cb119504d604091450022145c8ac86e30a2a45545128f1b02f6417c0c29023013a05249ea91530a0612f425991570566232c88482b921d601049ad8079079246ac26681350c4246ec4da929c8103004428a91550a22454428b9159144a3c6c28184bf097a12cc8ab91eb05660b2c88482230d461bfc4f591bb010214ea834c5410bae204c40c92d722b539be029805c9cd7215c30d401180223e9a672c11b141b195c9a542e5813a055c098413d873e04de07780f3004d00469e2915709de289478d8a0d2402451401b807505660b3c87580350cd214cc4bf8011124e001c025823304de017a008ca251e362834900914522ae00440cc93c505ca) (ReplayFast.packedGroup 6 0x544098559782d218b4acac5a509de4722ab3c5592acd564e10c82a8ab2312144dd85ceab1f0cbc090820ca1371a0c38a477b8b5e153627d909a8a8f15343bd8546a9670e9ca59558d81ca15b2085c5c70f5e1532081c10b06f6040aac5d52f03914efe3f693beaaef13e42475575aaee55d2a49c1832925562651087e6ab0f0d7c68b55858b5e146430d449580861252ac1c11f0b415606010801701b155fe13b924b0fcd40c681882dcaaef1114abb557d8a5e1522abdc42d2ae155e621581c50716119aabbc443212155d68508447221d55ce32d8254aae30f04233556f8fce272450b556da4820d9aab5c56929f71444a7d5569813a27f2ab3c4f5091955963d487e4aac7184c21c8868aac31f441da80e1129d557e3ab87532225331e347804909290ffe1fc83ff07da34225fbccc719762fcc1ef8bf69977331c1f183e9197554f627584e11e5d071e1a78355038d33261a78cc92a7a330c1f88bf2998f2fd465c83f5198d54f666483eb07d2300a66fcdfb06be38ca664c351069e332465c840317e9334e8778f1299a3334c66f852919a1334e293852b19a53336a9e8ccd19860f7c664553daa7a331c1f58cbaaa7b0f941fb8cb8a3db46ac39f470581ca49a237ec0cf2a7903ae12e91ec81cf03ac073802689731bf425c8704aabb55746cd80911b6d557604480971bd1556e3b486c8aab30bf417f839eaaaf19d4aab554faa9a553aaabc69d286155560488eb2aaa74a5403855518ff2107450a8959079d553e7238dd10116369aaa6d54d0112025c6f2554d9b6602446cc554b9e42024475c5549890e475c11b55478ce64d9aaa2c7df0fb2166aaa1c0f1004d550610c803b04a154fea5894c9041954f63e68372aa773ab40488ed4aa7354dc7898ec301223cbaa9bd537225a022c7ce5537812e54d60448fd0aa670b1c16290d6a1df43bc88782c121c543be15d82b721dd3c1615a8f04aa634d9c418855b0bdd54be21a843125f154b62ad9366aa5717f42b65529809a1444042552781123ed2a92cfab2a4702448865521857e0ae415e8efe8ecb136c26687650e25547e3d59478aa3b2864501551b8fda167aa8cc4db09a6545e3ee87db0e71545602280d2aa27005400980f8aa231b342848952a5cb215c972550f80a6543609193d0aa17169c2ea55098b4a141c4c645f5809a12722f7c5ef099a17d2a3bc3d507b62192079c0f328ed541e40394b0aa0b477c2ec5503806e51aaa80c8450c1953fe27e9472a36f13cc8db8070a9fb05f442054fb809a126aa7cc32d055553de96480bf07d6175aa7ac8230bad0b962d382e4a9e71b7415754f19376175aa77c969137d53b648989bea9d7236403854e9890a26ec2e854e789fe47eaa72c4e10909538e01082aea9c3004c00d85b5030613740a282a500f9537e02e805f01d20a5a497c3ab125d4e362308657271951ae27f946aa9bb01842c684a4a9b70d9c9198106a9b3096c13d54d78d6e093a38ec7a70fc51c5638a84cf0e395356084864123a7241c4ea492f84fa24bc22848058f321e3c13491d29007200c40284dca9a7108c42554d189fa06242f654cf8dc64e7aa66c7ab0fcd532e3fe92a4a993109c4b254c78402119aa62c7f71095530e3d783ad07ee4a3aa60c053094a162c02e54bf913a10dc3999216a97b1ea408292510fc952ee20c844ca9731cbc43454b7882e1132a5ac0e1296702d408254b182720f72386c70d0bc220f2a57c887075e1f9492b844ca95b200443353238b4a4c8aa55c5af0a3a1372a54c04904321a249cd54a78c5214b2a52c807055d528e16a807ca94310e4435549f8c6a1d34296509b8ca2426a2e1c52d0b861beaa4ec17b28cd526e02092f2a933254c4f58700a3d301048f452c3a586186c21c8864a92f24c44a3546da8da4812a4ac17d292716d42f6549189b617b2a47c6471cd5523601f818b00f9522e2a7855b283552262dd948582fe4812a3ac5b50289519e0db8206a8c315ec07c4e6b8a3a39aaa29d1df0b9d50660bc81b724094fd63ec86c0a7bf1c7438b880328314eb614782d706854d2e41986550be2136c38952e988c2083a8abc461068524a649489f4a13720cc2f54fa7813a4d2a78dc66325d101ce051948480233c6c01b80730292004484d94531f4d45563718112a2a71b5c39f51518f9651828a2c4ff00ed44264038964a0bf0ae482f50eb89fe4f7a82fc6cd0dda516a738c4f90a7539b62dc86e709b91bb696289548aff16e426e40739e3615fc01f801121363e9ca3384df09fa454c88488e7121626dc03986ed22aa46f429c811f01aa026c05193f48ddb01cc88488e712f23c6ca3384ff22ae13e48a284cd0996137c2bf86ed20be028c9028145086206f408f8f1b007e39b473880d501a614e44c890eb06d24e049d6839e932300d433484888ddb01cc88488e7136e25e4485857f1f4e51d478d946709f2451423884ff22ae13f48a984df00d200fc2d381310136000408f899101aa454429c85110bae1224376898c80e74424473890b0afe3e9ca3a8f1b28ce13f48a9803f02fe01cc82f85a702660f2408f84cf055e007402e54658432505a884d1091e3615fc7d3803f0022426ca29c08d28ca01d2884c57f1e3600fc884915100a64a42884c01121363e9c2bf9489011a44248aa851528ea0134a295489a8ce3e9ca4585112911)))) (q (q (ReplayFast.packedGroup 6 0x58fe27d871309b617aab0ac5072c0316b44a9509b8ee2426aaf9c5a70b4a41b2af2c5ad033e04caaebc039239546661aa83510289388e318863b233101ce7118de3012e01cc71182cd1b9d01ce7118de300e6388c04b8dceab9701c4aeb8406ab57264c3044a25855e289415553f5899a136c38d4df7803200941254dd78146051a6e5c4c909aa1c6a6e2c7cb06dd365e3ef80f5073d0d163ee93f480e7388c6f18e23012a3714ad180731b2e0d141a3877105324a749ff83431b960bcc17a846108b64a5c6eb81211bee0b0402d874d197e00e41b655a385ee4ffa9c7c513271d538616395a2a9b70e9ca6d51d189de4742007c06b001d32ee27e94e087ff0ffc65d4a118b5a2842a88c4e52a214d2e27d934aa97b0ed4a5e54b5874e52d2a4fc509293d1bc626286f08ddf13143774a418e9629023b3c2d70ecd49061d49240ab531eb4b0a55a58c9e572aaabc7a70fcd54ce15f9532a75b1dc49d654c7876e531a8fcc2d723f1516e275945aa71300cc9c44a0f868e283a94ec2d125391d062158740aa7b00e4ad454dd87525802a66c03b2b55532e20c95f28beb14442fa54a9883e5792a46c7ab2b4951f6276953ca8bb1b94aab5437859252a2386c8b10e1926462758990a8630ea4a6653a5883e532a9cdc5b7286d4d3627e934ca71713c49d25387836e4e2a964c15725914de62759379090d4c0e27e948ca5fb1b74981449589f21252937c6e528611bf61dd86fc9be71f1c95d407380e637ca85ad38704991d9e27d82990ee200ec8fc86830ece093c10b821b09aa0074754c6c30d9253743544ea7830250f274dc4ab0021088e23d82229d1716d40be85f09d0703ec0324e7588520c0272bc6dd0e3138ee14980628c1716943054e238112021c0458e4526e2388a717c62b2a01383e0bc81b52c4a109c104420580724e5408c817914624a5c1024e09807204649d144c3a4de1ce2039c073098536f601d939a869b19242f6434ba16a2372039c0731cae024474d40739d3601cc1a58029069a38247078074869b00c40198e3b28ba3a0a1a5c34b009600dc8e5434b80e601a41a6834b006e47ac03c80751d0613f40a484711d4e23244788dbd1c12383e0c2808f1c5d36f61a683470a8202fa48fc18125f901ce0398e570596130e6de808b1d3501ce159947d05a60b3c73a8ea91c7600dc2618073006200d47048e8309f247bc753848f0a72247c0a49376923f208c2778349068e103425ac9671eb226f44f885d7098a1c0a039d47d05a63aa41678e3b056639d4261803700d20d341a4834b068e12d411a891f124a23247ac804b009a3a2c23d963f10463a9c97b8e2f0882101c0a48161029e382470785b500e558fe49189ef2c7e12e2261c6630cd246a474144b586960d1c23884b509863a0c27c93a10cc608d449189ef0dfe58fe3ab8e9aa8fb02246de545b8572516aa1dc5af28b14ace959852ca60f058ca3e4a3194620174983805e9463014402781211461470601d91c0a37f00ec8df529d80760a4c10c929ca2b751540305113823e50ea852c01b01a93ec68ad8fb1011e02448529371222558f60c89200ac7728644ae56398a321372b1bc4ab23b958d627d85ecac67031401345db8bb61372a2bc6dd28ad58c62d285d4a66711f4999535389fa52340c5803f014616d49a980d50be61f1c1dd82cf06dd51c60a59470ac5f1b8c156562d88e616942868952ac57184c43354198b765062b14c6dd0555589e01e848ea92713f4a49557780861564abb54518b4a51423a0c1f72ae11cee3a084d50e754906b0092412a3d56563149511136a5652b12c0a3027d588e2bd861ca99f0bdca6756218ff2209a412c7ad0ff21bcc41250418f6a0d9264ccc992081587e2ff958cac3b1f34067944eac3709743918240ac331e9cb0bc3b30fc95856200822d06c5584e1da9564ac230ecc3f4560f8e3e212ab06c55d06e1578620f95e0ac1703d40e556098b26034ab03c0e3020958164ac8940a8f31eaca3c56038f620d92b00c7ab06c557fe1db95fd8f8e0dbaafdc0c9031957e6392887f0ffa534aafbc7f9254957d621b8868abe721d4af8c7f70fa551e692b9478abdf25b4af6d2a1109557ae3ba8a2aabd31f9441389d9142d46d68da8234a95f1e94a5755e78c920822af2c7fd0fa5578e1dc87cb048a0dcaaf0c7fd0c061f4aaefc42b08cd577604e80beabb70ef41b855d9877a1f041b755d79eb2237aaeac7cd01a24922ae9c4f300e1263e8f9898eaba30f0c45192b0ab9f017c0799362a52300e494855cd84d20c02ae5c85b037618828dcc1ab13fa46e4a94543b80724deca1d514b8886207444c4f25a2960aec79255c9a2de56deadb911d1f7702447dd55c7830601f28bdc7a122f611fca5555c589b21d0a511ca230289570e02082cf00f1102e221840aab830eec1b655bf87aa0aa2a84c4e32a1156f626782aeab77136401355b9858201c2adbc29922de56dc9f290acab6f023c7dd55b5823e018a9a1c7c12575004e00993428817207420553d3806e4f4a102c1b5040956ce27e947eab63001409855af814e06cc0a055ad87720db2ad5c283042e092aad4c0a1021e0362ad3c68b0cf61e82ad2c3a906cd568e41186cd236d568628484e1147e4acca4f559f876209d24abc349083a255aacec65b0d31566e2b48598a6070b4498155998b4e) (q (ReplayFast.packedGroup 6 0x5cf4bb48f7aaef34dc4a1a5771a6e20b1ca1ac09528695cc61cf970106825cbe216873eae230a649675703853256d2a1ec431039150d60458f6aa783198cbb4411dae6250f4b88943d2e624dc4276802f2e0650d43b5943d2e620a649b884ed005e00e4bb891dd13024f0447180712eea018c02f811d0036052403680111c4a480cb2693810b6a10ac0a05435a87a5cc4a1a9711aeda13b401791dd1302238cb888070a86b50f4b98937109da00bca1a9703aee247744c088e32e0550d6a1e973105324dc4276802f00725dc48ee866912fe25dc4c092cf258a23944c188e300e205240368f710022430c85892032c9a145c02685f5014616d40a094352e5d5dc6a1e937120f550f604a943caed7576406c570185f25dc2aa9c3552e0150f6b98937109da00bca1e808b1ed63d9c79d955323b950f6b98937109da00bcbb584871302022c4718f6b00e205240b881591ee650f47a8576b8cd25daab98d371058a0b1c83a80872e615dde0af8070a5b700ec96d57758fba1f643635773869e0d4c12551e78dc6479abb8c2fb073d5dbe3b582f706795db604380951f095dae0458f66ade30d3cb78532585ee4c92360c7750d815da63ba971aaecf206cbb2c445081d5d8e1a8835305615d860b8815920d55a9e40d96a6aaff0eccabf433988760ce2b62c6692d894a56276938b252a4e22bafc6690dfd4a164a19284aebb1bfc8fa8488aeb714544a9575990325a9a693c5411a4d5ce63668fd52e723d1ababc97d11ee0302baac6910d895d4e00e801700b95d463e5944eae9f0a3c01d92ceae9b014c254526f8cee1a7e34f926e84e309c451f574b8cc65d2610c82c91b795d1e36687470df55d160c3970aae87206c25c57418dfe12fc296537f80724dfab63c11b030e1574b63970aae7f0b2415757398e8e5ce2b9ec7470d9a5ce29bfc18726fd5cee334969f23b9187e2bd81b90c3d5ce640d816b236d5cde3a9852cad4f1d1cb53573582d601c2b99c7d90fb62312b98c2c5058e3dfab97c19901095cb6090820eae570b245155729841e03a410557278d9a1d2438057258d9a1d2437f57238cc61c0aaa9c16b2aa553860b894e0ae431d24296571f8af2146430e571dae321f0c364571b8fda1b22b8cc6c90d8e1974348433b85920ceab8bc6690e055c563f686c6a4e7156c93949ed903227b2b89c85b118912ee158933f09755a1e3a49686a9d7054cb7794eaac6318b4b18571182ca0042b87c11f27f55c363f68657118959760be965ca9eb15042d294f4ae17194c2ae85eeae13046c32981870bde0824aff80d6ae0f05b440c91b6ae0b1b8cb40570380e2594eb298010ae030d3c06c56ff8c9615eca8d46d58daa16ac4a956fd8b02165aa89c57b2a255bee3e18690adf314d42c056f78fda453ab7ac11f0aba1682b4ac7690fda5a52b79c6e705555bc61db839eaab71fb4aad56ef8a265802b76c6490b5e282aa76d6e529da0b92b75d2d309715a6e3a4969aadd306149e756e7947e26ecb72c5a70a82055c2e8531b8cae4c6ab71d1830a595b863ef87db0c3d5b7e15e882309715b768ee86690572208cb4f56db806a14e4a7256d9a6c6048403156d7904605742ea56d58af64b42b69c7f3073d529e28394a6ada305f410356cfa56628fab66d61d06e21f1c2f756cb88521192b64c7d90b3d5b1eafe80d6ad8b13ac24396c3a3ea1c0ab60c44321895afe366850f12a55af6366850f13195aee45d8468ad730af44119498ad6f3d6420756af885a21a22a9c5532d5d5ad6a77840ead6705fc03a517b905620c48bd5505947e15040b1950512f95ac62f5858511795abe052939a8d831fb436056ad84361982b55c5731cd55aa641885eaad4301acb5054598a725162b53c6cd0e015a9602082cf25b551662d7881328b151360bf944cac2b01acb0a49d393ee278c4e956a3857a0042b45c11d2d155a862d39510ad3f25fc96284b89f4f01ac7d3569d87ee4902b4dc6692d0d029e0538026ad3319a45c9524ba4961f929bcc0350cd20ae49bc51338c6e44cab4bc23f2b594eee4be835f013a4eeab4ac8570c962312b49c039021e028406a56918a7205242e8568f85220a0c1cf568d81d20e7ab45c3692a295a26421937cad0f1b349bc56858a0e18c429656838c2e2302b34c03b052259a2987c2bd261d0d860a58360ad030b74155567f937a4b144b554998d9a1d2ca4c567d92d227d2b3dc00d017d4d4e2ae9352ab8f13f4ae3567986be0042b3bc8570c961882b3ac7ed0d89417e238905eace758b4b38c9b52b2d59be14486a50d8d570e27e95c2acdb029c0a3566b830616d42f94929813242da119c0350cd2516c4948232acd30da41255667a58a1c0ab32c06b0b5a4ec4a3855999246002c11952d5ab2e208c96a533d93d627bc8dd8923267a5662b30c1632cc1598e051817f01a959862a091bcacbf060cb2ec5b50285596e328952cac0301acb0056598cd20ae437f5657a6c6018ab2ac42b08c554b62f8952d0bdd594e0b2816b20015946126925f0685593e1458369049959360b281712179375e0cb8dd703255926276802f02b65924b25d1e100e159262d3815b0ba9591e26684db0e313feeb23817102da3feab23d09d02d6400ab22c071252a1212b21ca3f252a4e2ab20c6dd059a1c5a088c0a1022203e2868c6290c6a4342a07c4fb281d) (ReplayFast.packedGroup 6 0x394c75297eb0a8238e4739883f06be34a4685881d07ca3aac2308d12afff367c6f851db807e06148ed57fd89f247fa6edcddb1be202440458e53279a36ea6edd7e51bb55dc61a7835502325dc26edcd9f2a9d36be7408ddb1c82025c6cf8dae9bb7540c6d7808b1bb55fee9b88d98a3b70d3c1aa91daaff300e48ed4e318b760d441aa8e30a673147499c424d85ae0a3c341824cafef05f4bed57f58dae13eca5555538232554abf9c12314195fc60918598afc30d441aa817b027d53ce27c93f382f64dda718c1b7028d38ae43588bc80b3016402b80269c430d441a797e1183538761a9835129e538661a8834f0642385658c83df1661384e38886909bbf0b3c154c391071e0d4c1a882a9055e1b8c1804d9f8dba377a6cccd990132367a6efc35306a2377a687c3f707ca343a6efc2d3055d367e6cc80911b8d366670a8d990116023c6cf8ddf279a38726efcd99011e377c70c4df5898a175a6efcd99011e38540458d9f2fd6384ca818e2b27e63884b1b897f258a19a4272835305865c941398e309b3338543ce87990f1a0d4c3cf83511b8e02546cc9503006e5fac9f98df11b9a377c9e68ddb095637d415997efab7a01e26fac3532d3609cc6fa57ed8cc64e82bf5c2d52ee55fa61af80c0af4f00c4bd357e78cc65c6a9f9c03727e55f961a98351059a53caa2fc353069e517abb9c28d2ee55f8e2cc859d0fda19629f9c35306aa11ec9f957dd8aba5f72bf0cc3b07d630a2befd2011c815f7601c811f2aa55f6e2da91989a9b0d441a797db2fba35341ef8d32afbb0d441a783e507ee3432bedc351069e34546a183eb1ab538566e8808f1c295f6606a83bb01b55f5e27884ed22d54f7e27d93df106a1c52a07c67f281d5f5614782d70d06426c12686c9106a576abdec1692f791fbe46388c30fde216c1cf57d38f961e82be8c99513695f3e8c5862d23215f36a4b8362af6313acbd845378aea14dabe5c81d088a2262aa3c67f2a8d5e7e255811c8927011c2b08492abcb13b4bcf53b18b5a4ec4af2550989c654244cd94a6af9314e49aa4485aeae121229bc0ab0a6d5b361dd96cca5871354322857325855e8ebd188dcaf8b1dccbe257c781564e6ab1fc6892acd522e328883309f658fca458712a93f138ca4f518389ca527c8c19758af8b20cc38a57c394321c72bd2c19f28e216b4bd2567d82c20d7c161881b2cf91a0600a939a891b13dc340848caf83179c389575989de5d62bb3c8192e8d59f6bb3967d09715efe9d882e4af7b208c2ec57bb86be5d9abdcc7c706e95dde0159776af6f13942719174af6b0564adcc02d2b715ece1af8d34af6313cc2728f20ad0b1394b4257af9226272abd6d45500b95eae567822b15b95ea63cb883899bb00c40b097a8996332f4658822b19b95ea61af80b8af4f0d7c11a51b582d60d7c8da80709c0f0a64bb44e059c0e38141cf569b806a5a6abb9c03b2ee55e9648589c30c195e8e8f98488924b23dc49257a18c6e18a477a579f89c213a479553bdab82018a830c15320c13fd6091865727793fb67f6815902e23fd2bcec61711895e6e6e295fd0e295e66ab8805aaf2f09bc0315795801a08d2baac7d90fba1e143c897549c4718dc71157938c724612bc8d79102be05347f85791a08a054c7ff522b8f1e48aa2abc147032902962ab80a501a95e36029921ca73b0a3401d8219273a5d2229bc54f0a6d5e1e230833eaedb5d44125428b8b5e5c7a140c28b05020e7aadfc2f52b7d594605081ca93030a64bc687712e0626049b896510116021ca1c90bd1c4a389cb2182b3067a0bcc17a945500c559469b889812f1a1dc4b8184ed005e1d9c27d808b010e41ecb2896532f0d59461608010a873022c0439000a3830b5cb284981af1a5c0c4c093712f2647049b882b32ca25db41609435002147068e09643012a3dca4c0c2992f1a1dc4b8184ed005e13eca1c8663090e260447193712f265e4403882b3067a0d0c36e82f50e3220ccab88062aecb0d7cbb257939e8e025479d543989f650e2b28c771051e1a0cb28909aaf23057c0b58f6aaf1f022cbc8578daf1a4dc408e978f2f23021c860578f81165e3608e8fd1023a4dc404a8f768aef15dc29b54a5a94a2892bc5c8012f131eec41d578780e223748f984870cc659021a6c5af030e0d32bc2c4ed005e592e0b8964b2f0720749914de1833e3d6a6efcddf1bc21e82bc0c4db0be54e0e331938281bb03742cc577f843a0ac2bb6d76d1ecd5dee40e85d8ae63545cb98577981465dc60bc80d2ae7311541a1568790521e829e2c7712789540628b85ad03565402a22c03900be511403151c19e8e590c7e6411dad0e1dac08e803b053200bc27693712e064704b298011058e01c446e91f3090e198c36487f30fd60dc48e68250ad0f4704b4380872d0e047414c802f09da4dc4b81965300220b1c03888dd23e6121c33188d913064004861974f2e7a42c486285f50eea4e0ab43c02f09da4dc4b81965300220b1c03888dd23e6121c33182991fa65da4b9c51c1ad0e0254bbc97712e064dc4276802f2382198c24389810116238cb9a8f3aa3834ee43b597792ee25c0c08e829926e213b4017808b1e763dbc0b5850500e2236436191c113061a4c025849cad0f0254bb89371005e5dec33196872efb022c7bc577baef25dc4b81829926e200bc0458f3b1ef2))) (q (ReplayFast.packedGroup 6 0x4f447389120a7a33e844bc81a5203a4a4c78b803f2262023c84a818526c3539c03a913f2c6e0b3c87340a58aba061c3299693014a16042cc4e5d885611920d2d81b303e073472e912125ee4804a7991370292416c7d885a72262138cbf4913b1f424d5429c93610bae208c0919483227e4f448939069009611cc0d290e6a6c3397489093550a72607ca79905b013a48047d8814909f200f403c89b911ea0b3c9b090e6afd3607c97b9137226218a42718e5d224253cc82d809d0b4e48040a493550a7217444da91bb13fa3e822bfc0431cc213e428e857ea58f4b1c84a4e5d9f42397484a808f2261508e09194229cbb397489b92f7303539768988e5d22764a4c78b80370a8200ccc0c909502c652dc98389b9095623d489380531f6246fc02e90e701f65fa2c0cce5d227618a49498f17303212aca879126b033397489d85a50a8213a4019981929d13976c0f98191cb9607e84a981da2624b1e0478fa09cbb44c472e981b006e048c1ae92c720b606dc98c581ba5263c5ac0cc16f1f614b1e51f897d23be23dc4bb91bb0a8213a401985a7013a4b1c2eb80bf07d63ec2949d2931f4139762558e5cb02f0b14aff58138ab650eabe4c021028d4eee031805f00a251522bfc4790afe2582730c4cf30253976a41912688db3ec42398fa1011e01340458f17034a44842558037212a169c271815d08da40748ff818509fe01d489f82b32c6e208c4be973b23be14ac2ea446d82ba00d451f85412775069690091eb02920acc7d881a5104660520d2d0952ffa407427c80370b4e138c7308e5d034a5f242eb41a586be0274018806b137a26d44dc892712ce46ec46488f5081a103c1728213035210741d58451034a11b2c0ac2d3227d5f5e4f28a02af6f54743af57678456362ab9fc259061209f2b93c7950f2e16041cd86a8ae4b0ee4afe566184c25982b06c3bd2c195c261a783b9073d4f2e21581fb0391114e21b93ca889f08fcaec437788a60ddc2274d0988020fbc68456ed87b612eab3bc4d309aa204266dd479089531de66d8c770bfa31ea66dc5ff0c06336a688c3e107f60fcc68852079aca481cb3b8d62adcf1d5c3a49110adcb3eb4a9090ef1e0d5afe029803d1cde017c2c386af2e99159627a8564acab059c0af9024a9db13a4a7650278cae409a6b2c8431ac957fe27695fea84313eca104c29875a30a2acac4ef2ecd554e27496e4aa4b1394b92552389ca5c9aa53c4e92dcd51b62ae9708a8bf138ca53543d83e65952868c63721a132ee00f8cba9483145c52050a18c9242829f6c0a328d91ede024945e86cf1edc1b34e05883e38129d1c0392aa514de2de8536a7131384bdb532189ce5f5a972c2192e7d4b260dd96ec8223013c088509b85ae426a95cc4e9271138966cc8e249d2f0e4c74b42258062089293fc4e32b29458601a93209f5b3eb400846258b161892887c047023615849d150a18b5e534284fc11b007e4e8a7d6cfad213e443c9b8808f2141457e2ff8270a2bb12ac0919149aa3628342b4853929f64ae4a72509f81223eb2831c06306ba505c11f80d2a04f117c93f4fab88e65afa78fc51d25c909c600882711e3e022c7d548d1a7424afc26493ec84e33eac0089523059601a400888d10a1200dc04791eb00f201d484f914909be13f427f814902f60614238915d22be418c81396a10a821b342d38271136a149c2e8510d80a646fa876c1231c75234646891610022533ca9248d1a2c20044876981522be50f48a48fab0122023c886909f25ee4574c0b899112ee46ec16588d105ee58bc0bd81850792418c9649026b02f4bdc8ae8541204e06149e9543d802213e47d580912879605600895032a49503e339940eb0271b844b04cd9830a3362c08c6cd0dda4712c07c03d24e160362238fb09beb4e8401e8663091e1c0c29c8df4b017135438958098cfa4b9ac03c051009e1172c02c219294950f6a39910c908350f44205803807a0172c00c81910463ec21aec01506b9478e0b691e327155ffe0448f42a2374e745155053a0a6446c0d58f92afd71ccc21b8864af474694134879d073d54ce00a801b00bd43bea9990eeaee310a421a820cad6359dc9038d95acee36526b2cd65240e59dcb584d6590ee21fc4388d64ae1710d41804d9591163652b3bc89110f659dab58c87710de3582b3bc8871b25598621a8d96ac730cac1df96caabff00bcbd18070ab1313fc9f954b789d25982a51c5b5030217b2a10c8332841525e6e28712a887484c0c38daf2bfe5c2aa12c5bb08f658e29bac053094e1abc02f45658aca0d32987c6cd09de1d2c987517b836e53f276ec6470b5e39ac42b857322f65ac2755c0e112ae5622752c36502ea245c4a44d8b910e5a72614c1d7296d30661b1949704f50d9e1d380b506cd274e3ea865b13a52fde5fb82bb056e43a25fbd105058243621ffcbf707fe30a460c83e1183530a61f983e7185135667528eab1ab221fc6c54eab90fa22546b34ea59122223c43b8d5c9ce73c7476781571db9198636c86609c7300eca2180609c0b1ff41e74df18a3a59da6edc041294534a60c193749a27366473d4393872634a40458d131be136ee1a892fc9b5f061c08d94249a530e4c6dd8d13afca553a685c0392ee10e4e6ed8daf1b325ffc04892f723b61e643c68391071e0e143cf839306a20d3c2b38d9f1c0a) (q (ReplayFast.packedGroup 6 0x423c0488f74ad77165ca99805f028e014c2dd8a129fd716d42f544d384065aea252c7e3145e52a209fd6f11f2258cc215962525c65702066d63308565bc492597b71f220eec0a48feb040611a445d88b9019a589409f814306e2162c00d84d309b61e243e5873f094a1aa435f53e389fe1c4a066c3bb2c3a3e44bdb96f11fd6080c23488bb116a5b9c9f18149019a010403a53e3a7c60eec8a897b71fd6080c23488bb1172607e11f86c8adcf052464c96e7303e0ab497182dcb03f4fc48a884fb0e313fae08f8feaaf2b423485e80911ee55b3671f801101223daa7f5d7b7029258cc21596f11f225704b66803b1fd60524bca813f303e050ac10d10b1e55607e26d905780420ac27f5c077099a050c79ccfeb20ae608479c981f012240cac10cfa901220042c0fcf3902aa024483550579c7e405c0aa90569fd76074c0f80911c7e05bc0ae8feab03f3ce47a081571ea96076008816f02ba3fcac0dce3f02e2057476d581989921334310563387765edcb1956f1af6e0eec214963388c658ccb7840c584c6009c01d95c0815b0eec06280acb02f0fbc5fd581590de317aaddc2f3043a56ec15857b7823e5edabf4c9e50d2d5ede1dd83710f965d24ae0579582925b344a5578182ca056482150619d8a023c77c40cd80ea0334ae04217842e093a7f6c4cb09ae17b24a5c94b1ce63fb40b690609ce7252c739543584b255fa963d435258d5c7e35486c4a28f451c78c816d203d5b9e2679780adab2fe461583ef1895480e9018010ad8b181cac65445852e5112b43c2c92b2559c63ec87db117945d68ba8f491f5945d640e881b22e9492e3ed842d2de109d61d9924b04e958ce3c2811b06e156160648196a513021c9445583811e3ae2764cf2f011e3b0a4a5d58312963b240ae8ed6929705544a5558382d63fb2056c3710f1602b2aafcc2d186621e461b555398ca30bc1f78bfcaa971364a93c0250561544e2e685cb16c5539e165807ca92305a416188231a093e467c893e3823e57027c8c42702460eec23182190592047c7c84bd197a24f8c627860718bd4f8e30185ff18a52f465e98bd10bfa2f729b4c80729914d8604b8010a22354ec766510b9e1e024475f50d7a1ae441eaa580972a4d435e7849117210b022c7c9505189de13cc7914f259e4a0af415f8f18a01f208c0b785411895129e25385809f230eec1b887cb1b79098e066963284bf098c12f4f0792b2381271fc0111f2228a40458f06945352448428e3f1c7a4bdc88590d7220a4804a7997fd02924144807809d1f224d5429c8a290afe09c400884e30b4e27f431493e29453435c88291a90cc65244842950f220e11cc7c894f320a247ac15992f722164444008915d14523eb28aed6a113d6549286bcf9100d2004486b82712922421497b910b0c5200dc8ae93611f5a048ca8791070dd6403c0c2807520c7018c1ae936920c51bae2d2862909d2150451f897712fa47ccb1691df133a173c375945ea6c3524484292f72216562427f905123fe529c807515da922421425593eb220d435e00890d709564d8286bc03721d600dca48908525ee442c008850b21ae266c7d694e7201e00cca8986270c6a3ec4a41915d220d544e51f897d23be13a4a4890852aa614b482896e7270e557aa73d491210a00dc71f8e3d0c9a4d7c0dd81b927a1435ea48908512f228fc80791ff030a13fc03a8fad12f2477416790d6a9235244008547b89de51eaa48c08f1f214f469b193baa72f20649915361a906441a514c08b14523c1a1a6c55d069916f636e82d125fa086438b87190d1619eca52880726661e842de84dca61b1da43f69695277e59bcb6a52c79dd6023c75b5297847e5c9212fc25f004d4a4e3d387e4a47f0b3c9ad84cf00f120264048862a2830a4cada513f8ede5c6a89dc5612b0544de3349816a2634ee47ca42318ede08c2893d795017d331e1af8002926f0984180468fa7723e7a2bcc219059e46a4b79868e85db1a3c66387a10f9a094a14ac93705d9015632285af0af22134b8f958500aa48fa142c12327ca0a541429127037606e46cb96c9052d449e9f281232dc2083494b845500ba544c14b50e7899e524284ac5e3107908de36e82ac846308c4a0d882f0cfe1c52118c7170e3219fc3399686800708dc0018230901f203c5124d0589d64774682897d098a4c32682c0352d8932ae3c387950d212eee682807f19552ece5dd81d903d22eca67ec0e90c26071264bccfd00fe325a78bc4ef1e2d416ebdb87e49cbf397c80ec71f23493e8639297b72a3d398e3928e5f90961d7c236ca05146d06968988fa13036069480e8e63011e4254c0d8e5f2276069480e9419030a416c89b912708da4f3c87351379cbe520c89d5121837206ecb474e5f834a4074c0e90951cbe4e5c8934f178b4a3eacb384e5fa26244fc89092931e2e4b1c72f914108e6069480e91ef22b247ac900913720b605247d8806b24fe605289fd1311cbe45049498f17034a407425593d1226e3e840479095030a4d84a73899b227e1d24a2f53d1834a407494991ef1e2d4b1e9498f17034a40742d28e63a3de44da72fd3d122624b1c4cd898525263c5c28681a5203a397c73197fd25ee47fc7d09121226e1324267804d0956517c24e8745252256d434984c3009e4d8a9b0c979034a407401f9360a7a34a4c78b81a5203a) (ReplayFast.packedGroup 6 0x10e407a88670f2e1602600c42101c225325fec4cf0dce25825e3d63b0fcd1e265e3878897f3423cc11908c97eb023c75a4bf188fa11e426585f10acd2fbe5f78ecb28723cea5f7cbef1d5a023c76a4befa87202547a34beb90224cca5f4c47909961c643484be79faa3b1c04a8f7a97cb10a4197846a97c70ecc3f34be1885a219a5efc42d114611aa5edc03325721504bab4bd99dbe3c8c0ab8ed0978f2f1c70b80971c4d085e01d821697ab00dc03a4bd1852e4eea4e7c71d139e190a5e7c28d25b51e0650e8a1713b6499433787810a892f3677e8f7d010e41ca5e3c093012a392a5e2c0951ed92f0e7de8087215d289e0478eb2842f0a0c10b4825835653b23c4cda31b5202646db47158c4a1962252cef31e56023c75f44a38996136438d446d812a025c0458f6880af0eecbdb8057072a0fbe091846287a304a49d242ef883a0f4211dc603084a57c20d0c3f12c41066e4e7863e827f29fc013410b94ee009a066c4d12b89031649c82ee80af015c08f925e815b1c94a694057827e03143c480cd2c6610ac9258f912c3a0eec02b9151047612940568c2f17aa319c6228c6318aa180cb7e8262815b129411d813f018a1e2406696330856492c7c8961d021602b4aaf87152d9a605462d40adac3a033409f80c50f121294056810b8f4e1ecc62440adac3a3e44bdb924b2c66104421580cd027e03143c4805704765bc41dd915107de129441280ad08d222f4085823f0ede0b72085d61d0216066c23681a117b111b6b0e84a3185611b462544a3834230cc63795e10b8e28e44e881db0c7d06863f18263142a30d495095f0833731c46268c3718e62f745f787d10fc60ecc2e383490ff2096450a8a1f12b225344e8863f03360f4a085d61d0bde2f6c25182590216180c6388c4d186e1f443f183b30b8e0d2450a894d0342069c824410bac3a2f3c5ec8bcd0b8e1f8c2418a1d142e276c932810b0a8a02bc3c095c1044219ba251cbef0c062f0a056d61d1f225edc9259633082210ac066813f018a1e2402b823b2de20eec8a883ef094a2094056845902360694ae08371048e08f411f878b178a128c5134bc586122f8a251c4a30d89289e1848bef04c62faa251c5f717a2160423d84a3004d20966218c5b18ba317c3d987e3142a28749508931257a531462c872718ae1acc5f383b32e7d11b6624846d17c91c566398bdb18ba098c63744a587761f04c1243ef98162f1c6038c17182a304460787b30c0621ccaf88263146a304c4d7961f0b1a303211dc3bb00ae454409f80c50f120334b19842b08225bc492597b71f22587410184d308d221b445c823b07de302c5e38c17182630443d984a517c2585c50a92a12be2181c2c58c0c894b0eec8a88c112c3a302c11f82dd27f2129460443ef87765874208915104760fbc6338c4518c2318c95e96fd26690fbe1dd961d0822454411d87ad07de311c6348c3117ae31b42368be9047e0b749fc8c3f094b120c86b446d8ff20d243e882590766585c50a895925422534af881a707a50fbe1dd841122a208ec23683ef186d11b63d6841106920fbc6388bdd0fa211b45f782590766585c50a894d01ca162c629446d87764544b0e823f05ba4fe4ac290d687df1bcc39292bd146e2814187875c847730d46398c1518ca31ac63787fd0e4a212cbe18a3480af04fc0628789019a58cc21596f124965edc7c88bfd0cc608ecc0f805707de080c26984690e2a21b42368c0318d61bd4252446d88da1be4252d59319a511b66028bff0e4a4af4379846d0eb90fbeb0e96d50f6617bc61683ef0b8e12945e28c0517ea180c13198271801129637c823722690fbe61a8c7317b6098cc138c6e80af3e44b7880cd027e03143c497b724962ff411d981f060a015a131c8790949015e5fe961d1f22033409f80c50f125edc92596f104765b543d9981f2c6610ac2088bc500ae0fbc1318bfb09a60c3c5ff42639806301443786032bf508eeb0e98270476300c5fc8c0517ea30043fc886f1f623c1c51391b1104a4c4a11dc2372b265b9202bd5d907761f041b88a6d17e20c245ef823b00ae098a5fec13f018a1e2406696f12f6e3e44aa98bfcb04f564caec4bfd9c7e0eecc138c11060a2ff2c13d5931b89554e09f80c50f1203347c8955307761f2cc12c11f06e10fbe6198c6f07de3002989d31317f5607e6038c1507de2fc2b7ec7a90f5e31baafdcc03180a3004af89335945e1f8a3c4c1fd2bf5031609f80ad2f6e58743c484fd266a07f46f992bb019211a43c587c12b8200ec328943b288e135cb7e80c5047a01e2c0bc3b304b209eab7ec0532df94cd63c484fd23de4cd2b8fc3b32ac91e26bdb8789024611a2b66c88510e631c23c4c11f0f112f6e62e8bdb0c0631caac2cc4d1882120c6334c2d985a605c62e4789827e0d3cb19839925a25614ae083bb06e21f2c3e08789008201d411f805f00a6556cb8f5335a66a5702ac2c0c9032104feb19842b2f6e3e44b0e813f099e136c0a1814703fa37cc064801508d25704a239585303e54ca09fd63308565bc47c8813f099a415c0a356bb802238fc04c96cc827f58cc21597b71f225aec09f58238c5a18a4845581f847e01e2b5dc0c92b824aec3e5803b0f8207f423496bb11761944ac2981f00f15aee06495c100764aec3e0878b1be658747f5958500f208fcb5d56e7a17e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac416790458996006403c503da07e40f2821c0971ee140fe23c8f6d1db2260281ec46d1ee13fa623c8f6d08f63dbc72c8b389f230b3c7b34e4f88f23db476c8e4e9ea320a441793329e0f109c8f24ed988f23db423d8f6f1cb312ac7b84e5380f23ac2727c11d05963ac237dc97d23be25fc962816f1046175c26286fa9c9b169440c942a9c8f475c0014e438f8e0dc271ec09d0b4e150451f897712fa46ec47b91df29ed38ce31995009c63097439382409c430324ae044a781da129a48ec41d254a06bc48e895e9c1710ac0e44dfba11a3fe49aa8541210d32ee12c830704ed015602a884d0a3232ea284c4e108e21b342844df98a8211c42e889b51372254c8f986cb274e4ae26e8c0111efe4dc404790749b9b18ec31a909c9b8313bc40c96eb272d0a163268284979f0a345e791c700c6092c3e592ba9b570b2cbb74da78ed60a649c28c069b4b0ae471f4d9fa94a1c626b4c3d505ea0ac426d81469a9b228c4324d278ff20bba67fd29f1ed1188e344862299e30f6c9ad4cdf9eee02448604cc981223dda660c2bb26c132e68d4980926a931c667f95f51af931be27193050a5931a62d284ef12d62064315945313e11bbe377903f208e02447a846efa08e3d44634904718e2410c2708471053231bc81e8f5100d2540c01b904b259e19a482284ab2c6e25fc4bb91f3258a267465c82b300f22f5427e81492e065dbc8248fe9209a1bbc2844cb9a08e31bc81e9503209631c48218299006e4b3c82284ab2d3641348e6827298e34f346384cb190465cea639c053252131c676c8f510116411a637cf51208e31a42d191e909fa06442e1c28d2b69142628487490b865442634c08b1db1319e034975a904f4944a8f45e1880602dc41345db8bc2176a631c89b295931861da87a52bd131763d496c5135a1f9262dc3af0f52075ca5a9233251d315e0f080b3110e52bc1bf94bc98ab119caef84270285314e9638010989b1ea429789f6827b10d409e4c49886a5a32623c7b107ee0d8a622c3bd0f8242d4aec4c438a5e02d42a54c3f8b72186a61bc1eb0a4e53523bfc7790efe152261ac0e30211109630384252d8a57c44d98a38986710ec45f96b11f6130c63e095da86e71f041de8372985f03dcaa14c2d845a1ecc1b3866f13b6251a083c0e3020d28b6071852f016a15bc91a8106904f1ebc1b2894911aa26a451685490efe209a615c80924ce1c6260bc0fb00c5304e4119522980f301c028804f2db1301e02e805f05120482514c50b0a123b124cbc6cd0a2e265a1a9c79d06a60d4460382cb1451301e3ce8c071b665fec3ce4c1186be34f2375c4ab0dd530263ce8ae595ca301e9b88d991c4a021c6f24b1d90ae4cda572d7fb279a36ca566c8452f491e763ce8c071c651e76aa782210f3a1e346cf8e531c7a2b3472086910cd22b946cc8e4695cb3904110878d0f3e0d3c97b91db1c9a37ec2b38cdf1a4d2b3671e8d9f1ca6088402c87990f1a0d3c27c8e471b324bdc8ff8e4d107e337c4118d3d0a52348a45bcd652d6235a202cc8b700b20acc15449f5808248fa45bd7e500b222dc159835306a228a245bc8b71d2e27d402c4a29ab7a51ca4fac9f5058a0b1c71a49f59b4a0b0c6d548b780b20accbb94059916e01644fa8db3059622dc4fa8db3006e0d4c1a897ee93eb22dc6f28059010e4dc471248b79b324dc402c42638c5a182a02cca290f1a0e441c7879f069e098c02c8e9d1c8e0c046f2954f05d2023471292f71d1e1ae414991a91c6e39ec8ed8dff0ace1504b3c8cf086ab1c3c4378b4880b328a413183930dd21ddc35c88b713ea553c1c8838f06021e34057879f1b324bdc2b3835306a20d5415884d900b2283245bcd992a9e476c45b8dfa93eb46a4aa7426384c64f9460448b781223702410c0971b551ede1a783552ff1098e1318dfb1c8e36648ed954e84c71d145148e4707261ba471f8e590f321e343cf834f015e098c4108e4d107e208c0b78c2519be1edc7208567201d20861c986cd1b324bdcbed8e0b02aa0e4c374834f1b4e286c0158663236e204c664954105b9098e05787451452391c1c986e90eee38fc72c86cd09ca36643c6838506a60d441a7814913ea393432a97f7031230447058da7143600ac33191b7216a204c4108e3319be33346588cb9159a229c45b94eb198a098c66049f5815e0e4c3748d990f321e341a785c1104620fca9189eb13ea238c9c58da702f6382cb508b1d15ca0b3c66f4c118292391c1c986cd0dd236641a78187031237ec6d382dd1436198caa04c0f92e228643f44c0d812636ca605cdb301263892604cd991807300c7124a298ed628a4603c29327ca36647128e47180702346f24a298ed21d8c3b5874518064ee45148c071d4202446fc4c079d2e1e643c68c091b9a37946cc92f7106e37ac40c838f070a0d441a784651bb2110c68c8d4706be0fa46038dc098133a5c3cc878d0122023471b8e2525ee20dc7478819070a0d4c1a8834f25f25b2c00884431a32351c1af83e91bfe301e0c28e2094533a5c3cc878d070a0d4c1a881a51ba2390c7198e4700d2142c0268d9909ca4bdc41b8e4d103218d460384c525f20b7c51496cb1a9a302404288e7136e25e42ea963702925f7a604cd9903325f8470581ab0c9a393a603c4730e0227acb1689531c9e169c7188e0a98071dacaa748678c2e) (q (ReplayFast.packedGroup 6 0xebc0f38d2502ea35ac2c88d7307bb16442c18bbd1ada0df6071927a82eb31046bf8d5303ba039c0f38d250f560ebc76c89491352245c4a08959016e22c43a282b31f6232ec40185c12b7a55f46598d6d066638fc223843f02ea04a41be870d1a920f7464f8c5b0b162ef2386c77f079d0df63fa8807079e35220f3c70f11621d1440982b30c4e0ebc5af87c7258220e43868d490fea1e9c2098bc7079d039e0ee8d531afe039c6c081e718820f8c1fa8d491a4a201c3e38cd70bba35ac3d4837d1afa22c4923437d87c6352414e8d0107ea349494b8cb3060e10541d788912c2e2874510893112e60df42288d7383c22ef266bc0e71b020f8c6a4829d1a020fd4692929719660c1c20a8807075e091c11e8d772526550c50e81e112620df45de41e79afe354c0ee80e71b02178c12381e71be634941ef8d49053a201ca838d01193e105411e8d77197635f418681d92a8532ee4589258847b1c449b541e79afe354c0ee80e71b022ef40f38d4907be349494b806283cf039c6c085e3048e0a7440395071a02327c11e8d25252e079c659424790da224441e870f1af908f60738d812a3e075c20a83af143e28844698973296a11446b5830d097a22c46be40e7875e221c1fe83f707ca31046928d4901ce2ef40f38cb307725a5c11f80d106de35ac3c396132962287c64f88d3048d079e1d781e71aee1f2c124915106ea0e2c1c380d11ad6584c51089730479091e07081d72471079e1d79619144225cc0f3838b070e08f6a768415060e11440e681d7193e04e40e041e7ac3228844b98a1d12620ebc14e8d01082a0c1c65d84510442075c1b78c9f0f0e52c2073c34f16be0eec0648e2122a25a5c1108247047a35dc65980e72c32287449894d9302e35e4680842f269507766bf8d53075e0774692963b143a24c4afd967919ae079c1be8d8107fa0f946208d4901925a5c7108cb3044232eca76437d87760ebc6f992972bfa3104659822107c654420f3d67919ae077469295fb077635fcb1d8a2112e628744988d531ae6224c1d7968d1be64a5c6208cb32bfa079c110844d06fa09eab46cd7f1aa635cc44996c4acf357ec6bf81dd1a4a58ec51089731aa635cc44996792d1a5b164608fb0ad63104c90d568dacf237cc62081e72d1959e61fd83f91b0237cc62055fbabf632cc6b98d53177a07b46bf963b144225cc50f88d311260ebc18d845106fe0422afdcd731aa62ef40f68d7f03ba3494b1d8a2112e6287c4698893077259e411f8cd72bf65a3618a8376abf70ebc1fd95fb1b02327c3e380e124720dc2b3cc1dd1a4a0ee41b787cd0b4146ce8d98108ac77354c6b988932c670ebc3f441dd9afe35cc6a988932a3e354c6b98a2112e635fc0ee88932c6607bc1bb56339afe0ebc0ee8a2112e6224c0f7844d082a104c6808d49053a0c5466b41dd91260ebc1f983f507ee0f7c66b8c411b02352414e95071a02327c0ee951f144225ccaf456218bce482aafdc3fb1b020f841fc8d492a0e3102af8c7b506c557a6185841508a1418e01c9062a64f0efc1988464933f07f499348039aee1f0c4098cd71afa1c2c5af862711621c3496083df1a911c3641c870d1f5a200c25c8503258a00444cf84e50a59576e1df833108c5571620a844aab7b34946bf95bd1afe34941158a0eab7b5d9c6c0822b07660fd41ef83f31882352466b829d1a0232ec49a8a212c3221b444988911ae635f42f19258ab0b586450e893104fd557e214832708c5554e1bc837d08a2495cb0c5543875e114492b9292aa2332eca7bcd4929db0a7468054d58e46586cbeb875ea8a757dc0ba891712bd50ae3eb8383136615c20bbc17502a605da929c3b524a52476095891ca4a7494c3f35423a6c64f629d3c3a72c054e1605b80b3149d4a0e9418153270a3bb29cbc7b5045630629c2c14b1dbd4d6e3ea935a8337066c3f2535b84ba300293dc7ab24f5318644285cb18c14946a189251020904360868056a6971f74134839ea66b1ce4134873ea62713dc34687169d9f058c0b48ecea60b13dc24752db882a09641d59440a59f1b5c3b18738a57b18e4bbd529f85660aaa932c6bd0b3d492e3ef96c8a47f169c0ae82c32dd61752624c261189148d633196eaa467046c2b08a0ca15f50843b790ae9eab02247ad415382d600440a9816b01163d528edc1230ca6508c107842b180d46c60b580971c7d42beaa3934aa08730c42d04f5d82da054c835808b1eb940fe9c895669f230e2c1c381c89db302dc1b24e5981d210e48d64e53878a0f1c2cf4e4f9cb23ddc26580191db240fc7278e529db3132c00c8f6920863ac403c8f911ed23b6472c8f771b8e11e47b6802523ba25fc962945b1ef242d48578462a16b109c21492f8a15f371c00c801f25594136231932724b9412e26c80252093109c81ec4290561396623c8f6d08f63dbc72c84791eda40f47588f71130211b281ec2d32089371e7b88dc71ed2132c00c903f28c63ac26e3c4791eda3fa48248ed9207a3d9c01a84e10636025c7588dc91b8e3dac15a84431ef655241fb904b1eee1d5cb9d504b899611f41698230a09311e47b6903d1ece3fa43348f7720921dbc3b88f7b1ed2110c7b55049a07a3d9c23c8f6d0cd23ddc3318ed91fd213642658dc91b8e1c5c3898f511ed63dec2218f6913020b6475850478032007c02f503da07a) (ReplayFast.packedGroup 6 0x11fc23e91ab245e4884a3b85f70ec64ac4b9287c5061a2c645d18b6911262e14a1880c70c2228545518b7524325632186c4d708f2224444a830d16362e1c88290d9018e55441af93b720215f8626c802505624dac2688af12fc22c1c8d594770ec62c0439e88910d6a2c0abf0c87f10f62c0435e8b02a42f10e490b57dfa6d65f2444388752ac62eaabedd36b16922d1c43788851696558c59f57d789b2132c35e86bb0e255ede578832116015ea603f8f92aecf55448828447212d55462218445210d2f7e73f84d9004a2f7c1df97b6a563136426584d10ec61cf435787128947136426587190d72128a5fbc4d909961af435d871697bf5ea45ef8e7f26d60e1c1e183b7158a11a45fb8ac310ee223c5648abd0c9a52b25fbc4cb08f200643878aab1bee2fda5efce7f26d62b1c5ef87632ece2b14437888515922af421688652ac620345458ab125620edc55783eb2aa250c2bb3ce7f0786412a5efcac70032007c561888310e222245628ac9157a0f0cbb38bdeaf9b2b0c1df8b44af93221c4468b86af8729844438a52a47b201c91e57b7ad965dec23257a99cfe412e8258464aef7109c15851f1871247c2bb9c01f12095dbe563887515915d9e101805aaeb70e4c73d57578fb620049994c478746311ab82d63924da0332b7ec0911e85402e05a900a97ef01e45fb8f191e120ad478056f196b62d744378b5eadd730a457856cdad9a2b1ab6cc6bb04955b565808b0311062c12b64d6c9173d5b36559888715895b265ce88871685590659c8b5b110e2d7273fc77126d6136426b847909a259041c683990fb21f6c73e95171d0a1d345d38ba3108a21e443d8e7f170a2d1497881fb08cd5b1626b84cb0b2616542f556b3ac2e2e945d1888716895a36b468b871712220c5c256418ee2136426596412d630b3438c455789ae008c0f88556ad1b5a345d2888f17515a3644488851745590618183530ee21364265802508fa0b341579641100e4a02b3cd633174e21ec5d1566d9626220459056558c722cfab19d63310fe22445d5563bac7621fc4458bacac772e9c43a8ba4ac672d2c43b8b46ac2f585c5a48883168d585e448888b1751581e4488b86ac0b5814441888b150a08045a35605950e2ea41008891169157ee00c801f00b9189626b84d10c4a1882adeca81093229eaa88c2650d514dae9b5927117ce5442acfc7c704a12f9e5f3957d8116023c77d5511a6d649c479990c5010e2f9a9b5c4cb003201e4165936b24e243140d2808d1fa9542e00c946b08d154165918a7525460fa494b8b0aa8fb2c2c1f58b22a6d751f49b554f7936e542aa76d4cd15a60f9c58554cd87c20f7c56754b594a60f8452554b3a9662b442008b34a9670f9c1f58ae6a8fb49c4a31c0990122393a9d3d281105a1c629cdc00d045d4dae0d284cb0032518a938c019003e49c29a5c0891fa94b063d487e2a54f055495351e1a3c2175a953c4e9006638f2951ca7516460fc45a4528780725aca942d47d2f62572293dd21b2c0a4e9a93cc7530e9a44f2923c16b2b711e2e3c597a8a3a7474c08151b3af920aba82bc03b27d53fee29c943a9ebb18d4bbd4ed987120dc4a664ecf836659b2731cf5d250e40b2620c4e92a092ef66208bbd02ca05a40b08ed69b0313a4a7892b89aff49cc9cd4d798662018a6bbd057028935ce2779355235214e433196eb0bad35b617f97049ad71b743894d53807a4eea6a4d2a32bbd349638788ab1079340650c87e498930f146244cd790021eec44d88388847108c1878e62897b179c25e4cbb87621ec411397cd2b3d32ce1d49292993f0efc19b92a698b73b640e9928498af0cbcb654c419ff62ef4765816f1de530ce403883e98532c144438b0285230a4401d8063238e0eec1254bbd977a59547678f1c977b3fec77540a7809e029a4ecc7a90fcd152e07084171299148629781070a42152a481c1eb0211200e19a84688eff10a4195846a8bc31bd47d643dd874e02c43d8840324f1091e481893129b1079e4d589070205077680a8187225106860ed807f1ee105d607194b281cf07746bf8d53075e039c0ba81a11a4a0f746c085e303ce091c6be951f144225cc19089a52b8a53da1eec1a11a4a039c6bf8d531026221c3bf8d4918660f7414e85e08eff221ca8f8a1512b25ac2386ca192a3d17861858d0087bb0ebc1ee8971143250c20f3c5e3197506860ba80e703ba35fc6a983af0342079c6c087a5110e1f9450f8a2111a625cc2f08cb32d2e03245de81e9236517861d781e71b02221c18d83dd9c7e57141948d00834305d40738d7f1aa60ebc6be8c3311224a5c6f98cb3177a0c746078c290896327c20995071a9105d607381dd1afe354c0ba8d8107ba349444387a5075e1f9444387a518820ebc50b8a2113b225cc3868bbd0b2235ac2e681a11a920a742f0470d910e0ebc5108973143e234c0f08c5706ee35ac2c18d6d2c0e02bcb4b831b19650f766bf81dd01ce31040ba83dd1b011786680830b2b890f766a98887075e0f746b585cd0bc10f7644387a52a3e0ebc50b894306ca02c42c88bbc82eb310407381dd1afe354c0ba8d7d0e1a0f746b5470d91220ebc3d487e5142e28844a189731db2349494b8cb3063a10fe0f1837687bb22441d78591177a07841ee8d25252e32ccb19831d144225cc1bb41759882039c0ee8d7f1aa6))) (q (ReplayFast.packedGroup 6 0x17ac06c9175174a2c7c5c48a6316da466e29580b52055451e3ed84d7004a007c26880230c3a03e4911839f052e466a143d4cf2ba10436bcc9045061a4dac23c801900460a1c9929177302e451c1db810d282e533c2325147a6d60c348228479264a45dc14397990032008c06980db304a0f043e288391002451a992c2872f324114186936b0032008c5c2982701a6036cc1285930f8a20e44009324b04f411414380af2f32073400c8023076e0434a0b820714be0884215846506060a3c56182791266234c0815325974e476e43c8ba2a28f4114c0b914708c90a1e26b8287061a132c41e85ed0f8a20e43cc878f2f3200648ed514789a24c9217cc4d1208a605c1e1932508c90a1ebcc9045061a4dac26b84cb08f2009400c801f2d1a17c43ec83c3186201dc8a3982722ee4664ad79817073e119414382f92335451e23c8a83174a2c64201914697e3135c3df8bf0b04f135c26584790be22f64543888914f960969b580190046034c06d82030b265a32bccc4d9004a609415584690032007c19584292f3160962348331208d608e03f8fa2ab3f009400c87c32b3d607e012936cb02f1364268972f88525cba8bbd1770ea61d1c8b85177a2de1d348bb58158de62b72c04c4cb003201dabfdc42905555fe6571888315c1411682297f7af1211a2bf7c7330eed5e2619b9046aadf132c00c880300f14116ab7904507860cd4825556f89b20094ab79045004a0f0c26c96cb05554116bc484d9004a55bcbc490452fc311e486b57c989b200941555789866a0c34bc4883d08f2006497990d6af130cd4186936b09b2132c01280190eee5e24a03842d24da1ccc92d97c900ee05ecbebd1ab05615f2626c847f004a006423e82dd20620ac4bd5c68724415e2623c84cb0032080403b90d6aee71ccc158576f8c2648babadc4d9004a0aba941cbd90ca64a0ab3cc0190046034c2c880daac2f0cd4ab7c32f0555398e5c986f917492f667318bd8a8ef07f402d5407a80e51dc5c7886f171151de43c88851759501e5d48bab10e62e1a9dbc0e107b94b3e3e28566a29b2dac5b4887716dd1cc654a886716790c4e1898ad286f311fc23d8731234909fe095905c84f309fc1bc827884535eac11382291629447e5a4936b2d662d143568889168639fe59f8e418932162459e430d861a38561379046988b48841574c3f96b21adcb204c2d95822eb44408b889583223443a8b8e949322344498ba88cd75f245d488931711128e00c977286ab1654030430d9cfe1ba49b5847909a20c341aa84a30cd61f643dd8c2d1492163c2c2975b26661c14400966d187e2b045efcbdf15792b0623c84d10d7a1ad49678ac1229a4414138874f108a2e9a524cc2d280e292455b86bd0d6a2da45a68b67112a12645b1858916c130b63dd87d9004a0d3c99995d910021a0c6168c4515921c3c43f8ac2985b113c5fb4a498fb2501c3dd847909a2292435e86b517ee0a74616933310024b3c70a914d220a1d3c5d38b591736220424c8b850b122dd270ac4790886445c88f874d1c2930b672084431ccd2b061ef9407164a2cbc24c8b28949311e400c8023155e2f7c55e85951492036405a8ac1088640425efc89511022b0ca5f8ac8958311e480f49d787be02d480f466b86aa0c3423f847b13ae19aca5f87370d7d19ae4eb84a306aa0c345ef8e7f0dd24dac23f847b2c662b043b1870f234a19ac5628b9515c62e745d5865b11022d6c5c3940709322ddc2c5858314c22dac6168b1b1c3b0a4cb92466b875e21ec5cc8ba10f4e196cab7866a958313642658717276e2e8a4ebc4a306aa2f7c9b587092cf20d54374847908fa1f6c400975b2501128e1aa830d17be4dac26c84cb08fa2acc2518bf713ae1f6ca5f88010e2e387494049d7968e1ba4b198b4b168a21e438486b3167e2d0459c8b430f4e196c33589d71392278450b8ac0a2d30ed4aab4ac18f4e1f9c1bc83b52b3a294c24c858b1679128e5ef8ab306aa4dac23c84d108f61c3c5a284a32c662d2c35a887d16724b3c5a18b3f0e4216248b484991679128e5ef835515664a5c585871116821ed418686e908fe11e423d87db0e6e20045a1865b0cd6272450b9431168e1eecbad933286ab0c345ef86e926d62b0425197d72d661d8c35c86b32c825b24a3b8b4706aa2d045a497db2bea1eb432d8885152a17dc3358b3f13ae184490c8b3d093203942b85477a6d62f7c56097d72c2e128ca3b93b72b1b2eac43a8ba8a8ef39fc1868ac104c24dac5ef97d72d661d8c21b8300a80f11e423d91150886450a560c30d17be1ba49b5847f08f62acc56396cd2ede222c446873715862af456087630d6e558cafa8ab5157e2a2c2fb86110f5a196c55c866b093203944eb92190ae10c365ef830d15664dac26c80252ec60aac15894070e1e1c1456188911589501e9b58ac72ede222c8d58ac30ec651da382c7d909b2132c23f84d1100e4c54bc4430d89b211fc01284d12ec60ac418687d90d7a1aecbeb9407100e5e22186c4d9004a0ac4155921517be4dac23f847d061a2d1c1aa91ab245e4884a3b85f70ec64ac45a297250f8a223c5858b3b167e0ea40638611152a1c1459e4355968e58cc5a5835516890c365ef97e109b20094155936b061a58cc9db8bab174621d43878ba8a76f221c43d8bad0e1e2e9a186c4d9004a0ac490a8e7f26d6) (q (ReplayFast.packedGroup 6 0xbe4086936b08f61eb440d88150df22b4c40b8b470fa221bc4428b4b167e177c59d89dd156643d41d98af104b243a4732866504562c2c7108a530fce285450b8c01189a1cc24eec3330a8e0c4417c830d08f2441416e81891f46023484b4817821a0c3423c86712b924dac40d8547102e1af4559481788f2277487446718a8e0c4417c810d061a4dac23c847b168a19c45a496b30de6459c87b88171566277611595d91615205e0868e7f26d519c62f18dc7167d151e08688171682088418885c105f20c349b584790a8e2d243d686712b92206c37c8ad313ba2d1c4428b3f0bbe2cec734823f15661e045f14e6996820884012801916160944a6e86b3128e2d0c4ed8e418cb619ba4eec5470ce2205c18884d70996009400c89dd0bd61efcb0686bd04a1277623c847b26d604342a38b49061a19c4ae4881b22861ac45a18e41167119c6086881716822d243d682210622170417c936b168a5acc44486f3167e16242ef8b3d167614bc33889dd135215122a3c8170622170417c810d061a4dac2f185e7167e2cec2a38b451b8f21f44478b4b19ae2d1a4d3c7812861151e0868b410f660884186936b0a8e2d1c43c8b4b0f022004a1888390f8e2c2a2a3cb410f66088401280190d7a1ac41288b431862196c057866f134e151a40bc31105f20434186936b102e178c3e18839167e20045a5887d10f22d1435b8b46902f04349b58019003e205cb5986bb2d8a018240bc10d16920c349b5847f08f211f423d95c91036205c8a18e690d0e2ce435c86b70d562acc5a38b4310de22141d9825b09322d2c59f8b3d2442219c2c594db16450c46188810d1b8e41145a44e7f8d7a1ad45a28b431672222473f54db952a3aac529431188f24dac18691750621292623c847b22ce20648b243558032007c1aa4311a08a0c4452482f8a64b4dac5d4887b175a0434b5984d9004a4942524d36b175221ec5d6810d2d6613640128a4924a343cc15552238f961a42879c4d9004a5fac40682ae94934dac5d4887b175a0434b5990f306662924614c4370e6624da524d36b021a5acc879833314922e2423c8c29244607d4553830b2f51488e199936b08f255441859104a1e74dac5d4887b175a29245c4810d2d660c348798a6303fe43d46148d13154e466e21c914781d2184c0e450f586525fba879c0fb2051310eb598e21188640a600c801f00b5310e7108a63099611e4b4b833305ba47fc0f49551212d0c4617c90450622091caec824726d611e400c802308f62c7c62186bd0d6a2e945cf8b5d112a2e242ca858f0b12298cbb58b6d16f2402e05a84992051310e58f830d12562e5c3da8479158e08ac8798c4326d6135c23c84d10b2a2e242c6862b0c7243d483b81f10c39310e23c847d14c6310c2c287bf0ace2de405780e329b5310e53184790032008c5b6976b201524ae23f84792335091e9b58019003e091c35d86b7174a2254290c3551711091e110802500322e5c1238b1f04a21ed42908b890b1e2db42ca8a6306ce25244d4858918862de2290d36b062f225435e8ba4848f08849b5823f18624d0c56380af01a2298c1d58b6d0f660c5c5c4889503da2e943588b9f048e040a18bca630b1214845bc4311a08a0c3423c802500322b9c8a38311172e093c35e828f174a0c5c37a911c86230884573936b08fe11f435d86ad0f7a1adc5638b9f2c762e941d5831104b61f54910889504ee2cd45c4892b0692104c2ca8589129a298c0718b78a28f0c3423f84792bb2451c8cdc7bd0d21451e8228b9715ce11e458f83f3045a43a2822c30d107937de23f84790d221aec6fb502f8b2a008c00c858f13af035461842f993ae0be26e3c30d26d611e48ba4d1383b201fc6e349d7821a29d49b584d708f2008c81789d7150a224c43d889114fa2a2454187db297e031c400805914de0504534933323561f1c5398a7107be608a4ebc10d14ea40bc186936b13ae29f44408cd71511275e0868a75205e1eec3ec84790032008c2ee859501aa29e452286531a264ccc618880714e2275c539502fa6d6135c26585f1150e17cc443858f15090be6186936b08f220f48ba8a86821b5e6408682010996006403b97e12f320434100802309ae07ec0a082f92356136401282b12f320434100802309ae07ec0a082f9235613640128327055d0be6bcc810d061a0be4329883c85f35e6408682010046135c0fd81410996006403b8203208a0c349b5847905f245d45d28a87175a252c43b80d50b1e2ea217cc2010996006403b84d909ae11e426885f30b1e0a1c8bb873f05ee435a143cba3174e21bc5d2410da08a4dac0869147050e466c17c902f170a2e9c2f388731749466e8a38287208a0c349b58479107a45d45d28b8910fa2eb2817d799021a07cc26b84d1228e0a1c31081fd208a11e40c38c3105f22e145518a5f16d22c645d380b50c0640ba17cd147050e0c349b5847905f245da8a3d0452f3204340fe81f3039a0c349b5968d107a061c2f3925f2446466c5c38b1314b22a748a38b62a33711e44478b1b14c2466c5b552239546297c5d18b691632451e07083a9016a4942143c4cb09a24114bcc810d03e60c349b584d708f2335c14391772d5e2e9430e91750b0a17aa143d7992ba20c0c1a9830d19ae0f0c21684cb208a04340fe81f326d6135c23c801900460a1caec91470b0a) (ReplayFast.packedGroup 6 0x52426b84790046151406381412356151c13f8b09016e2c9a13fc3e304fd151e54880b7153115165b780b716410be61238149021a4dac23c801900462d1c17c90450bba2dac2a28b1b01b60fd405b901e8a8b4dac123810d168e0be42ee8b6b061a11e497d8b3307c615142a38a610166407a2a3c7c7289d15160a48019004603541dd87c705f2052426b84cb08f2008c0a28b3307c60dbc82e812b154a0c5e0fc9767212e376c0a68f18862301dc5ec42f98292135c26584790032008c4d58b870fb62004600805926661f143e385ed01b62dac58d85c9016e40b2123c10d061a4dac26c84cb08f2009417c83110a8e0c5c12385450df2178c2f389ab0fb620043988b8718020164a5f93332b3e0a3c3324731a6d60c3408682f90622151c18b82470a8a1be42f189ab1002179c11085c1075e224c4488b8516c61ea492287310f021f9a37cc22108f2009400c96b30cd657242ef86f92d9a09441d586ab2d92096c3da888716da2c7c3d4957f0886283a3dacb1b16d62ea43d7881b18311be6b5986b90d665b2437c89df1392235450b87b51636311c5d447b5910e50c458f46f98df2221c5b68b970cb61ea433746f9972a2ea43d68e408ccb5d9ca4a97d68a8b411c186847926d6091c17c83110a8e1f3cae48317048a08fc9928887172a1be45714247862e009400c8545048e1adc12882f9062e007c9a193fa848f151c18882f9061a4dac12385e319ae0d8e4d1889510fe2e3a123c545062e08842a382f926d6009400c866506c6094412386ad11162e6c58c8ac304b60e8c1fb87b1183119969b585472c760c5c18882f909b211fc23c847d0f8230c4910818725ca5d9a2a2c54726d6136423f802508fa09bc35e86652c76151422787c1188915169b586bd0a8e09bc33286bb062e088418885c105f20d8c123888b111a2c645c28b930f6a311c2ef858912922da45ba89a90a5e15121b1c02500325b641294317862e576418b854706220be4086830d26d613640128363110e21ec3e796b3188649445d647cf8f9e4daa1b1c3170a8e0c4417c830d26d60d8c3e7c5e30f8e493c4d54363a6d60c340868547062e0c4417c8e21205211e4b5995c9175209bcad689a7030e1be4bb3833315c50c5e2a3831105f20434186936b08fe11e423e892b0cc60c5c1b196b30cd657242ef87cf1cca2ea458d958d0df2206c9108ae321d208acb668e6989b200947344e65862e24ac331836305f20c449b585470cd6177c3e7810d2d660c3423f847d110e21ec58f8bad24422cd41ef8e649cd30ccc61482b09ccb11e4874822b045a2b1c7328ae686c70c5c2a3831105f24dac2f183631b8f3004b038b84980322544498ba286c74dac2a3831705f20c442f185e712560c3423c8c0111262c6c6e3822b045a0d8c5718e6586660b740c497669b8f26ac265847921d211141ef9077166652548d54c0180b24dac4d587db10024ccc3d194bf16262e1c57c8c01157a08ac1839434980352fc57c80590fb6200499987a3061a1acc5c0825d1801313621982b098031acc5c083a30fce285450b89e1128609048ce871f18022b6a4d5c9ab171e21ec5c349ab912622045d54363957a224c56243178a8e0c4417c830d26d60c5c2f1836319ae199435e8abd11022b22332c30d19ae0be418885e30a8e4dac26c847909a219944d186b50e7245da4d1cba711022e12332cac3112a2af21b1c3170f760be418885e31256151c186936b06c61e6441c43638f761f6423c933319ae201cb36822b21d20f7c595835591022cda18bc92b0a8e04349b58355163e0e8c3da8317158e08ac33286b1173e096c32d866f13be235449a8363088609da332c47908f62b1c115866308fe58ec5d286c3063a1cdc1a090d8862f1ed42a383a30622170417c936b08fe11f418b85df16da1af4b1d858916f214bc2a289ab11aa1facb62922114c62cd41ef928e862f4dac18b8b8886ab24ac2a3830d26d611e444686652b92206c1aa89a316250d561378354934711e411590e88ccb24ac3d6854726d6223444583110b820be43328b19170a16242ef8b7516d214bc2a289ab11aa530c2ca8a5e8ccb24ac3d6854726d6223418885c105f20c3423c95c9102a1af45578abd068e177c2c48ab715721f5c2978545134626ac46b88d50cca311a4eec5952bf524ae2a3831105f20434186936b08f20064011847b0ce238544d3892b172e2c5455f888b111a2e4c5be86b30bbe16245c8859516ca2d545b98a5b01b2402a4d3d6b32d9a1ae45cb8887172919c623f84790bc619c4b7d873196fa224c5ca467192562df44408cd71731151e086830d26d611fc23c85470ce21a44655892b0f861f2c5a38b492d662c2c43786b9075250c45a58ab3143a5fac498973f15e119c62a383110b820be4086830d26d62d0433887311692178c2f38b3f16761ecc4d38ab30d661af45a18b4710f22d2ca5f8af113ba09745859431142a1e044f0822d04822b4c38f8c0186661dda4d3c10d1682043417c83110e622d242f38b3b0f66178c59f85470b822774585822b1802269c5a34c0188f2151c086873116920be418885e3167e2774585822b21d219c418684d9004a1eec41c8807164653b4158832905ba43640c49077013243c24eec10d061a4dac3e395d910722d1c400881790f22d2a398c30d08f219c4ae485470622)))) (q (q (ReplayFast.packedGroup 6 0x25744808104819f05249b5888d07ba19ac0a782f908765acc05783fd110e091c55281d30a42105c067858716360c445bb83470746580c59987d701ca25044a1880d245e253448c896f2fd617dc0d8844905c25baa290c1d3015e0ff45b591ab0b9a2ccc209812b28a50f761ee85930b2a1ed45a943dd815e05249b5847f003211f4011942701aa163c2c28c2d0e6229649328b7124421ac41d681e1157a1f5c0718b2b1702096c08283490826470a188c0af07fa052400c80231636034c1d19603128225646938aa5048f10e40fc8cfc821b10e4b1540b7816e0434290814926d619ac0a782f9110e10ec03e847b0622091c32985912f222984b2081e109564002188c3110b062c6c2c88b7714c2078407183dc8a4305249b583fd110e135c26585f316d61734812410d816e14840a48815021a132c40b8b4d0b9a4ddc76b4817a6d6222c00c801f0f02017a3dac07d26d61cc45b186b709062df23c0c07d0d761af42a3cb9309062da2290c0b7029204341fe936b111611ec29095130b9a056c5b48b6f0d620be42c48b67169a3fc424c8b608a43052440a9024816f02dc61885208a8b1af4251452182924dac443843b00fa19ac0a782f902a6091c1888b6b01665f0ca2787cb172a0dbe2419640862311e423e830d8f9a159a123c14926d619ac21d84d7099611e400c847b0be6194c2c88a612c82078403b9262816f05249b5888d048e04340e38595162602dc5b14247910e10ec3358b1b016202dcbe1859116d5071e9c28b0f0162295a086c58f17e101f69b58479061a0434123814900fa071c290836f0a8e205433295c906222eb440c902d0b1e1512188c07d26d6071c2a387812c761adc23c824702920dbc40a852110ea106458f8b9707460fd43da8a6303c202c482089491286245c4b78311089204a4bff81728f6b01f49b581c70a8e04342ca86648f03091c0a4807d0a8e0dbc40a8521021a0c349b5847916922c2cae48819205a02c405b8a530b262cea332cc2d16962d244398b3e8b930d8c5a5887d1689151e03e87bb06de091c0a4830d09ae132c23c8019004620e4403814500ee151c0a98f1902aa3b7a2a3d01f1fde0564768436f8a4201f412381490032008c1b74521861a148441e807d0f82091c0a484d7099600640118c312c1a03542ca85ec8a4301f40e3824702924dac26b84cb0a8e148456087b50b9114869b581c70a8e01f4b1d86bd0032007c5d688810a41172618684790f02151e0e3810d26d62d2c5a488730a8e2cfa1b7d60901b5071e08681c706de2d2403e824702920c349b58479102a45d20e3c07d048e0524186936b09ae132c23c80190f762004bab8837069e0e3c02c8e8118c6071c32283531bfa17b43aa8593102d0dbe03e824702920c3426b84cb08f20dbc2c985f30f02091c0a480190cca008c03e836f0b26036c26584d70be611e458f8b6d016e40b42e48b8905f20c421b7c36f048e052403e8815061a11e43c0c7812b91205e58c80b114bd205626b84cb0be21ed62c785f28f03091c1fe84791e910dbe12381490cca006401180d308f2298c58f80b106dd199603e936b0032007c2a387310d7a1ac403082470292135c26585f100fa0c349b5847908f6164c2c6866516f22db45ae8b89173e12642e491648e631cc45d2889517111cc6445888d170919964468a4916e22d4c24c8b808a8f01f41238149205d0dbe1fa901e84ff26ac988407d848e0524086936b00fa09fc5a38b4910de22145a58b3f05f246ac1238149021a09fc9b5807d16922d1c4428b3f10de2d2c17c830d08f25accae48819102a206c26c802506de2a54bb997da86df2c8c0a484d7099611e409582ef20ce257c2f9891702ee073c18bc59114a509fe123814926d601f4335814f05f246ac123814926d601f4335814f05f20434b5984790032007c13f95630ed65d9c0fc805c84ff11e418b8887166609fc552431788f22cd413f8aa685f3135c01181452ede05020a7d58d110e21ec5d6407d848e0524186936b09ae11e401182f90a8e0d3c3e392fb028a5d5c0a7807d13564a0c0a4980880fb0d3c3e39757048e0524086830d26d6132c00c8b4b10f22cfc18b807d252e2acc41e8375076617042ee822104922cec5a089d90f521e0218bc10d26d60d3c3e39757169621e459f8023048e052426b830d25f6051423c9282829f0c3497d8247021a4dac41e834f0f8e5d5c011814909ae051400c831716962c8c43c8b3f0bba035459f8149099647ec23c836f02325e04776814f1dbd0dbe23c905d1e3204ac0a68a9503f2425a18bc34f0f8e5d5c011814909ae05142658479003221ec4d58b370bba0f8c06a83bb20ba09fc1b783171551151e12381490032008c2a380db0aba091c0a480190046036c3e2810d061a4dac41b9679100226ac40b8b3e8a8f04341868547161620f49b5830d021a091c3988149099611e400c8665169621e459f85dd167602dc80f86531ffa059403b8ed08e6311e402c8e81168a1be63aa83528ccb20043ed814909ae132c23c802326661f1459d85ed016e031c80f814107d246ac5914547a6d611fc23c847d112621ec44885470f8a159c2ee89ab170a1f6c400805924e5151e2a39044862311e40a484cb00320c422a3c24702924dac26b84cb08f217b42a3901f088a0fd41f18ffd16422c24324922e8a8f) (q (ReplayFast.packedGroup 6 0x2e7c2c28ac707ba1b122c2d36b029e210c170828700fa1ae45cb84832de114860a78ba9163e1eac9b5884305c20a1c3598379158e2c1412c830924990f760a78ba90f562f8c50e893104b60ea405b8b4926d6210c1708287280e132c00c94d9249a0884113830315ce1c2c16e929b00ed0b8643b88711751053e421936b029e0b842c2858f0cca0f743358b1f00fa16242ca8b7916ba298c24183a7172e1ab42908b9e87bb163c1a783dc8cd74dac43882e10b0a163c332807d163216242ca8b7516b2297c2a383a70d5a14845cd466596da21c45b445858b0a21c44398b848b0b2e9443e8b8885c31adc1708b9700fa006400f8b5d0906134c5b642e18d6e4dac43982e116fa16542a5c019003e0c72290c49914590b869b588730032007c17089dd16c6134e2c9831d8d7a0182170d36b10e601640a783c3108601f429c848316a61ac435e8b57156a0f7458682e10b122d3a170c22b074a096c9b5887300fa120c5a9831d126a0b8413b8a550606134a1eec7d909b2135c00c80230b2a1f049998811084e531c4eb431d93d238c462b8af285c30e9c03e848311aa241cad4817515aa0734401414f908602dc03e936b16921994438858f168a2cec086c6b7168204162418b38816f01f49b5843b016e210c43a8665029e58ec2c786b716ba2db42418b96816f02dc5d6936b020a19ac21d8ba9075e04345cb9641175201f49b5848316da555c50a8a2113c248641709563154e51bc59a831d0b062de218ec7d101ca255c183d36b08fe11ec12b86a92d92097424c96eb0ae217dcafa42e1ad661c7c399872f2dd65b2412e8240821b10ec082810d208d07b6b59825b04b25b241bc96ea821b4dac35c96b2820b02dc5d6936b08fe11f408286bb0f7a1ab435b8ac724422e7c3988ba507560c7412d8b350faa16242ca834908262de453180e32881041605b807d26d62e5c082810d0e61041605b8b9700fa04145c4810d96ba120c2c78b6c820b02dc5d686b1173e2e5c03e847f08fa1af45638b5d09062db42c987bf14c648840f68b3504b61f5420983490b26298c1d6858516f2038c8e18c34818b1efc17040b7a6d611fc23d888d016e0314082810d14fa30b439887372fd61adc5c08787101a2df435e8b2b157a0f941d5825b16a61ed49cb8b1305c30ef4351410d820a02dc062807d0b1e043417083790622162421b87332fd6558c43487f5101a17dc2ca86bd060e06c420b8521156e2d9c52b8b6107ba2c9a290c483157e2e4452d8b73165a0f761d5825b01c612641a4942a860f2ad45a68b5514aa2d3c5928b570756096c3d780e30fae14bc1a484132ae50b86086936b111601f409fc54716b104369b5888b087611fc23e86bb0f7a1ab42ca86b72c762da45618a5f1736162491083ab0faa096c5ba8b310a5e038c1a48413070626cc2b78499187d041605b80c526d6222c03e810505c2163c1ee810d2c761adc188410da6d6222c03e84d909a21624bb79563021a1fd42ca813f0d5a1adc39e413f8e3e04fc5ac8ab5169a2d545a78b250e5e1ebc297834913a62d5a09fc5470e5e0c1c2418afb157e2e4452d8b73027e2cb2183caf5156e2d9c52b8b61164e04fe18387d501c604fa1eec6bd0f022d62188cb5f1732120c5b742e1a6d6223423d8c2d0e622be44338b710d7a4dac3988abd0756096418386b10d6e2e045be8b53093256744f4893504f9041605b80c526d62234082873115f22a7435e8abd060e4dac3988c2d08fe11f43588b8116a61f543da85930f7e296491080e1165604fe1a492da820b02dc08280c526d6222c23f847d2c762c04551858f0b1210545b48b750fae04fc5c986bb0f7a2b0c2ca9221075609641838a5f1662075c1a483e50a96489209fd36b111601f42418b58820b02dc062807d004a006400f8023020a29dc35b813f0906163c53c4105816e0314082801f003206bc02f843b00fa1aec2c781b11a262bec2418af483632a7c2418a98835f10ec5798d13152d041600f8019019f07fc02e40c996ae1acc55a40c5a6d6221c21d8a852d6619ac0a780cf154a105c0648b33101a48bc21997eb0bee184443296eb16ee1c7c39780e52d9209744b28129020a07340d7891b06160312082c43b1a250326067936b0876221c26c802507921fe41f281052f8606c41d583a32d9a2c6c0649697055d06c69b583110cd60d2421d814f03622a9420b96b305c210dcafa861116ee03941ee8ae306520f3c4ae894f04ae0c021eed36b029e10ecb5982b321e50b8633581ff154a10ec17043118cd607fc552814f08765acc39982e19a265baa082c34908764dac443866b029e06c40678aa5082e5acc1d680e1020a253c0f0c1d30e5e1cccb64825d2dd5074e12b936b2d6611fc23d86a92d92097412d96eb2d9a10dc196830083634dacb59847f08f61f543eb96c916ee1cbc3548611072a21a2082d36b110e033c55283e5082e257490d40cfa6d6053c335843b2d66221c23d843903ea5f7cbb7861310ce52e43998b3316ee5b246c196eb19f60d241f2825d019e29841d680e3129e2574afb81290385033e9b5866b2336053a05bd36b111a221c21d8019004605241fe80b7015e0f74b59866b029e0be40678a6101aa46ac1d681e116660d242098105154a10e4bef85830c2652e43998b772d92360cb7580e304ba48b2082c0e11a4e) (ReplayFast.packedGroup 6 0x2d1c3d2936b110a2cfc07c82f904f6070c54a427b88fa11fc03080b71696079c91080c5168e1e949b58885167e03e453a819903a205da0f6c47d08fe018405b8b4b03ce48840628b470f4a4dac4428b3f01f229d423d88670b162a540bb81cf14a5079e05b80c526d601f43e687cb16760dbc5a040f9a6d6590405b81e101f22cea0f0c47908fa03442ef830c81f302dc5a3936b2d660d3c0308b4b0fb601f423f847d09062d043e586b926664884b668b2317c6287449880f92576294a07cd36b2d661ae4b6681ed016e2d1c1d987d108f23aac13d8a9504425f6c3b18caa818b02dc03e936b01f203145a28889167e163c2c4859516762cf45298b39090614bc0718b410d761ab488f8ab3168615bc1d8825b1362279c498869b0e9e09f2062c07d0d6e03140e9c1051681071e2418b3a81f302dc9b5902f167e22245a280b7019f006400f814f063902ce05b936b019e03e40598b3f111215145a2414f8d6e2d0403e8593020b041459d40b3816e03e40678589167a02cc00f92910b1e2cec0ff8a530a5e1ebc0e6936b038e2c2c1d38175016a23fc0a78943103a4a3a0e3c01f03fe071a059c0f9016e033c2c78b3b0f5e162459e81cd14ea17342ca8a75167614bc52980b3029f079c2a440f9819e018426b84cb029e163c10085f301f1071e9fd837281f30804011801904060354265807709ae07ec0a087d9003e252c544842d2ba2162418180f906a64fda0a7c0cf00c2135c23e84d108f6053c1cb838f085a10ac2138585171e2cdc55486210f8216045908b7b07d6457a0a7c14f019e0f0c232414f829e4dac03097890212115406783c30032007c01181c71a9a21a40e995bb2455074e26b84d10372588a0e3c4d9303e0c9ca93814fa6d60184bc4810909ae009400c801f004646ac917946f036e4db40a0833128ed04265d38889171d03ae4a58a6c819f4dac06780eb06060d4c0a7888308aa0064bc482870fb628c2075c0cf26d602dcb5980eb0ed65f6a075c0b7029e4dac4428b3f038e294c0f08b2306920ed40308b4b019e0c0c3e881cd152a038420e80eb03a610740708349076a1f441c188d3021103aeb59871f0e661cbcb7596c900fe03aa0f0c061016e07845a541c7a6d6053c44280b7167e01845a581cd03f207fc17c91ab02ed033e9b5814f110a018405b81c716962cfc06781e18c9a48ba067d36b029e221405b81c7167e01845a596b30fa2073423d8b230692033cbed886703f21ccc3978b3d14a65bacb6480e3076a106c12e93e10705033e05b81c726d6053c4428b3f039a006400f80cf02ed04261da810882ef008c26b8147016e2a5459187f926d6221459f8a7525460bbc095895d12be245c0bb85cd16760c5c20e834900c202dc5a5936b2d660784ab041c7a6d6053c44281c7052a0f74a03968d085a552c39982e1a3e20c0214ac06109ae008c351829503f608040a091ab15110a563e8936b280e5a345898a7d101a51bc1a383a903fa07ccbf5872f14b22a74b828af91702038455e807f084209741848294838f4dac0a7888500c205240e384270d460df4a038b1308060b821bec7d103f6080c335829d04061a8c3e881fb0cd64dac44181cd06fa1014554437d8406052400c80230d46034c265807726d60df4bfc8b1914be01bc0589110880b2bac5328405076a038433246a3884e496a332ca65164202c4332466b8292008c26b814109b20094155842724b6119499391ab07422b245908aa914ca2c1c12c8309068e038403f84210529071e9b5814f110a071c59583dd840657ea1bec42d0406006400f87330602098402d41c78046052426b814526d6053c44284d9004a0fc4158842924b6071ca038b1305c30b849ac41c787e205249b5814f110607340308479003211f401181fb0406034c1be866b0256349c1ee895d12be297c5278945122e5fac1d4960302ee1e1c0e385c10acd19ae0fd8aa30e661934b5743dd87e21fe423c847d0256349c070895f123a245c2fb81772d5e2f842e085cd0e661e1c2b38b6886fb0fc45908aa914ca02c420e927a85c30ea40e6847b03ee219c52c837d16e1053e03080b7168e2eac216814f076e4dc4232414f816e2d1c9b58b1b0f62053c1708a853012100c1ee8a85163601845d580b7168e07349b5968d304a07ec10182f9154a29848d5894b074e02c459985c102563a921eecb1b004a006419a833715c62b14125806f044e3bfa170c303040207f4b468a61066a0cbc19b8ae316062b1420082591975053e9b580b7168e01845d58b1b0cd65a3400c801f029e49b402d414f816e2d1c0308bab085a4d5a030c0b726d6210c0a7940705c20a1c030886f168e0f7458d97f70cd707340fd820304022a9453093b71509199691b960287bb053c05b936b00c221bc5a3884305c20a1ca0384d9004a0edc1ee8be51e0e0ac21eec3b726d621bc26c84d7004a008c0e681fb04060804552814114c22a1407083dd1666109cb0b846487bb1fdc1f882ef025624744af8607122e2ddc0bb85cd0b062daa030c66516da02dc5a483dd076e4dac0a7884305c20a1c02c940700fa5bc42418b970f961614a6380610406119a030c019003e008c06a95e300c11996421936b029e1484a03458589b2135c1cc842717d50f760a7936b1086501c1ee8b6d0a43006400f859100b90f760a78b1f0a42))) (q (ReplayFast.packedGroup 6 0x2a742c58a468fdf10544368b7716f22dcc3d283af0fca285451089e112e638c42288b7b03de22945b844b3816e1da443686bd0f5a19bc5bb8b7915ee1e941d78261060210bc3f2841109662ca23f3d25708a10e0605b876f0d721acc3d68b4116862ce41c087e7093219bc59e47e788f211ec88a87b58cd244923d8cf9309563e5a34ac0b708fa11ec07a85810c965a0a2b8c4790032007c23d8e792b9d0e0635c8b410d662d0c32d8b390d7a2d1c05b876910da1eb43378b3d09321c7450a89e124321a5434c82e304ae0e045788571080a0c0421a8b4b0c0e2a52337c7df016e1af43598059003211f400f84d100ba0a243f384a681db0a4c05b86bd08f61acc02c87ad003211f400f866f16862ce43d8805d05121ed424c8b3d0fbe03b42c087e7a8aa162c42d88c08f6b3e0c04890f88cdf1ed414980b70ed21dbc43686bd0f5a006400f866f16b61ec41858b0304c21014180829d11822eac208843516661fdc552805d07ca0f3c4ad858b14662ddc30394ca8f6311e423d90dd21b612ac86c466f8d7a1cc41d787e5144225cc50e89db142a25646c586b90d66006400f87b10f822bb457e8afb15e6196c337848315ea1bf402e47c18032007c130840506020a74208843500ba1f043f3921b0fae2cda3f3c3fd07ca388453947d7889a38140ec8a928f832c8458487bd87ca38123dac293016e1da443686b90d7a11fc35980590f5a136426b847d173e2d745d48b970cb60ebc3d387e5142a2874510895913b625cc337848316da1ec45828261080a0c0414e8bad10220e6459a87a11c0a1f341ef8b1e8f630c2caf490dd011e3df2199c33309b20094a7c40b7816e02c45a447af816201845d647ad8532411a259ca2107ca25cc2254331866212ca3bfc52920b51cde39b8ae7302a2b8239bce630dee1bd45cb473388c24f5a398c47f08f21e8c3d687a50d222e52397c72f249a0384552472fa49a2e1c5308aa503b648a2385c32715f11b560748e0a8d630fdc1f28b088d3707a407192288ccb1bcc8c9410f821e015a309cef310463baa308d53d03910dbe2d8836e868f00c41a3431782de0c5a2c2c42d0b09172631385c88bbf1ef46fb45cd8eb249e21e2c3c51cb115b62778e4c8a9755341a945498f9a58322a2c3fb1a110a5643f8294890b016470c4229805608a211dc873047511563d48be2884313ac828428b8c8a0a2a20ec03f2cc5106e45a90948163204c0584405865a30a2201c01721d50f76b9987ee876301ac9d843a589ca5d021c1c02b29d50df62d2927e86e71dc4bea436f8f2e4b0a1a4c03309090d1e16091b4866f13a4a74431d80565c1a18bc4ef29e90c3627792d4860f13ac82f42efaeea4c7214ac7451b290a1e3ee97a284f713c48f1424789de5ef2119c2c9273908a6163973c840b144c36a41ed89de27b20f3c4eb2cb1073e23996bc821b0ae411940c59a160812059c1fb154d02c6058936b018a0434a0380b32af602c4059936b018a0434b4694070032007c64f805a821b031405880b300c24dac00c801f021a073c21681e7255a11aa0f3c0c503ce385414c8ac483cf043405880b326d6018406281cf085a02dc3d2888303ce0c0c233847f08f65f34926825904b65b5439b8b9a83cf02c40598468839f2eac4418ba6821b031405880b300c201f402c9047077e0cdc64f86b30efe11ac5d58ba1160e10ac21385850fa21e9412e8aa9166e1ae418887cd16420ea4755859114c904261148abf155e08b455540c593ba02c41e180b326d6018408680c50211043605883c301661adc030807d0a96164c18880c5885a119a058c061016e01f49b5847f08fa2d2c0628b0b0162043459f8889168a1adc358814f16822d0c52983a7039e120c59d87bf24421af45918ab307d6096c9cb41cf816e2ce2086c0b1016e03145858b39016e03942c48b3d0b1e2cec03e848316821aec88f8ab30b2a0e945168a5281cb163c59d810d00f902c605b80c516161ec41a3806116964dac23e847b2d662d1c44283a9167e03949178b2307d602c459e88670b02162c54a8583072e294c59d886929724a3c39996c912824d6cb7540b1a6d602dc0308b4b018a2c2c3d896b3168e0ea44428b3f01ca48bc59183eb0ff202c40e797db048e1ccc09496eb08362f1c95241cf816202dc5a3936b018a2c2c3d896b30752221459f964100fa2a542c88b3b09062d0435596c90932281c07cc9ad0fcd02c69b580b7016601845a580c516162d1c4428b3f01ca48bc59183eb2c8201f452980f9167602c432c417783561bba058cb0b08f6177c2ae8a7501623a6c81040f98ad214e42ce40e5816e4dac5a38885167e031458587b100c22d2c2fb86110c262cf454a80f914a6590405b8b47068e0ea40bb8b2301ca26cc50f943081cb02dc5a380e50fa24dacb598061169615c424c8b431d561cbc183417781ca02dc5a387d126d65acc0308b4b08fe11f4406922128de5fac38f872f2dd65b24210825d12a20e0c4f389b3048215b45a087c9167503e605b806116964dac5a38885167e184459e8613152a03942fb80c516160ea42c892691675031603080b716961f6c9b5847f08fa0d3c0628b470f4a221459f80f914ea079c99992210fea2c8c95181ed167a09ec2fb8613152a05dc17780e5039e257452989af0b2215b459d427b816e01845a580b3018a) (q (ReplayFast.packedGroup 6 0x645808b930b9a01fc55197632b9d173623c8fb51fa219a41498f848b8f17342e38b848b9b14a42958b528ae315c49e4954a8b9702340448ef08ae302dc058843510a61eb41df85708b8f149c5ac4571803e136426b80250032008c158896508c606dc96e81408967132c00c8571225e3f4c046808900fe430c79884b3154515c626584790032149c2b88f9f1f7a026404b8e4f1d8a01dc979817b23fe3ebc7ed8f63254e3d322b8c4cb00320244047807f0116424c55184b31e2914be3d684cb00320c3c2588b810e4644bc7cf808b011e01fc78a9093153a12ce0f9807689630c3c26b84cb0a5644bc7cb872300fe2a84a1e85f11502172c894446b88fe11eca88443580c204ac3ed83530032007c811412baf6e0c2c1878b44816f01843d68ba5160a04ac05b846b096202dc5828ba5061e13642688657118e1ad439e8435173d12c62958657171111ae5a48061174a0c3c3d68d13154e11ac84584af8a522d72235c1e903de298c8a38b8882572c140308ba5061e1eb41df812b11522e242958f9700fe2a9c23187ad09ae132c00c81f31c7e2a1c03b85f11e1a05c4894412b877e2c140308ba5061e13443d684d909964dac235812b17521ad435d873d173e1c4c2e684358e4644ba095d36b160a2e9418788430fc21f44b468201040607ecb0282f9154e19ac03f8b3502563d4a212cb3f15f2344c54e4405875255b4a8f43fda9662b3a1f8c47d08f603d42c043ef975617f45c34381876a0eb45a3423f885e4bf211dc3ef00b907e62658019133e01da0d0c72729a5039e1308e74819303240f481eb167d032652981ef14b1018607380c90162229c45d87690ede018421383bf0d721acc3d6893703f202c43b7801f034207de8df82dc8343109c23180b1099611e400c847d00ee47fc979817b03fa53243c38567141903260738061084e1ae435e86b30f5a2e7c5d48b97019221b43b488a7175a1c7450a89e11c6224dc58240c98702039a030d75b01921da405880611cd22eb2064d75b01ce0efc35c86bd0d6601641fe886d1176229c0d080c9173e2ea45cb8b3517121c7450a89e1254238c4a5495e1160a17f4553966116f1032635e86b901ce0efcbad83fd1176229c0d0876f10da1eb420281cd01922c945968b331656149c38e89cf142a172c9508a73047650f454940c988b20efc45d87f704de08fc0648b5b16aa2d4c0fb8a97126e08ec5798a3513ca38c20fbc0250032007c011943d03ee042c52a83f118c108fe11f8e3f0022024423c847b1f4612ac7d2423f8032007c1f883eb25ba132c00c807714e208fc16e440581ce0efc3d684d9004a40f423141a1975a2eac5af8b3717322e3c29384052bb610ac2148aa903422c1a202c86d039a273c00885cb0b8e0fac5448b6f2baa2c821fec0e701620e06030926d175907e600c84cb00f2136423c8025003e435ca9c91bf253e2b5456e8adf15d62b2c56d86690e4e149c88040e78f5a02dc3b480e709b20094a1740ed8ff2104c1f283ce81cf0ff40768381052602dc3b4886d0d7a1eb423e847b0616039c1d183af075a2c6c5d48b0314c21bf41308405060215c43128b6b17560e5c5528581084a2dda073c3fd01da0e041858293016e1da43b7886d0d721af43d681f901ce25c450c84350e621f945818261080a0c042178bab0f7a2cca0fcc0b710da1ae435e895d143207e421acba925262e5a0fcc95b1466257450c8293016e1da43b7886d0d7a1eb439887e51606098420283010ae22eac2088aa50fee1f4c337860716ed039e1fe80ed07020c2c14980b70ed221b435e87ad01ce2ea458184050ae210d45d540e787fa03b41c0830b016e1da443686b90f5a039c5cb8b050f4e09842028301085e15c43f28bad08222cd45538a150cde1ff49508b790c0e1f4a073c7ad052603b41c083fd0616039c05b87690ede21b435c86bd0d661cc43f28a1d131612cc34a857115fa2bec57b852f0932210c4608019003e11ec02e84af096207e433489288ae30984b85452f8ede016423d8afd15f62c1c57b88a50872126457c85710a4e19a48be44b3816e21b414986bd0ede1cc43f28a1f13a2285495087ad01da0e041fe830b01ce1da4259852f080a22945478af9082e07642938641295e17dc1f293c915dd14be5838aa90f82105c0ec83f7089912ce1fe80ed07020c2c14980b70ed221b43d694cb086a2a3c303866f15ed10d620c8261060210bc3e083f70fad039e05b87690ede21b435e8b5d16b62bcc39883af04c21014180842f0fca039c2088435164a285451083e512b225cc3eb43fd81da0e0414980b70ed21dbc43686b90d7a09bc3d6847907fa03245ae8b5b16aa1f5439883af0cb61f9450a8a2112e612cc0f781d903d22d4c54b8a55114a16442c5869501ce2d340478b4f0fee14bc6e788d68b17445c334912c89670ebc40695e9082224dc57943fd8f5a006400f847b07fa3e54891808f00ba048c84443fd81da0e0414980b70ed21dbc43686bd0d661eb423c87b109662e7c5ce8731075e1f9450a8a2112b225cc1fe8afd04c20c0421787c1134a2cba1fecb9d075e2e7c05b886d00fe5714af48aa107fa0fdc0f486952b7a2c5c7108a5c896711e43d687b1093202dc43686b90d7a12cc20a87ef00fe1a54552858b101b0ebc228897114321f943d287a7172d162e0f781d903d2) (ReplayFast.packedGroup 6 0x2d8c5b7887916d612c635e9046884711e423e85e70acd089e03088b309b200940bc818724b25292084c26f004a0064125847f08f204243e186910e122c641138ae084f30d9c4a3893104f1080e92f88b50032008ca6391e504060352198c47f08f61fd4403842316662c0c20f8e5e83f307e4823886d09b2009419883bf2095118e00f9394870b0e143018a8a83f3411c030936b11660efc14c84b10fba11acc0b84630032007c02e8c0703f2553a258d36b0962116403088a109a2136445987390532009449b82ab0532116403088a109a213644598739126e22d445785390996009415888072992525411e86be896301849b588a109a213644598739053200941448e752f925decaed44379ea210d6aae8dd51b52022c72543858bee17f41f88ab88493092425942419676078c53c423b94ae07a459d406180c2411a0fdccab10d506860458f7c81db1d2478a40eb805e507205bc31f061e2ab2059cb03168e344c55240b181622b0c18d8b4481630c7c1908ab280c31eb426c84d100c202cc13080b70162068411d8385044203b40758243048207ec35a88a30e7239d2120c2410de62c641f583fd853a2cc2120cb1507d60a7459641fb816221b421a86f3172a490458a40eb816603b421483bf070a088411d81a1016e02c443680610f5a132c00c80790e6e1aec1fe88bd048202c426b80230962118c37b8201040607ec32a9515028203aa1fec737044211fc23e843709621bdcbd583fc89632b842008b18886f02c4436824184821bdc21acb1924822e8a120cacf24822b8a076c385044208ec0d080b7016221b403080ed0e6e1aec12086f7168a2c64b4e8ba2848302c44368acf15c6090492040ed8476068405b80b300c21eb414e80ec870b0e1411d81a10dd202dc059826100c21eb426c847f0032007c21a82dd0e6e2fa435d87850536017421b84290242118a21bc47f09b21ba416e873717d21e1405888bf096210dc09044b18dd20b7462982412a420b0c5e644358032132c03c80b303421eb414e823b016e018400f80ed077e10a425840ed816221b42978e3f00221d5c04c8b4516322cc41d18413276a03b21c2c23b03421ba405b80610f5a11fc23c83510f1a0d4c348873705ba0e1429780111c6a399c3ab9698870b0e3c1c2801f096108ee03081a1047610d2259c47f08f2488a21ac4d908fe1cdc12287cb17d108ee00f92912d2d06863d680b700c2136426581a10e261aec11d80b3016222fc4638719086a00648758437016212cc428893689670a7405884b30a5e38fc0088099012e195c77544b388fe11f41a797d284832b4c1fb8ace83433eb474b823b034202dc05987ad04820a7425995d90a5f1ac4a3e44b3803e02cc1308061016e02c411d8435003222fc21b97ac89635434231423b81661eb41df84290032007c11d44af9f5a43bc7828cd28343132c03084d90342090c38c801900f21eb4a9c44358fb21f6c45f41a180c2136426587130f5a06843d682418996006403c953883430b3ca9c40b7816601845d281a106422d2421484d109b202dca8b82610f5a006400f805d03f2553c00c801f2f59068605b8061174a1eb426c84cb08f2007c26881a10e721abc5ae8713172e14a42c591bf21b906861a9806109a2136405b95170166006400f8437204502de3d680b308fe11ec8d28b9f00c22e9405b8721175a10dc49b40b780c22e943d680b716ba14a489740b780c22e9405982610f5a0c8473a8b488167018426c84d1016e1cfc23587af10da02cc35d81a1174a2c145cf8b97061e12bca6a41a189b2018426580b30d761c4c1e384d1016e1cfc23587ad048204ac0d08ba717422c1c3038b988343018405b84d109b21cfc23580b3078e1aec120812b09961c4c3d7886d0f5a1fdc21a84b117362e4c12e87270342196cbf48a3489631eb403084d109b202dc39f846b01661aec2658713078e090409584350e4a44f4379912f0a522d5221acb0115fa2bec39085848483136426587130f5e134439f87ad1172090421a8b0115f22bf457d87210a56199221ac7ad0a5e2e6c5c287270965090626884d90e7e2e9c5c784b1160d02ce05b87af00c2134426c873f08d61eb426588bf117a10d438980b304822e9c5d08b0717320c3c303c7230b090906436824116022bf457d86570e421bcc7f2913d011a434a120c7f704822e6c5c8830f0e4a1616379913c8483097439381a1146a27942c28241172516160d08a3513ca1c9c187961b1f3e01fc54f842303f615c6047909281671ebc43684d109b21cfc5d28b05173e2e5c5d6830f0e4253547cf808f00fe02cc849443580c2134426c80b70e7e11ac3d688bd0ae22e945828435173d15c605b8061117a21b426884d90e7e11ac3d68571071e10442c2842b0f96181c3128ba7086a2e82312c46b0c4a2e6c550830f0e4a01fc7cf46258fee068451a8a37143224e43128ba32a3e2c62312c30f2345181e5808b0716062bf45768721298a1736517951e8ae30efc32b8462886b0c3c3918f9f00fe44bc294808f152e07ec84940b7816e009426c8c4c816f1f6c03087ad09b2134405b80b110da10d445488a30ae21c7c39e88510d5e4ac42e385cd0c0e0c3c5818afb0de61c74a8e875a8c0f02c4436847f08fa0d4c3af912d0f42280c37987a314321f8c5ca45cd8b8e1abc3ed801f09b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x224c1d3436580c2038405b80c9019637cc20d847f08fa21b42c281ef16762c2c0ed87a90752547c54a8a1d142e541c50289431646065c057840506ca0884a7682dd0dd220a43879733168a1e842958c0d0ec1161603080b7019237cc59f8b1303b2547c54e8a171442541c4a18973165626941ef83150642537456d8b8504421c3c16e452f96822c2c2028221045a0b7456944b3a97e0aaa20dc0e100c21f1c00c80230f8a0fb69a7819687d3135c26887df25da38a42fe8a7a81c30384afd43c1816e2cfc030827f170e5d5c44880591709053e05b806126d6053c13f8b472eae223c1d3c0591689053e9b580b700c2053c2e49757070b048c71242f98fb21f6c13f4203853a2b5a070c12301c2008c03084d7281a466405b847f003211f410187890f421f143e380db177a29d453e8a83044f07bc19082268407008c26b80e1028a466403080b709b20094101936b107a496438282ab297e09fa101c02309ae03840a280b700c221b444e88ab023e049c5de8e4314ea29f45448a8514e207bc20c83af2a3e28844b9844d2bd20fcc537829d14d907e659e85fd169507ae18d831503ca4a5c56c85fd15d507961c28ac883bf018497e883e81c302dc0128019003e008c0918c9914ea29f408581ef0a4e422c2e58e4e816f13640129049016e006400f9271209902de070845708c2006400f80b72bb6017a05bc30300c2038445a835308c222842658019016e01dc0fc84d709a2079453e8b6315b61f1403781eb03be074452c83a7153907ae23f847d1dd6368c1f687a1100e2caa0f2c30300c2038445a88b306a611842658019016e01dc0fc81e5150629b4295801103d6080c16382f883d707e405b8a7901c2118403088b51142135c26881eb03b6291453483a78b0e186c36a42f99c4e3d4486041e589ae132c268802303ca080c0378ae10a5600449018e272ca6288cb26420389b211fc012847d0046368c778852b16d21f143d0940d2949038626c80252c2e03849b583a704060be443e8877170d0be68ed8b848407080c00c801f05f10e9e070830306a6018410187c52eae4dac00c801f171e2e9c4478bab05f3164c02e420381c20c0c1a9936b03f201845b1978916d221f44478b6f16d608063dd975681c3132c00c80b700ee07e403080232f1203842908b6f14f210b4a5682f90406036c587936912962c9c32483e918a50386421936b040221dc100936b03f2018423c847d003e0e9c4ee80e122990e9e2658019016e01dc0fc806109ae17745b58a790786194c5a68c550a52480a100c1f900c211e423e801f16d21774070c7c52522159a05bc0610032007c07083c106060e9c1a980b70836542c1009571096502de1e08303074e0d4c05b80e100c207e400c801f16c6179c065883d2a160804259d25d08cd0e9e1e08303016e01840fc847f08fa21b445988a1116a22bc5c28b8f16c62e1c1a995d50f8a108c0658b13015e29641d3951f0f56285450b92a112860d942598b2b100e492c3d044b38ffa0f9c056870b15b50f0605b80e100c207e400c801f08d221b445a88af16c62e1caea87c50846032c58980af14b2547c50f88d30206075454e925d2879089e295908a8403136426b84cb08fe13441cc842708564c546eb40b7abf602dc070806103f237cc0658b0f04022dbc113886d116622bc5b48b6b0a56547c2978a15254212ca113c4d9004a5fecab84201914255ea05bc0e100c207e42c282270c0e0f046f9955f040221b445088af01962da429580b70c4a2dba065c0cb08c518965878af51f422daa100c60700c203842c2820103f2135c3a09571084e10b46eb85e716de2da4295852e8c0f038411390288b0b22cc40142018996161410091fd2052038400c84cb00f2089e26c8025077e576caaf977a84030064265807901c201840fc8201044e21b445988af16d22dac295852f085612ccaed8a35156e2864b08452f9086189c26b84d10a5d161631380e103f2018426b84d124be118c58782011086089c43688b3115e2da45b5852b2a3e285495084b30a5f2a6431081db0c0642fa259d507164e52a42fb85fd07e22d82113c1f926d655bc297420181c201840fc8b6f11424dacab7950b0c4a223c66b8b6a81c301840fc84cb003208040fe81f3044e01e48ff92f302f6118c5b18a5701c22dbc25988a124b1038692f8b0f074e2a640708b6309ae11e426888430c42180c138858510da22cc61b8b690a5645b48c2906d254e40d22c2d36b24b214be43e8b6888c71f14211422780c208040fc822716c61f142318422844f089c10084d1003e07cc03081f909ae12cc42186210a5e2da454c852b10fa180c9b58f2d1f9e1184044912a896707e403084b3069e57543e3975716dd12ce03081f303fa07340fc84b310da22844578b210b0a209c5d544b380c207e42598b0f0c0e2c82259c06103f212cc312cb69174e181e40084bc89674dac0f981fd039a01840fc852b111e12cc4838585100212f452b8a9901c20e9c481458596de2aa453287c5084603841d39238896707340fc8061003e27542598b6f0a5f1f1494884228967200421694ad097a17dc5b5863d0f76170441d422780c222cc9b581f303fa08040fc82270f461f143dd8b6314ae2dac43c8b6f297e49b457a8ab706120964397422780c222cc9b58059040207e4bab82270846) (q (ReplayFast.packedGroup 6 0x4daa130c0b7029e4dac066973300c21364012836506a63d4413087c7083509860668365016e053c9b5973300c20d4c71f8f5103d6073407080250032533421b87bb0bbe30cc129826115a110de1b280b726d65ccc03083531c7e53347a8802500322314bab87c304a603441308add03be105caa1426187e612bc58c86f51629077e56895071519034658d83f315c503360a7936b03d6038403084d9004a0164455889d086e033423186b301a2077c13082ae8963032c251d51f0fca0c563d48b0e84c302dc03084d708fa007c2689507041a188471f80cb094e12c41f98b1b16422c3c54884a31621077e05b806109ae11f400f84d12eb6541c10686210196129c18a84b081a3073405b80610f8e37cc1dc972501a2083472182452a0e02bc25985c904c21e3c0ef45c99c7e17245999543165917261f094b515c62b5c1d687e72c2512ce20c8413166d09860e6831506162b8c56b8a4b159652f4130977101be0e7a258cae315d62b5c5468ad909470ebc62e4463894607aa1b3c47f08f21c2434840cd80c2006400f870f05ba12c403080e10e1e0b741108437029e4dac44e88ab03d6073426c802500320334acf8251186620fc15887f506f203441b38b9d17562b1412d8419063624ba1b3c3af06ce118c9498a1d03ca24c45d094d91591118e1d78b99157e2d940f2971e81a3034421141e58832285451092a112e61f4c228831b03c90d9e1d78abd16fa0c6cac240cd80c21c3c16e8221086e053c9b5889d11561acc94b80cd170e2e3c5be8b1317020ebc9499241142a0f7c4f08b2b1c620a7457c40cd80c24a5c35980e10e1e0b7411082b3086e053c9b5889d115607ac0e680b709ae13441b38807296230cc14e920b041a18843d180cd08422c0c5ce8bab154a0c2c39386032271108600f84d108fa135c31084a7075e1f9450a8a21254225cc23184212bd22c1a210c3af083217f4210884f16ce1c9c57a4463abd22bda210c5fd18ba213c5508727151d0d9e0e68421075e0d9c58a8b2d17320f7ca5d923129b9108658d8bab16660e8c1ef94bb276638121b3c1cd075e1e9c1b38ba1162e2cbc1ef94bb1a0225c21b3c7a7075e073440984790cb64a4c50a8a1d142e288495089db128625cc336842109662c24a4680af08c6155c593836714a112ce237841308a211341ef8a4316421ff4a54884b0c0217eca4c4437829e4dac030889d1156038405b8b47169610dc38782dd044212cc5a085c90d664a5c5a18b0b2a3e285450b89e112b2250c718948d15e202bc14e8195164604a420f87fd07a5172605b8b4104424dac03088ab168e1364012959f156630cc1d99619056228741bc893129b22d0a259c019003e12c6121805e886f01640a7936b00c210dc0a7936b06c70d8c03084d9004a106e61982ae86c702dc5698061004a00643e187c7105e2d045858253095e5b94877822d057a3bf20a7c0b700c21364012886d029e09fc113925909650c4e26c802500c202dc13f84b3044f371c59f8b47111e2d120a7c86d016e01843dd814f0d7a48ec202414f80c221b405b814f0162161c92c8226829f01843dd83532eae053a113c0b706262aca0a7c0610f7602dc17c886d03d6073400c801f044e2cfc0a7805a844f1eec23f847d06a61e84403886d06c6172492c95d91c7e59b41f994cd15a107ae05b8061083607ac11380592eae12c413f45c98d7a009400c925929ad161e185831b17be2ab2113c0b700c2089cbab84058b920d8c59f422786a636647128e8f088e59520f5c41b00c211fc23e81eb06a218920f5c0e1032604a49b581eb016e018426b8dd7044e22ac44e8b4716662eac20987fd07a6256c51987d30bee0fbc124c3f116ed089e124822686cb0c541908ae084930d4c6cc8c0a844f02dc9b5973309ae03846eb841b03d609240c9812900c2136423f802508fa5d5c3d087f50562089c5a28b31174e104c1e9895b14661f4c2fb85fd07e22dd2113c0b708fe11ec1138b4b1646107c1e9895b1466212c13ac71f0e4246945a14249816e018423f801908fa007c59f8b870fb222ac5c2832106a638fc3d0880716560f7c1f08b1315b637cc94b805a83d7106c07080b700c21f841d3936b06ca3894bab88c50326065c20281eb025202bc56d8b3f171e1c3c1d78419186620fc16e8b2b0fea08841e9895d128a2864a469293162609245be41eb81c2106c1d3936b06ca389405b87e100c25d5c462858708fe11f4202827503d62b44312c8070f121e820f5caeb0832065c057819302520ebc03084d707921ff46eb81eb12b64e94a668df301a2292c56b94bd2aca038c50a8ad925420fc42fb87d284eb03840cb80af032604a420d83a726d60d9471280b70fc20184bab88c50b0e135c3878c33107e0b746eb87f5044207ac4a1895b291a09d420983d284eb018458480d1252e09245938ab1165a1ea418d955304e907ae1d78a33142e55940f58b3708321f4c2fb85fd0c0f0fc459441eb92de28cc0308413089a11441ef86070c4a52a42fe81eb1621189659080d116dd181e4e683f10bee518c320458780c25d5c9b580b709ae2d2c0c98129080a2b4c3878c33107e375c59187f5083e0f4c4ad8a33295216162fb83f103f110162028e171dd238fc7a882c7212110166608da31dd63d441e0c2bd19bd0e9e3f080b700c209fc1e09757111e) (ReplayFast.packedGroup 6 0x190481a811f01910fb6030883d10da02dc41f87bb078b547c5a343778ffa107c42195e10fa6161454a4201816e2cfc0308019099602d403c807709b2135c23c84d1100e541c14e823d152a2bc45a081db00fe3fa40bd91ab1696188499690eb0c063ee47ef86691f1107960308019099602d403c807703ca2c4c1d1837726d60804692889d170e2e3c3d587e5142a28844ac897306f62caca83829d153a2be40ec95e886f70f7c702420186ee4dac1bd83a300c22e1419083c51656104c1ef8cdb170e1eec44d883f04022e3a1e2c37726d60dec0308019099602d403b80b7100e541c99b8a9d03b20f121bbc0610032132c05a807910da49640708b8506420d4a0f2c0610032132c05a807903ca21b44408893112a49645d3978b174507960f780610032132c05a807726d60dec0f2880111362274b10883f06ee0e8c1e283ed08260f7c226801112e214ac50c84a317450fb60308019099602d403c807726d60dec400883f0f4608f4b10889d113607bc1fe8b3316622c9c596852b2aca550c50f905b082a274438f8aef0c8217dc22943c580c2227400c84cb016a01e403b84d9079246ac14e83fd290e05ec99682cb1ff241cc1af96ba86ef0184231841708262a44a838b0883cb07bc03081e506ee1fd440384b308362ee412487e9142a28849508973089a0f141ef8b210fa657842fb85fd15220fc458843c5966e1f4c2fb86030bfa181c549426184c22c621bfc4512bd21064583424996360924599437783ca4dac1bd84cb003202d403b80612c4220fc3dd85a083cb4dac1bd81e506ed0dee0308019099602d403c86e90e1e03341a98393090a00420f2c0610996006405a807701964dac0f78079016e11fc23d87f5100e12cc0f288c506f60e8c1bf83fd16622cdc228896d254202b44258aef0e3e1c848d28b2e86f707bc58c8b0f16420c841018a35147626bc4b9845106f654ac2c68b1086ff0f7c2e3801083cb07bc0308019099602d403c80771a4a07941bf824916350dfe40384b30f321e3c0f783af0962285451092a112e657a4228844d06360f120f2c0610032132c05a80791a4a201c25987f503de11f400f84d116662c2459b83af2a3e28540f292a10d661f4c2fb85fd094e2ca21bbd36b03de018400c84cb016a01e403b80b709ae134441f823d266e1eec1bb8b1b175609245999507053a18845528b0300fe180c18582cb1f3509261d18bab07be52ec4b692a1295257842fb83ef04922a921bbc0610f461e343c284cb003202d403b80cb03de0ebc3f28a1514424a844b995e906ee12cc228844d06360fb41bf8b2687db1e343c283c587be2abc5908aed2bc23124548437f89ae11e42688aef15622cb459b8c49164a2a4c31085270906180c8b64377875e07bc03084cb003202d403b80cb0fca28844b995e900f2541c14e8421151e1acc8d3831b155908063fa820086b70fd41bb41eb816e2cfc1d180590606018423f847d2eae2e3c20c835b0f42201c59583df089225c44a2877526d609fc35e86b7157a2df411595f0816b07ac05a877103d6018405a83638eea20f21adc2f90eea4daa0f5c0b503d60c0c1a980e126d602dc2ef42619642080e23f847b015a212c576871f0e42469458b420187be26940088fad12da1d24af641eb816a0c0c1a980e126d602dc030889b2eae1f0c3e381eb04022e1c5c28b1316fa0ebc6598a15142e28844f0894312e646744d28adb16560a741a08af92bd2586c0e680c917020f14212420183d6018405a830306a65d5c3e387c301c24dac06688012416226c0f7826104022dac5b48b0f16ca14acaa18011082a104c1f98af504062c9a130c1eb03de018405a830306a65d5c3e380e126d60334400920b0032008c13083ed06060d4c0708ff526d509860f58061016a0c0c1a997570f8e1f0c070936b016e0334400920b1136135c00c802301b6082c0a08bbd18a646ac3778a8514fe29cc1e59542840307ac0f78061016a0c0c1a997570f8e1e8c070936b019a2004905889b0032008c21c820110d61c7c13080db06c62ef46298bef15062a14538835b0a56416a1b1c061100210e4435830306a602dc268820f05ee479c1e2834084c30fc413081f10b3509863088196840307ac03080b506060d4cbab87c70f8603849b580cd1002482c44d80190046185c10083ed0032008c0f881b7253108062fb80190046036c1008bbd036e252a100ca8514fe29ec1d7954306fe49a20f5c061016a0c0c1a997570f8e1f0c3d180e126d602dc06688012416226c59f8b45168e2cec5a08b0b0a560ea4659905b142a287c38f921913a2053c2fb8641039a03240f591af14e907ae08f8196829f11f423d886b29420e5c54a85812c3e2cf2070c0b700c210141008226819b02dc03097331ea102d605b8061029e4dac0669733016a152c7a840b5829e4dac05b826103d60384030854b06c60b7421984371002226cbab823d24162d1c3d187c716762c2c29780af016a155c52945df8fda2312130c2610b930044257ce3f012e024475b426180c2098405b814f26d60334b99801f095e3d440fb4433816e053c9b580cd2e6601847a881eb01c2201ca838c33266e0834acf8433050604821fec0b702560c841fe44af890a0d4a231c0610f861eec3e38b1516362c641909542886f053c9b580b7019a23140a7841b8fda))) (q (ReplayFast.packedGroup 6 0x3346078450819b078c0f48a811be62972065c86d0fd103261d7951f19b628841fa83df12e62a0459784512a0e076455040b5816e21b403080b311622d1444f8b4b016a22b45a380cb08fe11f406687a1100e2c8c0648a35143220ac26b84cb0032008ca8f8b0b25822cec0f0807714ea051432b8c98819b02dc0598061113e2d2c4568b4711622d1443687c50f861f1c59d8b41161632cc50a8a1d13c24a844ed80c9164603345a1961b15e20a74569822d233d033643680b7016601844568b4711622d1405a889f1696032c7a88479019a567cb8e40cd80c202cc458889f016e21b45a28b4b115a2d1c3e38b0b0f862d046598a152542032459183a90f8a2cec3d180b501963d4426c84cb08f20064268846b0e3e1cfc59c829d0a52120c03c8ad31e4a416a065c34f06a22c2c59183a90f5603246808a3481931ff420f847f08f602b4425827515e102d605b80b300c2227c5a588b1168a1364268847b0fbe1f74a8b8b3d16861c840658e8c8167033403080b501924dac4158831016e02cc59f847f003211f45a297330a561e841a9854b25e6300a066c0b7016603249b58061016a20ac4188b3f09ae11fc23e84d108f6016444e87a10fbe1f749768b3d03f22d0c74480cb89322ce2064c0b701660184436807d01920164065827f10025d5c92287c503a5032e064886d0195032606480b3016e2d1407086f91d2d032e05b80b3019d032605980b5016e018426c84cb08fe13443748833106a20b49b5807d074e0be45a3931506a201641a983930162004435d8bf716822ce4a8284bd038d02ce05a80b700c2136426b84cb08fe006423e84d101920be4065844306a6038498a80b300ee17b43e297570f4209fc40385490d7a1adc1ff8175206102ce23f84d9016a02dc06482f909a2132c03080cb08860d4c98a80e110da0064066807925e6066c8f48329029e05d43b5827f242e02ca0cdc445088621b403e9575059e19c43349072819b136405a80b701920184065844306a603844368025004603340cd827f297e0ac4a83922f235645ec059c0b3112610920cdc061004a006400f86bd0d6e09446f9805c819b033423f84d9016a02dc06482f909a2132c03080cb08860d4c98a886d08fa0b740a7831329da1eec66b87a12cda201c1f98ad0819b11fc26c80b5016e032417c84d109960184065844306a64c54070886d019a053c0ba827f00c252fc26c802505621daca37417588fe136405a80b701920be426884cb00c2032c222844306a64c54070847d0f76335c3d0966d100e0f7c1aa81ea829f57643e740cd803e46fa065c0c90196111c0f7835301c238fc70a83331579032e06580c910da01f405b82f9016a018426c84cb08fe134423d80cd01c24c547d6814f1c7e4dc484c81751dd647a483a86690ce105d6bcf8010829f032405b80610b0e0c2c35e827f297e2be44498b02819b02d403085e709ae0d4c71294d110420042065c0b7029e032c7128385041d032e03080b509ae132c2f687c5016e032400c801f2eae0384269827e819302d403084cb08fe006423e936b106220ac06580cd2eae1e8406485e700ee053c0ed81751b5a4dc49b08e3e82eb135c26892ed0fb21f7c2e0817503360fd40e28db90aba05ac701419b950a29c45448a7b075e1eac2fe819a83b7135c26892ed0fbe38a470d8175038a0fd41f48a88838b2c842fe8b1082eb2c4c1fa8a7c829f078c0f78a7c819b02d400c8353090a152c00892f31b31032605a8fed26d60324065806109ae13443ef839d07321f643ed92ed019a2c4c5b18b8f16e22e1c1d1951f18ba285454e89592a0e07c459581c507be0f42066d36b0fb61f7c06480cb016a170403081ef019a0ebc2588a1f13a218fc3218527169e17f45af40cd89ae134497687db0fb20e643ef802317562ddc12485fd2a0e4424a7e8e288193032406695448193033405b80c900c202d4415883109ae11fc23e87a106a63894181848529a21722066c0b7019202d4030882b08fe179c1078e25249649ca065c061016a20ac418847f08fa0d3c3d0838d1c86032c2ae95448197135c2658df324d502d603080cb0996006405a80771be601e494b90288197006405a90eb019a17dc05b81e500c2006426580b500ee032c5a58201168e20045858b3f107a5884436889d2a3e2d1450f852b13a219040ed8a950c2e165a066c0b703ca018400c84cb016a01dc0658b4b0402200423e847b019a588450980b703ca006426580b500c201dc0658b4b1002033441e889d168a2cfc295883f0f1a588459d886d0fb62c2c59e83ed142a287450f9219140a234c0a7961f0e3e2a543af80b102563124064817514a5033605b81e51616018400c84cb016a01e40658b4b04022d1c1d48801047a2d0459f86e90e1e2d14295822726d64a4c0668a1d071e2814435871f0eb5080640087bb278d032e05b81e504022c8c59f8019099602d403c806109ae134442183c50e1e10149b58377105e231451a8a39143227441f7861b03f2032a1e2c843016e07941008b2316162cfc03084d709a220f44368377146a28e450c89d107de186c0fc83ed0f0e032c1e243ef90da02dc0f28b0b0032007ca8f8b470b1a0172065c0b7167e018400c84cb016a01e403b8d25168a14ac8c283ef0846032c8ff80c9217d0fbe23c916d10da02dc59f8b3b0a82) (q (ReplayFast.packedGroup 6 0x3244009757016a1eec5b580cb972a120c5ad40c980de4dac43f807d016602dcb19858f062102c6056806f26d602cc05b80610032007c3e180b106a65d5cb1985950d76016a058c0610f8602dc23f847901620c8418c80cb15a502b6037936b016e018423f8479168a02b45d1887b174e03243e1975706a602c41b280cb8486384a064c0b7168a0184037936b015a2e8c43d8ba7100201f409f80b580de02cc03087c50bba20ea056c06f00fa02cc2c7813f00c202cc2ca8a5f0b1e2da43dd87d9015a2c6405b847f08f211f435d80b115860d4c13c87a1044204243888caa815b01bc03e936b016602dc030834f0f8e5d5c0568b45174e21ec5d1858f0b2a162452f8b7516b2151c3c086ad15862e6c12d80b10d3502b603087c7069e5d5c037936b016602dc00c801f255e58ca037c061016622c4056812b0f8e03841a780b501a20ebc26884d9113e1a4c39c886d08fe11bc00c847d00de1064065845103c607a406780cd0f521f9450a8a1d2542281406487211096213c82d875d0fea1ff43fd85230a4a02543d083b11b7e1ba441f94811c21032622880c90335032e4b88a190195038609580b500c202cc45880b701c101be09580b501a20ebc0598061113e22c44368ba7064201bc0658a2112e611440f181e9151237cc53240cb81960342037c06102561f1c1a780b50166227c265847f003211f420b841509662aa458388072a0e0a743d0807715122bac03783f91b5904ae06880b50166018444f88b110da04ac5d38b210642547c5108973134a2cdc0a784171552541c54481e306b5053ea8f8a2112e6269459b83af19b611441fa81d91512541c554412b80c202cc45880b502560d941fe87fd08320344436832116320f7c1e7870d12b904ae05a841901a221b40a7812b0b9a05d20cdc19b166105d605a841901a20ebc0598061116221b40ba8b31033651e4228419b83c607645419507154505d606887ab016a10641d78061016622c426884d9113e02b4349873910da132c00c872120b6212ca8f8cdb0efa285451083f506a627844b9869708a2096c12e81e903b202540ba8077148a29ac5348a6f1b7e31220bac0b507e60344436806103be05d4a83829d151d04ae05a80d1075e02cc030889f116221b4584812b04c21de43f28a2112e611440f181d914e2541c548412b875e28d451d8a1912e604aa0a7c0b5083203440598061116221b43fe819b1632053c101419b875e0f7c66d414f875e28d451d8a1912e62694095c45103d2293c3f285910629034605680b50166018444f88ad116221b45d18bab06421c8420c812b1636034459987fd2bde2692068c0b501660184456812b16360e8c44f8bab083202b44588ba30e420c8426884d90d261ce4436847f08fa0d4440380d1053a2c0c12e814f0f421f0c5ca94d52c3627a44b9893b08a2023c178414f88f211ec3ef8e5b1d0a3a345bb8499059626046df40d1900e0d4458d83a3083221b423f847d01a22b8c2258971128a46745ca87c31cee1e82095c0b300c2227c4568bab015a22c45d18721016a0c8426884d90d261ce443680b708fe11f41a787c702562ccc40387a1071a396cb9595fc825710643fe884b147625cc0a783ab075a2b1453092971be62b8c54283e1087d02b605a80b300c2227c45688b110da02b45d18bab173a0c8409583310a522d6a0a7c44b08a20f8c0f48a851be62982095c0b300c222b40568b9d0fba11fc23e812b16360d3c3e387a0825702cc03088ad015a2e743ee80b511622e8c190889f175621b423f847d06ae04ac59983511ea21e843e18b95029e0a7406885e115c5053e05680b300c222b43e18b95016a22c45d18321173a227c5d580b709b2134439f8b0308d61c94acf8341158a08ac872412b883211fc23d89a50ffa25b495095f91096407458140ad816a02cc030889f116221b423f847b075e02b45cd8ba7083204ac58c951f142a287450b8a2112b24a84498894312e6066c0a7835107222cc435487fd2c1d053e03080b311622c6444f87dd174e02d426c847f08fa13443d087c317264674570837b16620ff414e873f08d6053a0cdc0b50166018444f88b1174e106443680b70fea201c4258b310e3e269423580b08257018405988b1113e02d45d384190fba0ebc43680b708fe11f423d834f0f8e1e843fa880716621fa450a8a21254225cc42580c90e3e469409540c9889611441f181e9150637cc52f40ad819202b4823414f804a00643ee80b50166018444f88b110da02dc26c84cb08fe134423d873f06820dfc354835303b2095c7a89031056201dca838a8b153e08ac13b40ad815a053c05a80b300c2227c458886d09b2134423586af0e3e1cfc0e283af03361eaca8f905b142e14a44a18b55233a2b520e2c0b5075e21b414e83251c7e05d40cdcb15161a1e9c3bf4175875e1eac1ef905b0a522c920a7c321016902b605a8061016622c405b80ad01c302c494b8364815b02cc030889f016a1f743e3847f08fa0d3c3d0880709660ebc43680cb142a2884950897308a21f743e3847f08fa0d3c3d0880709661fd423d81e303d207640708df314ca02b4425901d149903863fa8a89148a29a405683bb01d2201453740cf83c2164452240cd816e01841208df30475032e05a83af0195032605a83af0166018444f886d17420c8420c80c9162e) (ReplayFast.packedGroup 6 0x3dda130c3751a3d0966ad693bc840712ac4c040f381e651120f2d28b1dd905d6b8180e180b6032e23680e080b7032c9e6805b214e032c01b909902ea41e42d182d5179d05d602d80cb02ea53fc859417580b6032ca8190b70cd213940ba8fff02de150495c81c50a521bea0bac05b0196540c85b866909ca0b2c9e9928702921bbc0e285290a4e05d202dc0cb279a032c01b82cb27a62f3c02d40c3843251cc26782cb250e080c061405b819651cc27e93d30596016c01b8d9903ca387c12c825d85324734adf93ba83cb032ca3984fd09924f4c0a482cb09ca0794255825d04c24a1c1338823038a3fdc2a08a3f12fa477c7ae85d9210614ac37d826b8cc6381a133c4e5200641f41af82c30cd24764b4d821104e6432a130c0cb28e613f412d425d895613942858069213a3744b1b866912fe25dc8f992c51306267428485f521461a4c8f382610e8a3ec46e6852c80b7032ca7f80cb2a0642b425584e11f5a00dc6cc90c905964f4c0a4825d250e401c2a08a3f12fa23dc8ef8f5d21aa016c84082332bd5016e716835f000203ec14c877500b6601c1a142618eda479a12ec0cb04b74f4c12cd7030321095e430874283cb032c7b793cd29fe3dcc7b684ab2a063ddc27280371b9236647b582cb27a651cc0a484cf038a3d9c14694cf13ea0864ba4939f26163de417a87cb25761d249ec825706d206420e2c82305860982065c2590196096c9b9979509c60244900814923d60acc27c96bb05a60b3c8489073104607948ac8ff904ba00c41af81c50a5617644de89b92742249c47a866302550716bca882309c6071429393a1246a17620e2c0192f2a024428281c52126455413341c59046460c3669523034a07144f589ef0c4e260c47a94fb000215a407d951a84cf5b9c5fc85a518dd097629c8dfa84b7096406593732f2a3da4a018f770eae48040a491eb056613e4b5d8823059e3d9cbf684b913de27c44918f5903ca456479d835f00060c6c2074259a11202447b740cb803200dc12c8091210e12ac12d825d09fa47bcad9937700f23fe437781490566027416790732c6e5a6c4bb909323761b8c4fe80ca84bb5e5412c8091210e12ac27096bb104609747fc8541147e05bc4bb897d1306477c2fa8f5d0bb21a4c0d2852b0df6198c3349073052659d212ed6bb1046421c70b80371b320974377815d018641cc05a82619a0a14acb9d40c3803200dc9e782cf13ea086403c9669099e483c217938101864fea12ec17f290e01d49e784c9099a133c1599073017a5134b9d969b053a1d143a990930e7e215c0d2425b812200dc875909084b3006428280371ed23db427084ab28063ddc3ab825909fa47bcad9937700f23cec377814905660274b5d82cf1ece4de4b4d96370cd20d7c3658f7912fe25dc8f991d929564b148dd8983133a001cb739449074a17fc24d42599eda500c25597951ed23ddc3ab84e1006e3664b5d83c110465cec7b393cf059e27d410c8079099e483c2178257294a335212bc0191b9200dc0bf813b014e3cec013968f0a8228fc00986630df50926b4793d88483596ca98882b24e617b211ec4ab294d08ee2e888fb017d08b62a085d08457047c20e422786be0dd465f41f98eae0af40fc42038f1e2892100c5a72d7107fe40782ae83f3208c6b941ef8b4a18a42ea41eb8b4a35ca0f3d20109f2079629d819083c71b746cf41e1858a0b0c77541dfaf423bca0edd4930ddd074e2d7948e838f05c48e441c59046139438089f32dc506c60bc9624835f1b74158419b91ea59ea0bac823247d053e0ab8e3c827f0d7c095d67b2f4d03060478f9a817b0064051803f02824fb40e482a1026d000606080010179042e2da963482130ee41228dc4820f47c473a4105820a041c04b80891ee1041e082846d2115041604380e5812a024c7cb40e39de2038677480911d610346b6592e2819f0064133826b004d03363f89380819752ac84740c980a209b2063c0871f2d02de0458f94816b0b0c6d240b3a5d6127a058c2c32d3502b6429928080fb0e341cc846480df000c8eb899080c34d1c0084025a6c61b22011c38907720bba00fc99123ea079a00cc0b30032007c9578023016202b4037936b016602dc030802516d621ec5b780c7297e02d454c8af5019a1672012c5210165008e29c80b100de01f49b580b32bf616540648023062221ec065402380c202ccafd8595016202b402c80250032007c01180c7297e5d5c3d187c7019e2d6c54b8af3035e2c341d78417061607fc08583f518b5033e05980ad00c252fc063853900de01f4afd80c9016202dc24181b115f603360918d12819302b403087c3003e46fc1b340b580de02cc030847d08f6200493e40b180de01f405b806101621f143e181d2816302dc056806f016603945a3807d00c211e423e8b3901622acc35c8b4109062cec2ee85670b0616440578b3d14a6038c1c0926122d102c605b80b1168602b403780b301ca2d1c030847908fa09bc1d986c506ce0884a6c8933126a234c5108455167617742b385830b2202bc59e810714a502c605b80ad00de02cc0728b4706f21acc3558af115662d0418482590f4e4932056c06f00fa02cc05b80b101922d04056858f020902b605b80c901622d04056806f00fa4dac0309633100202d408240c9816202b4037807d26d60184448832106a6)))) (q (q (ReplayFast.packedGroup 6 0x72a23dc089058243721ddced5011240520e5c4fb0ec61b5c9f283bb0ca6048c0e587170e321aec23d94048397048cba993e50536194c27d87630dae15eca97960b03961194226859f2e521aecbe045978a823d1a2cac12100c9164e016802b2019163616084ed142116260ae8ee088175e0ca77840a8b0f028c08f803902f2505c1c38c068b0b13ec1ba87cd106a17ca1b3c5b509f6194c0be9495280a17c42a7855b26a220b43d082a106cd005e27d82d3228a005c0f14177834605da2c1c15302b23fca2bdc0632ea6083485a93268ae7506482a4557814605e4a0b443389e2128c7ea8433002115360dd8a0a8a7b14f42a189f68a8f4d8c8ad4315862a19340db85468a934d8cb8d45478a3a1d8c266981914161874b11885d0ae64d8c94086c30d921a94b694525856a0d7c0b780330a8236cc6db88f31242258c4bc80bf2572026c00686630a4a08bc1e4826f0816556c799452f8c563cca292c1471d9e06d49b193e48a470d6c4de89b91026249c47a93e30cc604fa013c0a3004d148600883652d82422a284c2c7057e38fa26ec6db24e5136628f827889871fb432896f4848b158496c84c3257e091400a40cf819e1aa226bc81b26b9134e2a8848e89a315749bf44cb802a0362261c561023e035a25ec82b288d0376b87811f00960372259c12327f612c602784a2894f42d423244a382465fcc20f96f9277d126e2d396d6893313842718f2289271b64b56448789ee4e82242cebf26e63ae21f4c4fb0aba528c1f4447f8cae4ba223ec85f0e7511ee2f385a088f302740aa80be88df13942718f3488d7195427a817d0b6a52542f88555105651743d044639196529222ac4572e250f3e1e7945688a31dac1818353053200f4bba8da6889b194cbf8444b824612ac32b914888933a9c27d83e8887f16c42f5443782fa4d621b8c76906e110ce0b89782884b0d7c20644238dc64ce2210c22f079208440d7441f82464c3220ec2df1901106e17e92d0883313342db939127410dc66f884db26710c0610c82cf006e0a4c127930b0d0e0dc476c838706025bcc4b29592882f20ac2f8441582f6168a209ca0d26364efc0dd96f8880b169c0fc41eb904607aa201c581277d0ffe37182f087fb0f4458e41ff8a3a0c2c37181fe848747ac9f2824323510fd631b805a835300c40b782b506be4e6c15a835f03510fce37182f71e3d0fc610c81e287df4a9c71f43ed906659c485743e9869a51b495b96c687c70b4c36e84031b3d0f8615c82b51f590f4628e85b90dc208e21e7d54704f10f063b783c086df13ec11c84fb076202b41b743c585325c721ddc76310661944b3883ba8783522caa3854c8777522c85d86732a8e2144939854c87731da476e43b3906659c4a45418b8316444a1b2c365034a111471f43b1906a604a1b7c36f283502b632288330ef61dbc3f69671117a153c056948a875b0d7c612433985660ce2076c75701d90eaeb1782af05fe0bf4a2a975287531b7c97343a7876e0db2088c57b02210e9642988bc8747058c8de439d8a3a09fc1b143998e2a188209fc031056a04fa1c8c00d2f4d0e36411804309f24d5424885390cc64d9412343898586304a1c2c82326010e06161813f82c204fa1bfc51d2a324bb200ac01526f50dee4cd899912f2260c243938309390de60b492bc86ef13fc36e82d30e2d0d9e34e866086cb1104c0643638a3a545c8ea823886b705a4b5a963086ab0ad41af881d081d016e02d80e11dde022c7b743338dae14742a991530e7a2174430869d25021e843f5802484a300f4199417582aa1bba070c0e102ea366412883518ed60a64bba8343a39a0d0c6a9434f8d124afc3df829909261fcc2c983711c710d0e17d90b506810c764c2849e84a303840ba805b27f20d0c0458f771ef21d2436693f901163ddc8e6829900c609447b382c526e65c0c7b98bef02da0c7450d93c117cd094614c803d04a10d0e02d817501c23be414c8063239a4fe401e93732e06049c1a182518d12188cb0e825086873b2c77b87491dce3bac3098197177a0db41af8c2506c6308a199c561023e4afc031835d048a0362198c11f06ba4b62053c03d0a761584249811f252256d426484cf06ba013c02886b90d5e0364a8b84c32e11006600c80a6864b00642ed4137803204da09ec01902790c6600c8c2e84bf006412f4315803250ca189c0192fe90c4600c940e8617006499742f980324552178c019295509fe00c8e6c82270064089427980324b2a11cc01909b9080e00c8238804f0064013417582ea080c082979f2515080e02d817524c6038c10194cf04063bac0718eed1d623b9cb1b81e112ee260c17b85f50d2609e439d829900ca5c54abd834084f31d143b6973b10363bea101c0e31dda3be41018ee704ef0b2413ac28d007646fcb818065003a5db4009420383c25a6a0f2d0d1219905d602d81e500b605d410180ca82eb05d402d929d1ded0936149971a821f0a3416b803b0d060934b27810f27b105d602d81e501c205d402d84ab13023bdc13a8ee71d623bac765835f1b4612ac6cc827700321dc414c80652b82045c0938d1f2e025fd4295834119de34749e5807f190909de3b88ee71d623bac765835f09563be403295c11a3e14ac3a68d1d0ca255f213acee71dd63b2c1af84ab09c22ef4779854104e73a0c1a442678116) (q (ReplayFast.packedGroup 6 0xfac6a144d19a1a0f9468a446d89a2032e065846d01322fd2321cd3b1b1e0fac6a746179b2e582c30b933487bf343c69e83df1aa118fe10c82d104a518f62c480108c4b1f1491346218c423cac0b78ed48c4305c40b590328b135d842c48f2a8a5f3cac2978f2c8933139c24c461b90ae193c46245459ab248246c2887b1aad0f9e30d8ccd0a8a34641f38d46852b359445b9207052a220c6b3461b8876344466641e59c460792309c163045918460b7822c8c0f02640b48e3e8c0338fc1af8f3e866f05bc19b41ef89c607ba2ffc16f2f0517d604a805a8be70d7c64145a39f9a021c79544d18b464d0467f4315862a3ed2116c4e90459043e9dc810e804f00e401344c19f22577a11ac02d2bfe08d429c84c0821f17cc268810f0bea3f04891808d216117d608784d100b617cc2ef80991f29178604785e08be7540c268810f0be63f047948087216117cea81805b0bbe178604a8eba8bbf023c02d44d1a8064ee426845dd81123d1a2c6d0dd1f2e3c3489590150b1a4152116d2b9137608b22edcfcd252a3d1a2e8c1a522525e1489545cd8a8236022d8c2df079208da2c3c3551efe0aec7be452381223b02268c10f26e20d2a219c0d522c209bc00a43e386be05ac1f143678a725fca1aac2c1056e38fa1a5c34b22c6448a1a5c34b1d760244785434b812e02da19ec5070a163f120d9c11902f2195c0d94249851a13420d9c0a32d1600ec1038e0f0366092219bc54100660cda117c44306a904460dc811083370d7c923834703362372075c4ed01d5089649280be839705744fe410f8ec6072c34182931b760d1411282d723824eb419e82fb021d08960e591f7044a125c1a590ed0397568c9fc82250ec6125c36b81cb045e13fc01b95892b66521c089807905665aec1b3805b01323e4c3d88f991f364c1c79f43678dae13fc08995891f0a3dc47da8f971f9e3d1c7e68441296e15041af84e90a4508be0e593f9044a125c21a954f21ae0d2c1b38433045e3ad47be8f990b62161c79f45b18956590c1608e3e845f4fe486b843309560d9caf28497044a0d2caa784350396025cc108eb30b0e54ec75b82b5006a025c2a0835f147e05bc4bf897d23e6249c47b91df133a02fc7ae800d1d8e08bc9c3831f28be3b02219d3f921ae0d9caf28497044a0d2caa7843503963af47cb8fcd002208947c282b7005e05c403893e50b0e238446e826f1e8e249c47a83ef8a820d7c1f1d39b017d0d9e24b82250696553c21a836703971d8c1f181cb044a125c1a5ccff26820c7604c805a83971d8c20581ca862714d42b341cb8dd20d2c1c993f9044a1d8c24b81cb0072046421a90d70956510c18998211d663abc75a8eb702ba00d42d393e525220c741ae8ec1180e0a24027862908260cdc76385390eb2207406c97251af50c4e9fc90d709c210d43748393012e00bc7a98f991efa38fcbda82c111ba47cca72831d0a723e6cbf997850349072e9fc90d703960d2c11284ab0626025cc108ead1d5e4a9c75b43139ea63e641f7928c83971ba41a58393086a0c4c0e5434ba8064fe41128fb506960044a2195e5044a125c6f28ebd1bd23e147ad8fcd2f6a237c8ef9291063a013c2198fce869700449fc82250b62252c7da95e51d7a3e147ad8f471f9a164cadc835f013a15041a545b1844a37941898de90395089611286830ec60a4c6dd83450b620b5c8e093ad067a10a408745b18b6208941498497011e4f9402d45b1844a47dc14993e50b450bc6047857a844b0bc4112808f092e15ee9b8805a85e3089424b808f00b61d8c20582f08a4b18d40d242f1844a022c0488435092e023c02d86e9072614947668587044a125c047805b011602442928ecd023200e471f8efd27f2435c01a84e1095610d43748393009a14443b18edb05e2442cc0d85a708964f9418e81a506ba0a6c7888635103a5e0cac889b50a72260c06c849d2bb2371497542f18dae0bc2292c225012238fc0458efd27f2435c01a84e10956125c047805b0a4a15ec885816f0a8228fc4be91df1eba112c0d2457b844a10d424b808f00b61ba41c983668a4b08940488e3f27f2435c255808b0dae3b6c953982105e313ec1788225086a125c047805b0dd20e4c0e544a781123c0a112d403044911ee86e808d20f5107e80a808d2001102e27f82d307c605ec03d43e389fe0f8a199d1e12b710c569448f20844b568c2d1954f086a089418a831d8ec64a44ada804f053655641994315844a15ecaa78435062a553c21a8195083e4f94091864d05365d4c253820e844b15ec9fc90d72a9e10d411285872bca553c21a8011092e0c7478698211e063cb477082b502ba4a44ada801d009e0a6c2518f3308160f24aac92f8863b553c21a8011092e022423d912922565e140d284b1252108969fc90d70af65794008804d0a221d8c23983bb0b62089478698211e063cb409185c71e665fcc3f686572a3615a429a8567130e1f1435f87650d26149418e45c782de110c40e932329de0d52112c0332bca01a4044816b08f601c486e912911c2236446e835f0a824a5449388f5044a4f9400693168b630eecaf280111e7206542d885c706ea5764ad687cb0d9116c623d85b08b8f3c347818f2d1dc20d7c04e8c23061e46e22d8c0892256284482a457b8af6168e2e58f0d018e422a2bdc3132a9e10d41b3954f086a) (ReplayFast.packedGroup 6 0x13ec615974f18e63b9c76582590e450fde75c808f1dd90f9665684c11ac5050e170809f10da043c32c830902850b9e23483651aad07661698c2a828718bc43682e7108a36243ad88692792218c93384391a96202c6c38ca507ca076471f8ca51ed605dca81814285cf0b9c1ac4309813e0b84087874d06120d662b88f9e86131d34173d50320c10b86184809f05c20b9c04a806d0196016c42284fb00da21b4963808b059a043c08382c12e9e3d9a170c06d013e032c170874d013e043c5e143098c5e027c436810f0cb20c24422874d1b121d6c43493c910c6499c317874d1a96361c1f288451b1210e4652880b00da050c0bb80951ed5050e6eb81428613027c173c10f05c70254bbe42e18a522602102d267070e1a6c8a88712834f0efc9f24107985633a2080c65319a1027e9b883f7013e3f3c89580891e5a4bdc895886d21da43f413882b50886043c8c7874f05a61cec0838cca813f102c1fb937110da043c3ae88450e3a1d3c39985cf094e1d8475e84ed056e1b74008844305c20b7c17382e30612027c7ad817d0b6a1cbc6bb81b528de33a46b193271969027e00884ed006a5ed40ac88e111b2237449388f5013e0d6421095ca813f019c23884ed040a46ec28981592c021b4c08081a7013e5122080cde31bce07344a688cf11fa1d8c7a38101030e04645d84763806a0d7c04e853d017d0b86422874f0022110c75e886d021e1d8c7ad872f036a21a468382e11ac51cbe2da817d00220884087891f2cba3d1c2c2872e8ec71d3c22182b72f6a238449f832304de4f923b0c3f70eba1c742e784a70e9e2114436810f011236dc00887610ec63b840be85b504f256bc28f80530eca00e408c93ed004e3b8cbbc821d2e111d962da817d0442043ca9d858506be323c69f81b510d11d8e38e875d05d20fdc39985cf094e022442285130e9e21b43b08221089216b400882b5006a21b4087953b06be02740aa813112222434487892711ea23ac63880bf010a120c00397a68ec30044110810f033206ac770817d0b6a247cb2e85851daa1cbea3787228b9f1ccc38e875d07ee126439780110b123f343868ebc8b131d3c422886d01123cac29785a50b8e20748a58ed5147a26dcbc185cf0b1214e4704472f8e3a0fdc253c4a721da3e12253d0ed094d1c763ae884507ee4dc4436810f222e3c34876871d0ec616d43b08279036a147c4348053272a1cba3b1ce3f08921632397ce3f21ba1cbc80a47618b6a05f471f90dd021e247cb2e8585202a51bc0b5835f184d1c769b883f721da437478691170e3a44a23aec3f726e2043c382912e87ef102c1fb473b89fe0b4c36e83770e3208dc403925487ef4dc41fb87370a464dc41fb80970e6f1d747cd43f78e7621b49b8810f0c5e1cdc3a6884507ee172422186530eb73624b578d5687ef1d6c087937110da43b439d8737108a1d3431787610ca6510c6c48ecd04b238fc9e496af24ce0d7c1fb8d3c8ec31d6c087937121da1cec39b874d0c5e022c32984490c02096469741a183423bf23afc08b1e291cee9b8873b0ebe3e6c04b8ec08ebf02443aec08b1e211cee399849926e2043c317873b0e9a21143ad875d0ebe025c75f86dd27ca048cba9942f0b92171c8a58ead147a418c4db81492f051d7e75a8f990e1a38fa3aec09100d21d6c399937110da43b439d88450e9a11c4087808b1e1e048cba9875d18e60d2c25595091afa1b2c9e495f505611d76787874d10da3b3471f8259103a0d7c69e92671a7d1d6e9b890ed0eb63df404b8eb28eb74dc487680910e7f022c77e473b821e1cde39b8f9f012e3b1239bc08b01223c52399d37121ad1c2e87e90f121f618ac385473186da57641db8d588e5f05f42da835f02d61614613472386be34fa38ec70d00211c5e0b6822c8e2b4f24afa82368e2300b4160964a8e1b0b04bc2470ba1fa3e1487d904f104a40322a2cd590a8a1c2c44988811b211c2e2a28d591ac621e46af43138b420c4c34e4369830e194c6d7811b06d219aa31fc2d722350116022863e89334c84af284991e411c2636e82d10e311c16798870181123f4a37ec4c930151bee32596aa8df310b4a5644d7857a135a2dcc497268110662dc841887e30b441f846db8c725f2a1c2c4ef0709078e27d81e283ff0be40ff43b38ca20eca0e3c4ef038d008e1de80228dab1e7c36d414f8066053a332c7970da9189627686648b671f6c3124245823e091224dc4ef093512f62d984bc8deb045cb7f45cb8eea1cca24bc0910b950cf6282833c88df139c23743b189f60ec2070c49701c1039e19580e6892719ec24946f389d237e2370c7df28451b7e2778df485db012417646db8f2635fa36cc0352a911b5e27786fa8dab1e3cb7646c59122550a361c069132d1ade329812324e6168235ac1230d6918fe97e923d0c7d1ad6326912104191ac602d90b08d5b30c41de811927b11aae22c845f02464f6234ec1230b3d1a6e22183ea816f02dc78543198632160234ad34b1e651a26029890483cb079434486952f2642fa34bc1771bc23dc20f2c1e52f9e431234ac6330c5642f2344c63b21a218bc863467197f218c4899466fa06a46142e6916c8cdb4fac23646218c4200421f5cd451a2e0fac6b045d19e1a174488b466b840e39741074665805e591232dc1a50122025c76344d18886355a1fbc4d107ee))) (q (ReplayFast.packedGroup 6 0x24e04980c1040a069439b950f006e39441a993e52a1a048c184cc070512013c2094205840a030404980911fc637bc6f680372a1a048ca878051009e0b9a08ac1150afa4efa173c41327a10b8e27c920127e6052413880911fae10147af42058126025c29140c181260814060908e85b70e4466e420581260264b7341d9a7425afcb134093a322024c16d81d925ee081216dd18d040a076489582db231e46148b682e321da43f2171c6cd0e960ae4334801f23a214e4672903485b73a5474993b9096254320a9cd6d26c5024e8c882db231a55dc8958f2d057e024c32a963f21fa054c8c7874b0d9a13d474a8e93007a4b349d0848f206a198c33a86850aaa286c9b387a10292105a0a9c0931e5a13cc01684f51d2a3a4c01e92cd2742123c81a86630d0a14e42358153033609c216dc20503b246348c284ef25fe53cc90097fd21fa4d5483695f3029240d429c8271006202741af8823017e23ec2eb42d391c2237c96291df0dbd08167e7912b01123cb20ecd12b1f9e023485f41d580220746278871082874fe400b40c789ee4e84b5f848c808b0b8c830401790da043c04f8045018e01ec00b918f217e44ac3a78447028609c423481d1030630e48f781612069074613884ff05a60fc466582b521f9050e85f81e50cb20b9a00bc07b018e011404f886d02860744138846906ca07543a6801703064d4c61c81610132406200bc07b03a221b404f80c7028618ec0ea874d002e0b9a0eac143018e01140878099227107460a1863b018e011404f886d021e19640e8874d05cd074631d886d22721d64173414380f6031c022809f10da043c867908f0e9a050c1388469088607442da818305b641fc8f790050b0a561a0e8c27109fe0b4c1f88ccb056a41fa00bc4ff0dba0b4c0ea80168287031c04f8045211e21b40f2865904e211a42684093a17e3cb4049912a820f1b7416693a728ad031ea81807b808a01ec0638f2d010e3f3a063c04500f6015c04a807b813e011477a90bf01163dd202bc08f1d8101160a181d100f6050c27d80450c66015c04f886d021e0764422801108d20d940838205018e3c32102c86d0e9e358c43493c910120812083c4fb10da043c6158d5d199e358c3a78f0d02ca0b0461e810721b90b6633195fe83b3043c16c407baa06015c0228143013e01ea083c5e30e1101ee166807b03b221b40878011020e211422284fb18560c2475e81a309f6043c61580110ece3a9c7818ed506be0c547c8979b2bbe346a18acc9b074e324a184c10f0022041c4228445010e3a9c0088f4706e63e14160835f199e0e9c66241d9821e041c422886d24061a5c0e182cd09f630ac5ee85e31cad01ee166810f0022041c422844509f618cc4368c2b00f63574184831503b23af218ac63302ca021c1608c5f1f0a06041b943098d2e070c6544143808a18cc02b809f10da043c32c801102860b9c234831528060c2218ad1890e9e44a2184c4450c6621b440e8d5b24ce357442282d9a69244ba0a1d503028507660d184c11951050e0a1804500ae004424c85a303b2144c42286330b4a05a4bc189b5132618340d18ebd0e1a4a747c241d9821e041a0a1c04500ae027c4368659021e050ca818314828718cc436911722e21d3c22388450eb5041e79880871fa5011602b809f10da043c86190a9108a011427d810721161d3c00884690a42358c43493c91012499c1c3869b25fa525a083c09f00ae42a402284fb021e430c422886d0286004408382d9260630ac80086dd06ee1c643e1868320f60dd4391410790da043c8618845008a050c77882cd002213ec7138e25021e041c160907b28ae16f4384868b07e219ec28f882d0a6e1e820a1c04509f6043c861884510da00440a182d9260630ac80081d90c4e2254447863f20f61cc41af8d1b1a820f0c23386dd0852109c15641d990da043c86184fb05b230ac422830909f6043c16c8e271c4a1b741bb81d90e3219cc33f851f105a178c3d08537002d0c2616c930309f647a48008011061241ea0a1c86d008a043c86188451de20c940a18895008a0b3408790c3108a21b427d810f185600447138e250dba515c1e791f90e3219cc33f851f20f620b43d082c10a6e15d4667957918ed0c9616684fb021e30ac778801109f6389c712810f0dba515c1e791f90e3219cc33f851f20f620b42f187a10582301429b9202828721b40a143098e625eca0a1cef1002213ec087876720f60b04166807b98563382022c10f2186211443681e50cb20114845874f0a421d6a022d0bd0b4a21b432c81e5021e430c2898845008a13fc16c8c2b17160b6427f946b00f600fc0a486f32001011685e886d1de20044386907b21364704341804480af015c04c814283b313fc36e82d3064a1c620a1c309108a027c0a180570eb20c0c436810f03b2110cb5d41d9860611a427f81d91ac50c2604f8057021e0b860488f7883ab178c38c414380ae027c18180ca80af027c0a180570196074627d940080af540c184814309f60b8404f886d021e418421081d105ae015c43493c910125abc93383870e263714629844507d5015e422808f258e3acc22280652e06358c08b80570e463ab20e8c84509f618bc436810f185633a46c492c7088a0f946b181d103aa31b45e085e3022e015c6c984011a7d1086166886d021e41844228eeb00b6) (q (ReplayFast.packedGroup 6 0x516c00f89eb0a72585432881da844f0e2c06584ff0716038c113865b0caa415c10144079d4e101a09ac03b0269089e32d952105ba1d5c04b8eb31d6e19a467197f309861f241138eac89ff02441c544078caa061cba2855d0236484c457859b040e1164b0543cd98b231442fe8c6c87170e2c7e885130716038c1e5d2f72a710e2e27f80e301260e2c6f38de31ee211b48f7803709fa5a8ca408f4700f23d6ca388911121a0044493896711ea11040a582cf1f09052e04e814b0cd20d7cbd38cdd080e084c10a80ff01fa0f341e58763119d0e2e046846d2b6647bc800803709fa5a8c0e1869700ee01e40a4838b00222444167892708f619a41af800304b20c7c64745758d9a007a2b8d20527da5a4c0e44555ad3e264227fc0e325ee1a5407190ed09fd0ed632a9211076a3b8a27fd2f7040a13fc75e8f0300df19a497b84c32fe64f941dd80110a7209bc1af806e89ff13ac01780891f0a19a426197f307863d1a101c03b02461fb49fd801d0631038e071820309fe152e04c8cc88a8f198c30944ff89fe080c0718091091a3f9a18ec05105dd0c560918657277e04543f697f3249615d418a831c8a470f9401243158246195c92597f30fda0454bc68289062a4d8a101c0e31fa2080c289c08d2181080e0719195091a13fa077c1230cae409c103820f08b24e049ec820301de5a3a27fc0e32a710e169df8535063b4b3c1f289870049038e1c2831d027e038c268c099084302447b640e3870a024418e813f01c6543c01b83731f7d0c761c2831d013243b4886805a863b0c741c280e301325e54a87809108423f7218ec3850eae134418e80532772026404892911ece3cec7bc82b90cd21b348e844d181c60e14a87803709a20dcc7d844d18eae208c1b9883d1af602442558fca8633168418c859e89670c5c4dd8a3e8963155ca0b84592ca10e16071813f070a45cc2468fb5094f0234854448daa1e10821c2c0e3070a3f3404690bd2a1e462c210c03706e50e161c2842109d6038c049848d1ee20a4c00882bd104611041ad84a386ae4c2a246c08d218a004414985a510464504b8d9001090b198c23543858842024c0718037090a3dc47c282b9070a0c8400886690c5a169427588232b2e18441ad89b91e8e0d5c8f9811f13220d747e444858b4a00dc0348515011a11ec18390c52186004437186691c4a389c2d2882308d640043f6811f252256d4ba9966f06ba013c14d839f2ab2216485a92f9055622fc1eb929724160362210c0e32a1e43b404980e30022208c2d28037084219a42358123006e0dcc9f2950d20760a6c00d8185282d11ae0b785cc88430dcc8814417899e50ba1f2c8c7085a22f21c2c5a51ee23e14316866900220e1496996de86e7195c09197f32a365d4c18cc5350631038e09f90d706e61d5c04980e3012e0d2c065865b304212ac31486571add0dce071809303f2105c795846d21da169475e851500d23c0c1838f311e0619a423681231e66195c6db8db307ca128ca8d837301ea4e541038ed50292173220bc1f901c604fcbd88093057e152c1a58105011210d47ea8fcd0612105c46c938b22823d1a20bc0891f9a16947ea80671f5612cc7e9430981123f342d2834b0a1a10d42a582bf00ce08ec7c28669060e176c7e98119009e014400e8d6d27024c6c8138179256d07e609f90d681c704fc04981f90a0e1d5c04c80970122038c86b910b0cb618a42d293eb0cae00ec5c18eb3060e4ee476241f9827e024c02981f9040a435c236823b1e063af4c1080690a2a169418393b91e6108ee0448f850cd24e542ed41f9807619b209fd373082e04fc18e8093027e07e420b830908424804bfe94f302923eb404893551fb23e2c7a58f610a72138c31485a500620d7c04e823a88cf5e3435792de841323149ea8439041107e609f8309082e07e497b831c83f3105c1848093027e0c749aa85510086480409181492ea60c649df8fb1012207e47ee442184860c7220bc3a3061107e62d281f886130c24065813e880312040488484861304fc9f7803d0246152c21a865b27ca0c24c0141df8c62077a0f7d45f256a07ba09fc13f080243040468fd088031004021813f232a3a5c74c83a3180e0e5c1ca812308250e1e09186572a361fb41c344038992589a200c13f2a710fae87d835f20650f3e27984ef1e550e8e27c81d8871752048f786ef2ad24002112c35f013a08940014125871604942014377a38a6044acc89ee827f0ddc27c81d906ee024c09f920100224bfcbfe825925ee53cc9aa91a9007a54349f285510246007435d83190d3a4efc0fa918b220640ec7ea9071107a208c1af81ab192104fe1bb809307d64d5429c91a90cc64bfc73883cf027e13bc2d2808d20f64004190920102920044411835f0bae26fc4b482b9081d04fe2778f711f0a3d1c1d189bd1372249c47a813f00210fae1bb8093079e16941f543a39ee20e8c7a343eb89f248049e18149056635cc1f2c82300210f3eabb90bd011a3f321e1c5390022066e0b5819a876b014402792d0874f0dcc02e439181123f321bbc5b927de0dda1c3c6572fe600f4344828900a64dcc3ef857d0a8e0c5696893d7062a482a1bbc5b90246600c1b9c04f27ca0a6c14481230a9610d49c084130d290c963f4943125820ed4000431590aa2312102c2b9057e3c0a060c0b51961) (ReplayFast.packedGroup 6 0x3d60148111007219341bf851d02461b8c07a853b0ac244ec26693a30a9a04941cf955927b2099439e412580720ef41e384ca81eb00a4280914101e903de37191ed190103d61e886e30c9a048c16e82a903fe087c1b185632b0257642d04029800a102c01440f1818e147a076c02d056e01c206fd3f121ba198c0cd4029800a4fe401481a501be196c79940df812e4d2a014c02900a60014087811501be4e5407640df8fda048c32b924b106622f41f2886b0f32595a014c12b0cb60014374812b0726043c4bd8123039a195c3f693bf141a080c92585690a6a160429c812501be0e5c1cd80f101ee03d4a0a93d505de10ec137939501da13ec41983b307da53f411888bd0cc61c1c0a482b310864f24ba98c07056200a416f81f9044a3c2471f90d92022139c0cd4225812e3c9c78c8ed11e021d441af86431a7a2edc3d2925283f31384aff848912fe25dc49f899303f238fc7858ecd1dfa12ac1af86d883f30c8c3a8852b1e6e3b942d686088257001409581e99e66076e9a581a48257048c0878657025613ec41996712e8a3a2c00887ed04064efc50683e5117a35ac29a853910d6198c33985810f325c9c0ed80f704625c540a4805d056609bc01481e92bfe4194815822521e107a67708ed5044a3c0a095c10f048203b632b81230fda283418987870f8a038e1f28e2a8127165c7e640058126038c0d28005025603b4848912d033f023c7ce40eda5ee03b4896913506a644740cf950f2249067e31485a5095600dc72a86570246067c82c823d203606149af8bd5204e083c07784b0833f048c01b8e5502f62f5481380ef1c7e155c19b901a830306042b8412baa7200160cf937303d2024c0cf800503f2038c1d1812a8413565c95a96848257016c04784e523d60acc900814909f23e649aa853b235214e479f8663237a26f44dc892711ea0b3c71f8f7d0062180409541e9833e4dcc0fc80e3033e0014049908b22523e5c1d1912303461454034862d09de16947228e49240205248f584f926aa14ec8d48539202a198c8de89b5137223944c9962d1f5623d4a94860b0c1a1b4436794d30ad60b3c5198a351c7e43744fb8a1910460d7c19287b8833f024c07181a5000a07e410481e904f60c5404786311f3256cc32881c31ea6067c652852919390c562729087211a11c427e8f6923de3fe4ad993770dde05242d6809d13fa244c36193b9212509ee0f483531c96422c88b912908e213ac7cb851523de56cc01b8053202a415402e809d28e2599471f80fb022e049c48686cb0d9a23d48978cdd2ab24cb486e41e983d2016c318808f1f323e543d895b30ca2070c7a9819f193907a67248e452116445c891912908e213ac28684fd1f2e56cc8f79377006e415480a814900f20274a3896651c7e0acc8dc8911121a1b3416f892712ce23d4897933121ba33740f4814a8413024c07181f9041209ec71f83152b2e023c4dc8f9323e6014c6398f3f0a8246fc4c88f7c862b421c7b4847100d24ee463990931ff205bc1be427b8b4a422c88b862d18e640540b1822d0cd2443486e420983f2082402d809301c6023c7ca87b1011e3e4c9838f3f1c7e181c0e291411ef908260fc800501c6024c88b912321163e5c0348209225e3c5c0084209a1163e5c38f8011034601a4286862d1c8a392427785a52b2e59cc4da89b90d961b4436788e5132647cca9482630c1a0b7ca69856b265a28cc86e89f70a7e26420fcc0e3034a123400241f7830a04648318bd48397415404e882309de16949aa85390bae26d48dd81cb1f2d03b61d180370cae048c9f291a92ea61aec18c400581c60694049800501da4dcc86b41ef8fba12a20d9c02b2e6903b623681b31e1236a407641b38a1206cc71f808b09ca3e642d288230c5205c40e3827b137e4a3447181192b7238ec7be41b3a22e392c076c35300df00f46038395072e048c1c38412800b11b400280e306a6069403781b31d6a03b41a5844b080e00cc94641b38a1219540d9805303ee33420d9c5090caa080c09f40ed890203b2037c0e3034a001478685091f2e01bc240835301db4434104406f8caa01bc10190dc800b11b4275847101c638fc0d2809303f2141c07681b330423ad476d85a5104618a4c0d8069035617541be89b51e2a23948dd8005039506ce71f850901163e647a988230c525922076c1f903661d24295852903de03b4045868e83df38fc18a850903dd0c56c1085a5066e4a34120c03906e507be0458f99104605c46828f7d0cae080a076d3b901d906ce0fc84811c7e0d4c0d984ab062a0d2a0d9c43506a607bc045824130420b0c25981b31df907be7cc8eb5104605c40f74241886a0d4c0459821104612ccb9d873f036706cc94641f989d611c471f91291e1a3e5c2d2882302e200bc284851500e2236446f88e311ca46ec8ef86c3062e175c89790150a72382482a81cb0356001609980050792107404241db8ca2090209fc2dd0201038e1c581db01c604fc0fc92f709a107e60ed81f8871704fc0ed8fb5027e076c253813f03b6038c97b90d6844f1a7c3d041db83b60e2c07183cb0a9508269dc865502465fcc08a87ed2496156cb8c828926c64b441f285e70411076e113838b01c64bdc27f81db01323dea0edc22701c6570c27f838b044e038c049809925ee1d5c270847100b63d9c9dc8f790d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x37e71d8efc81af14241b3862480d7009432d80292832046401280d70aca11bca9c80970122442c2578e6f0eae3abc75d808300d6169c23996b9024a3b1206bc0d70052193c08c80252a9e025c8858435030e48441da820708b206e49b140d78b9254e401280970eae170428084e30052193ca0c94830222020caa78091069610d4757847300d6169cb5c8ec50a3a03dc20d83fc804b00a401280d7034a102c0fb8e4b0f3a0044037912d25ee44a44119015222e037c82a85a708d6162c87690dc81bf193c091949c81af0094205802525ee00a406b91951d463a847ea918b09de01a406f94f3074613e483891810022169c23985112d72465c28e84190615037e8b980df20764bdc8c59195002260040b780ed20e2169c2e6866921da440a076c17b036e4bd400d950c81bf4bdc8c59195283206148388011107a60040ae8c6b061e0c8418f8c15187658e45f640d7804a00a406b91eb056613e41d197fd29e6193c97b80370486048c9f2924b235209bc112866300de3a1c74b8e9d1bca38346ff8e3708e614440188e8f09de169c1bb40d7804a02ce01481f70246193c97b80370fda5fcc37a924b06261e343e2814080cf150436b92b8804b00a40598025034a193c03385c109f616bc3bd8833284214e474581dd26e63c34015801109f6445c27686dd07e2037a033cf0d225213c403384f7007a41a4243853b21ba164c331930507864052033c1231e1a44a43278e4b0f3a004406b812b09e2193c725879d0072506408890550b4e5fcc94e81410a7243744098332804b00a40338f33016600946d980ac804b00a40338f3301664fe43278db71b66048ca4180ed007204442a987ed2fe6158c0a0882925021e8435f80250d42104a0a0c7ed27ae0f949b186aa81db048c3278db71b66035e3f686f501ae0c4a033c0b30052019c0a481410b5e0044a1080ec8283019c077802880cf02cc01480670d2a4dcc008877b0a720aecaa790d705b20eca033d34b016600a403393f90246193c3f686f524960c4c3c680d7905e19fc291406780220aec05985330052044408c80af0c9e02cc06b924b21ae1264a41806708e200bc03888d911be477c0a0815b0722169c1b389530bae57fc36588130cc61c4c37e84cd2b4a02246f2854882b7145c2878fc08283043c38240f582b205ac07a412b82da056c07ac573202903be31e94190c4103b60ac816b20e2506481d40d79eaa50642ee40b38166035c0d2912d1e1a44a49b9911700221424bf984c30a7240540b595ff226e198c12690dc81af02cc07a8029290603b47978f331e564dcc7908f310d9a1d2c09187ed2fe614e400f80d71e0503b605980f5269654d401494830e02048c3a586cd01123f349b98fb52fe614e43f6801f1f0a035e9fd8293063902ce0f480f50052035c0a480ed1e1a520c8918f97009a44bc287912d0d9a13bc32681230022142441180ef202a06cc47088d9258a260c3f6951b0e0615a433180b281df14240089483224611cc2778f97283241542d386c311c656e4ae990dd005e094488b40ed81ea00a43269483024600440768f2f1d7a36cc6db8f291e624c3c026851105d227ac4728085033208349f286f505124b42076c01101ae052407a82bb03fe0aec278870103a603b40388089005e3d1c7c2825121ad035e07a80290c9a520c09180110282135436584cf09b6569407792ed040213c415d80d7271623840e992c523263a7441187030dea4d8cbf340d78022048ca41864d040205c415d84d509b64bb42fb81cd0256177416e82a3053e0a942a987b70976158c1b580d68283170401481410f3a392c07784c9099a1404ad287ed2fe61bd4245802481df00a407a912f00223c340b8912d0d9a142441184ef1c961e742e0864d024603bc057938b11c2237c96291df0fda5fcc37a87030dbe0c4c3e286630a4503be0088f0d02e244b42848e4b0f3a193409185f7039a4054095803901de0b720a0c0110b8203d4014864d2906048c2fb81cd04020aec0a0850103fe00440b882bb02560b7412281f884033cbc75e8f291e6213bc15e882300d2144423994990b4e519c7704141802203d415d814103ff4e2c38081d391c24b149879538828300440b882bb0282170407a80290c9a520c09185f7039a04ac16e85dd03a60444a0c850304fe4cdca64845908be4b8c14389372e29074ea4185dd28320d2c278806708e602247e88fd304023d6a0a0c0290c9a048c0a082390c2a081a0a0c64d0246186410340f581ea00a40f486e30a3a215c9c39339266a0bfc0a089750462074a0a0cf2b072244a207ac1ff007a170401480f5034a4e1c11e40f581ea02bc2e08029028206549c38694828317040ff803d0052050434a823d8a3a03dc17f82fd0dc6193442b8225099a60647358231aa9e06e4326837f0a3a185c96887f10c35089642b851d04fe123c90590ba8283193409185bb036e4e1c0a0854d24ea4c7c00a41ff8dc61704014851d0a0207fc0d2879d10ae4ce499a82ff044907fe01480f50a3a1704280830b0b6e09fc3718113015e065407b82fd05fe07fc34a82258c9a0dfc42b83fd08be187c1cf41ff802202bc2e0878d1d2e39ec2b3883f201d03d607a81f99daa177480a40f58b8203d2092c11100721934091853b0ac244ec2cc84cd274604942a686e082572fec5d791d30c81) (q (ReplayFast.packedGroup 6 0x1abc6c6413f9dfa19a48e8813f1e1d056e33487530c4e18bc2938f1123ba35d4a4189770d763c2c4c1956b0b3d03ae01480250ea6020c0458f7d058a19a4075814f06964ee46398f9f251a08a471f414f89ca141425592b32c6d03ae04580250c6a149c7cc80eb288646c49464083810654e20a0c83d19cd040640c881b1e39020e04182bd0b91020e0918029020200a4012886d107a024c09187591032020a049c097221500a60498029225a43b40a080b521b9050600892f72252445c87693e503ee437413790150b160d7c72392b8812700a40499015225a445c2758f0d0a1200440d988e1124e048c0318e3b04de43742c58cc681270094014912d023200e4725879d01261d1c89781359c760496ba98d6d180d024e0128029225a004440d811910da024c1b4944281273c348968509107a020e0a08ce6805300a497b8083230e07dc012886d002220f4221881d012649dc081c011206e3a6474b803721da543487f801d04b2301c068c35f216a3462049d03725ee461c008816f107a3f446b08c6b03e62eecb1c93e4810700940148083012640ac97b916b10321d544368011107a110c0b78d6118d607cc9f28fb52c722eea049c02925ee020c8b580251032048c3aa803723fe13340c2916b10da004441e844318d635840ae90652ef21a8ca264083805200943aa92f710da004441e82bd1036339c16780250022110c3aa802925ee21b441e881b1ac20af467380832a1a4f9400e9639264e109c21582b117761b2c7c28093003d020e0fb802880df14e4219402980523f440148ebd004a004440d82bd0eaa00a40378053010602947a382290a363f4a052d78d2e8a38746d7408382460094436883d19ce04d416e406f804a004440d82bd08861d54bd8802910da01bc04180a50b063ed4017807111c24b144b384b9081e198c33483571f0a0a4caa040a58ca616d40be95af022200447e78f4702d631ac61c878b0df216041e640838ca60044012886d030e3a9cba28daf0aba4bec8738f5b02b22ffc61c82dd076e0342037c0250022206c436883d19ce43b416e4029aa7201bc01287552f6200a4a41805300d221b40088443057a206c0448f211e5a11c428a8083014a3b842d694990a363cc2052c653024600944368102810720f4310852f1ac231ac94d8d8680df31cc014d53900de00943aa97b100521934034812310da00440418443057a206c05280891b6636dc7908ed508e20444770815500c604940a781f3077e58e45dd846526d24b2479882e9293231fc0968cf8829f332c35a82dc824b30e41df866a8223193409181b72da10296280883d0c42358463591f103e606545dd82f91ce901be0148039004a1d54326886d0022110c15e881b00de5f741a697451b5e132497787c71072200498481bb24b61514665844f0d5901be012886d107a339c8a082dc805354e4037802500521d54bd880690022020c15e881b0776435c1a5808908e23b847968155013a16b44fe91b92932244416f80a51e6100a60128029024621b40448f2b0ca6040e0be820f034e19aa052c96719020f2426b406f805201bc0448f2a80df00e409180a4805354e40378123004a040c71d80288207009403781230b8221b41dd90d701123cb429785a5045a19a405bce3b1e0501be012806f0eaa02ce0448f2e80df54e42e0802500de18f4af988190b82126403490d7069602247708f2d264606ac4da88e523763eaca9493a91e620b7c18283c9268a37043348f0280df206405785c1024621b40e681291c1205e429c883d18d62efc04481031e5a14bc47f89070ada361c48a8a21137a163c0b992c51b1e45a4b6f406b903217046e0866e80530814035816d1e423cb47818541005101ae0448ed4805319a46344025804a01ac0598029034a48040a494f325ee4fe47d880911fba3d942028fe6805302dc014864f00d602cc900814929e64bdc012812327f2492c0378e9706a6370c6f584051bb102de01480b3004a193c09193f9249601bc0488352816702cc0d2806b25ee0094014950f02461934a4e80911f7e3f2c7ee8f6509c212ac05b8f4f029e3ec205bc64d024600dc0c2935f041e06ec92d835d01a502ce059806b804a196c014802500d61ba41c980b709ee00f42488679260a193c091924b25ce214c41488bd11861fc422c9381300502de01494830052009403584350dd20e4c05b81230dd20e4c01c8111180e0e5420940f78956520c1a540d7847e573205bc0ad016d01aea9c80d700d604940148025251a10d40d2879d29060d2c07b806f1e1103de75a80330895035e0148125086a0694327879d0246035c01e93e530060d7412f804f26364b440dd93810fe25e7472940d78052009409294830696048c04581a50c9e435c3d880f7036e081c0a480d681ef009404587b101ee0692092c435004a196caa7806f2a72048c0128125012e442c25782bd020304040a0ce3b05b90496012865b0052170403580b78c9a048c3f6924b06261e3432681230fda5fcc37a838480d701ac01480b7034a193c076c1190072158489d825106ba5daa05bd53901da00a403581a5004a435c21a864f0f3a506408880b7095603dc7879211076a510c14192d081ef38fc04580d702b23d4a05bd483016d03b6a9c8029004a01ac0d290d72832606c71f811929060d2c25581c501ae) (ReplayFast.packedGroup 6 0x46548818067207501f6a86804f27ca0a24091950f006e195c92582e680530ad415e90fe803f441c87680291e56007c24c8f0300fa3af401280590e8a4f94137810f1e620ba47958db7002202cc0878f310b123cb203ecf03006a36dc012886d00b23cbc3bb8819040a19a44b589ef13e247cc8ef84892572048c29c8ed51c1200e40508ee101b203542d381492bb251a2014d0ed072210d40448f85004a007c9f2826f0052126402c8011056e00bc0b895b92f0a238446e8fcf124e23d403e83ef0bb900a6876801f2a7200a404180891f0a19a42ed4083804a21b4091877700b200e421a81248053081415b90fe803f007c0128029003e00943b781da80531dbc799401fa20e009404187772fe6048c29c874500523cbc79886cd003e02da014c1230052014c9fd9539040a08ea014c02501061ddcbf981230a7200a404f803b074d027ea9a8205005e004407791372ba644040e990fa805300943bb8657040600a2041c6950ed20092014d539220e02241848fce804b009404180c7005100960418029004a520c04f408380524fe48768029004a027c04180e701d64bdc86b834b004a00a408792f701ea1d342558e3f09f60d341d8928d06ea05040458f7d0c02347a0a0c4ab1dfa0d7c68f40f58ebe3e7a075c029081600a4012809f0c9a039c041810f21ae0d2c25580f501163c3c0758f1481eb12ac7cf8f9901d71d3431a8d6e81cf00a4012809f0106445c86e91231f2e00d40758f0d09da039c27d8e3f06aa03d403888e111b22374493898311ea04ae01a834d27ca4a34137835f07c6000c29c84832ad61132073c083222e00a4012809f1e1a44a4053c12b09da00d4725879d024619349f2975304de38fc1aa95b911c2237449388f507de029c80a408380524fe4014802510da027c04192f709f6039c86b814107e24bdc048809701ee00a42e480250eb213ec759834d2a760d7c1d8826081cf00a404184fb25ee009404f886d0022110c86b814101ce3d6c75e815909da0aec017807111c223744b388f507e23e141a685dd06be02742079459017d039e012886d0052027c041814109f60fc4014810f004a027c04192f70e0a0ba4044874f0022110c27d8f03069a0eec1af93e52b5a33d40738d16828319240db965d07aa10da041c0290816020c04b80250eb200a404f90d7221603dc31a864d1add020e876808301d7102c01440838052009404f810f2a9e10d40418f031e563af479882e90e9e4f9413780b380fa54ec00880ef056a110c11793290645029e01c8c0703765dc41068427035d020e0148025013e10d4aa780891f0a3f3415b807d1e8e05b49c588e112ce08bc008407d8c9a048c01c94190dba301cba981bb2ee20ac410383d72a7d00a6014937300fa00a404182432a71020e03e8083226a44b4014802510da54e47d6883d02e6207429480ea810700a49b98029014e090c04140a7804a029c3ac807d0052020c048886d107a3eb4075881d1fb1029e01280a724ee01f40148fd11d323a5c01e8c0727ca02cc27c91a912c21abc17f847c814f00a49b9807d1d3200a4012886d230e020c7d6883d103a110c0538d60810754e403ec1231c7600a4012886d01064bdc41e807d0ea6050471f881b01d70e8cbfe920110da4f9407591a904b21aec326929b052a358491783de82830094014808325ee21b441e807d0ea647ac15992f710da20f490083a32ffa4d549f285392352096435d866301d6193494d82e3052a31a4048922f0d363ea2075d1a910da4f9435d81232496167c053829510ce083203ed1eb056648040a484f92ffa53cc97b80250022206c03e879d2252415480a85a71ae61d1c89786e328ba4e840e58685073a44aa03ec0250022206c43687550886358403e80a7a40207f48f5935527ca157c2a897532c724c9c1c784270975020e0149373014e05040d080eb016a029c0128753010503ae01280a70ea6050443682c5011605747cc40a780524dcc01281412252206478690dd058a392c3ce8029007a03ac3a3912f014e301c80a938b02da0b4c26681530c9a1532075c141004a3c3486e82c501d5054e89481d5225505060a081532aaa0ae40bc41018a16141c760408390da04040414179804a1d540a9802926e60504436840102bb20640414153812e0502050c021002a02840a94141840a00943aa802926e603ae43680111036020e16e8140805303ac041815d004a00a488e90ed2a1e44942558173a1c64bdc89a886d1f5a20f40fb881d203609641af8d2282bb43b401280eb0106057401492f7243e1d4c436883d1c7e43640fb901104b230420aed0ed0052009407580832a1e1d4c97b886d1c7e20f440d8d7b03ee12ac80982591822436a075c02901d63eec87680eb00520094041875925ee4e2401b950f024602447e38f8b1fb2141425580350c6a14b44cd8979147e53947a585392a1a061485240eba1da020c012802901d602443ac92f710da3edc40c8f8125ee3e8c41e81f704b230447a140eb8eb2543c04892f710da20f40fb815b095635ec40c80ea82b73e0c7e18fa51e8a019e3348066827f0af415c8f7e81d7206c7d44083aa7243b404180eb1e12421401440eb805200943a9808310da048c0758eb51dfa19a49f2975302b6053c7859483277231cc39b8f15251a2114366813f056650bc26a880925be))) (q (ReplayFast.packedGroup 6 0x9497b91290e8a44b42c581f7202a150495c86d71c7d01ae01a844b0a4a053a014c01f004a00a4039808300d6048c71d865302461dbc0d28e3f1dfa1124766835f27ca096414d86bd1a3a19ac2d08d210bce02da035c08300d601cc00f8025005243b43298e3f0892024c04585868127048c0458f3f02d64f9431286bd229d020e0358073003e0094014876f034a043c0418eb51e2a3c3ca4f95a1133626647668979130600e408c805d00a63c2ca7d856927ca38ec35e8efd2db61672041c4e1004a1dbc0d2810f1c7e048c04580f51c763e647be949f02e2266c46d95b880e7007c01280290ede06940878e3f00b201ac27084ab00e636a475a8a291e2a3c2ca418f110c5e21140498f0f014a020c7668edb02aa06ac04e95012f5e5122049d4831e2218bc71f85a527ca31cc3598ecd2e9a17fc2b495ab136901ce035801f005201cc25584e11c7e009402c81230126194c925852701160d2c9f28e3b18e60964ba98dd30b0e3df479f86010d661af435c80a11a5a06cc0b58bb50cc21adc6988f530cce23743fa916911ea1d8c50b4093824600943b781a51c7e022c1a58e3b1f323df4a4181d11f3501ae00f8f0d09da00a47cb8e4b004a38fc02c81231c7643741aa806b09f6194c1f490150366238446c88dd124e260c47a80830b1a520c09591228107043c04185b502221362035c01f22523c34012876f1c7e0d5405385d08053027c049801f004a048c03580291e26037c71f8745016a5cecb4d881b1e2a1da432d4029a1da007c01290ef01163df47ce969b00523e7a035c123013e024c00f8e3f004a1d140358f131e1e030406f406b9c7601aa04fc09309560094942801f0e8a048c04f8f131e16014c9dc93fb0eee3c5477e8a0d0d9a00d405a86690a725d7204fc09f0ca6048c04984ab004a007ca9c85270696022c71d93e518e63df430086b92b5a19a4696409f812612ac00f8e3f004a01640918435069638ec9f293b918e60b7414486b30eee56b4ba68a0d022a14d49b192d126364b3c21883e681274a1400f8f0d003e009471f912d0a12024c894809f0eee048c71d8028813f007c896812309865fcc71d90150a7243740b59136812700bc3a281711046538403891b7225e238446c88df097e13149dc8769258a260c8ef81c70bae448c0d284b90c4e14e42a080670906405406e90dc80d738fc877808b1f3a3df46588f98803f43b400f40678cd25d0a00fc01f25ee441c0358067003e0094049809f01a21dbc04892f71d8e3b141118ec1108a18bc75b84431d66194c2248ead06be096469a96af1a29034600f806700d6024c04f802525ee024475d84ab25ee3adc3b78ec71d661b74091865308923ab41af93e52ea6096435e942f1a3a348438780b7910a348a04fc0250eee4bdcbf98539013e5552059c17d07b6538ca06409f8e8a024476185751d89024e04b806b803e4bdc8838067003e4bdc0358f03006a027c04940a189f63a2c3878cbc813f4bdc012876f1e663af479882e91e061d14091865308923b549f2801104de0a6c35e82b508860d7c33585a1064605240be8539127a3b8447995dc81274bdc7988f03004a1d143bb8f2f06ce15d2035c02f09da019c00f80250246194c035844901124f947c285871e8e004413786bd248e168447088dd0a72249c47a83e2810713ec329817d021614dc74594050ab620b4113406ba5ee00943a287772fe614e43829537011215d47c24067804a007c0878029a5ee0b7432981230dc601643b493e505361af49259753075619ac2d08d6d2d02502c2f287350615007e014950f005200dc87590ed003e019c012802901223edc0fb96fd1f0200dc7d1835f2b92208c6ee805904b2301c091807d2ea61ddc7df883d216a110c68c4067805200dc875801f004a019c0488fd91f8643b42558745027e3e1cb4d973b1fb61da44848fa880cf43b4014801f004a1d1404181f7012601ac02c87450a0a13840338a3f23e626742968635013e01f47f3409f89c228fc8f9899d0a5a18d409f807d1f1e32c47d84093895601aa041c091003d01ae0ad8fc680cf12ac0488f411e965b7479e4029a20e007c04980290932007c0128745012e0244a9d854100ce3b140918e3b1d6615d4a9c876f0cb6568407b8ec10b8e1722033c74527721da475d865b0a0a12ac31a96ce8053007c04980290932007c087809701223b142e48119007200949f58ebb09561dbc9f2914106ba196c14d94170c6a2074a4f85570292266ca7b8eae8053007c04980250e8a00e49f5801f2a72025c048834b0b9212ac15e8cb122823aca00fc0292806007a014c02922de45ac73e801f006e009402c812321da01f48788c072ea645cc3bb81f7103240ac008883d04b2110c0684029804a019c4368777003e00dc02c812321da4f94a86975305361ae40278029230e3a447e690fb27a219a4aac90b52a5e00442218c968053009400f806710da1ddc0fb8029002220f4221881d020500a60338025003e21b43bb90ed002200a4012805927ca1acc0fb950d009e0a6c091835d21da00dc3a286e3010605240bd806b0a3a193492593d12ab2095a035c06b0e15020e091886d006e00943a293770cd61324266864d01061c2cc0e806babe619a4035408380ea1b8c98c81452ede0a743a14067a1da007c01280590e8a00440fb807d2316) (q (ReplayFast.packedGroup 6 0x6e40478d9b007618c40e6830306a60a6408084e5008a3b149dc876b1d7612ac8df91412776012c75682fb00660d041bd845702623b1a022c045221a3aea022c71f1d6e0a6427284ab008a46fc13a899b1332012c15992ab13061274a9296a70d26198c3608ec68373000c0dd81fd1d663adc33482c303fe3b149dc8ebb2c6e25fc4be970300ca249c47b81b883ff0b0ca9289ef2e06019447a8923037306e475641fd811e000a02bc00302f2015a08ac6a705e609b2001d37100b644349b8805b27723be436681bb1d6201a4029817903fa0a6423884e51dce19a490e8ecb00063bcca28811480074dc40dd8179020207f475880690005078614c80652a66045c42094748007016c029829927723be43a4921d1d963b9c33486cd1b3a3684070830308e2139477581e102460d7c09289eb13de16ac4ca892323e65e9c0018991042a084c29e89e3125a1a6413e8729074217ec422836d1df61dd43288d2e83fb4dc477a41bb82e206ea0fbd5b30ddd07d601296e683df0b0c2a0816f0051074618181ca838b01640f78fb682f305e40e2802503a2520c02d8099290607dc0fa41f9a6c610ac214837083ef0094a41805b0c6e023c7ca84ab03ee3df48a08f3f1882208c71f41f789560094a41805b0c6e524471f41d1804a520c02d8099004a520c02d805903a107d6012805b011e3e620e5c02508d907160e281cb03e70b5413a41ef811e42aa0e5c1c502f200dc14c830306a601649b89703239a5d54a9993bb038e06fc6b441c783224f4a022c4e5008a28a4b9041c5839605e40e384a5258e208ca41805b07ea17840b484ab038a310451385c317dd074e3c287910d220d120e5d3710375071e18181af86a60a120bcc1af02f213f41ff4179838e53fc0bc94cf035d05e60d78179290606ec02d8a2700b6178428284ab2c6e47cc4ce81cb0263139409841cb87e62f9a0d7c179035e072c0e9835903d3026417041dd806e0b3cae3830083a7570c0e941db830617c20e9c1d309fa00dc03c82b32906016402d8099011e3e547be87b12d35074e02c81d303ab108484341d380b202640e8c08f1f25072e0bc81af0195071e0bc80ca835f520c0d741bb80b20fda0d7c277035d06e607d82da835f05e4a7f81ae836f01640478fa2835f0a6402d92c7035e289c33482c3008a5a6ca9284ab13de018c47a892301f60b6cada8ed28367156cb5441af80b2560a0bcd48302f1069e0328187851a00ecba482c92ea24caa0bcc1cd02e5019e161806682b701640a9d371003d016602c8179030e00940ad810f02a6016c04c8f9c80b3061c012815300b10576a4197a080b3061c0ae8187004a016c04c81a7240205248f582b302f2061c0128d9902b6043c6ea937323523e64331857f1f3602946e080590349069e0c3802500b602640bc81871d69068601285de833700f414c876b2726019433a977500a2013c09394550f423984b80973110be0f641a0967708ae20f20c3cae506a2056a0aec02502a617d20add37302ba05e40ad817100b6026404a8f99279a12920bcc17102f105769fc815c82f3056c2ef415d82b605740b9c05b02e34dc4012415d82ba02640478f9d1f3e1b340e6846d23d60acc31b84e3071a5aea0aec1cd02ba4f34022415da79a056c04780951d763b242398095011e366c0e68d99007a4e4c8e69437009e3acc96393d117fa0e2417a89eb05625a841ea8eae82b700f4737815926ea5afc201415980a623420a9c3a3019505162db86fa82834fd42f540f78a3a03da09fc539213d04d697e921504f210bca0541318c765cda095c8ed26f903a601f80a302fe539c266948527da3e440e480e928ca04da092c6cd0dda5492091c2c32ebd02de05b83d522f6008432481b72dc205f42d795af28120bcc090839f08b6579a08cc82d08c504564bb92b882234e64106410ba2ae11fcb99833f1892082a081c0b50cd2155205ec03f02fe521c03a84cd017903de42b87690e7103d63b988332f8a194438c96472ce217ac32f84dc81df13ec05040ed8ee2005a050c77310660282075c84d00b5039e36e82cd27920ab206fc2c70365037604e81ab02625ebca8040d58ab213d44b08681207d034632888c6819b1dd4b8640c18eea191c22e83dc816f06dcb2e40a78fbe07ba052c7450ea60012050c6dd2d61027e28c827e8127087c1554049859a1b74024868d242a4c4c19692e081073ddc0878f7880fb0b3411b4029904613a43348991005225fc262966680e721b402cc769000900a627494f11321009600f93ef00e6007c012805927f21ddc03e8073004a007c9fc80290eed01ce012801f00e6048c087803d00b210d409a4073a7ce46a2035c02b033500a602c81230cae492c9b9803d301e5d4c0768051009e4b4498d820f032a06dc0da80cd0631007e014801f2806435a00fc01f1c7e048c0149117004a016486b93e51c764bdc03e81f72b5a436488c81a5107a404431a881d06be05bc6998c250c9a07d40bd9053192100a6014803721d6009402c802927ca1ae403e81f7003e0694876950f00e64bdc3a28e3f04b220f40358f9d1f32056c7be84ab018101ae049806900d6438c86f90db20121bac31a84ab21c219346b8406b80d60d7c04140939036207489a40839a4634dc25587b480d7406c80b806b202501ce014803721d6007c01490ed21ba) (ReplayFast.packedGroup 6 0x3cba136c0032185099e0018e9c84cb000c6f3426180063bc212fc0031dc1095e0018f32849b000c74f42458006389a121c0031bd1090600190fe847f000c860423d800644b211dc003095908de00191168463000c897422f800644a2116c0031c95089e0018f2a844b000c8c3421b80063a3a10bc0032315084e0019184841b000c796420b800642fa104c00322d5081e00190a8840b000c7da4203800639f2100c003207107fe001903283fb000c76a41fb800638020fbc003200107d6001901483d3000c8b841e18006463a0efc0032311076e001912a83ab000c84541d1800643120e2c003217906ee0018f5a8373000c83741b7800641b20d0c00320d5067e001905482f3000c8bf417380063ca20aec00322f1056e00190fc82a7000c86e414f8006440a098c00320f5049600190fa8247000c781411580064402085c0031e4104060018f0c81eb000c6db40eb80063d1a070c0031fa5032e0018f708173000c7e740ad80063e12053c0031f9902860018de4812f000c6f1409580063f02047c0031d79022e0018fd08107000c7ea407b80063e5a02dc74710365a9c19c889880b313ac091401f800600947784013800600948454003803e0c0c01280130006043c0f4401f803e0254009807b00061ba404793710105007e009807b0006043c76295031f3d004e0098095003e028402d801300b2025c085405982e6014c2fb807b00061dc414c82cd028602e40458f731ef65e34b8d86290b4a3cec3318716803f0284009807b00b22f142fb807b0006016400f877105320b340a191571f7d02860098095002601b40e5817300a601ec0018299059a02e404580eb1ee9022e14c80030ee2014c05386e907265ce42ca405b8026025402d801300da072c2fb800309f601ec3b880a102864dc47bd405b8026025403d8003011600947ba822300b5022e00180590ee215ec11180170195004e001940303a2022c009948300f6000c02c8eb91d6a3afc760877105324dc40ae85a502865e347588ec71d5a151cbb4401380b2022c24c807b1d723ad475f8ebb26e2004c25580e11d665c0c0328ead01f6058c2a0834906be3ada045c1d1015a000c27d807b0dd20e4c08780591b363ad43b88299002e3b1c89f83c11066194407a854f0116147c18840ad8202000c3748393290602b4322807b00063ad475d8ec70ee24dc425580e10e9a18ec6b7410b80f60492080c07b000601647c995031d71032e00184fb00f602841118fe2811f000c08780252125004e14980030d060b5c3b893c51b7a086c00186830026085c01d810f1d5101ee047807a811759c400186e907260a643f69715118e0f9435394551af101ee045807a8173087408a40a582d602c204cc461021501ee04c807b02b6032a03dc0a502b6016c00180592a063bb477a80b91de6077c2d282990ee25e3403d8ecb1df65da433186111dd502e6001950300b213ec3b8807b01423bea052d48302e50266a0180028123483423c40038006024418180250a9502460018099033e026404a8091000602940f98ec2814b023c04c40918132025404c8003033e02640018091011e5c0c7a54091814a000c7d68091011e3e2c7618037017212acb888fc681730d7c048854102d2138413940a58006023c76194ff1fb1026605280030132099a058c35f005e000405c8483001a0d1a04cd3710131029604c80a5006e4dc4b88805a814b000c04c93711ded026600180252121024602c95b70007000c04a800302b60414001809902b6016c0298091014a46fc7b340a582b6016c029851b1ef21d2436682992f1a3ceca418f7508e21394162866923a20e0c50d8f730dde05240f0409980060164048809502a601647b640918116000a022c8bd07ca07ea001c04500060a4cb52868726164f3c95d8e3a80af13f4080404582f2011405280250006015c04880b10132016402d93b91eda3dcc7b38f7908e219a415c86cd0aea45748e885390dde08ac79d40b18122015c0bc8045014a00943388f9b1efa0494058814f0cd23e647ca85a500a6184c9488f3e824b00947b4409180ae05e40228003012202640bc8003008a029402b80911f3618c47be81250162053c8988f9e824b000c02280b502f23e6c27286cd016211c4334952513d65854ad98f52816301647c94091804a139402c805b27723da47b68f671eea3de423886cd28b627acb0a81f680af02c4022813100ae4ee40d0808f004a06dc2858069012211c401284e520e6423433480b50b4a04920d0c08f00ae4ee40228025034206de04890928343000c02280b10262142c03480250342024483941a188e200942728669016a04942d681f68263023c012805903a904062da81da816305e4022808f03e9015e0d08045800607cc0bc8003008a015c01b9711067a04c49b8805b053206e40588101036e3e947e181ef2e063d120dbc631053212ac0db8dab1f5d06dea4881b6820336ac7c640b18d9a1d240588fa51f0604047e140b18e9218c4255814f016208246e841b9a9fe000a0dbcdab1fb502c67c380b11f5104c614c80591f024dc40988dab1f7904c601b971100b601647d9847309ca1b343a497031e8659947ab95b3036e0714080c2c30619015e01b9711053201647dc8f891f8a12ac13880b11b563f82022c003006e5c441784003839606ec0bc800300ae)))) (q (q (ReplayFast.packedGroup 6 0x449a095c51702560212082c2c10021034e29d84c90ac2119c95f402786060d4c16482192cd2009a015c1052e0600aa064c249288500ae01580c90209008e0698023282d06de349971483370b2410c92e507b60bb20b6c5a51c5d05ae2a092b91e3600020a7c6331599022627886cd058e473a043c54f2f8d01b61d8941a80570224001817100da05c4043802b03a9037e3a3938e805700440b8802b040e000c06f814f02623a0c0b5414f815e470206fc011047e08a40e887ed05321dd403286c70d9254cc07d865d02d604c4ba7803b019d00ae015906902e2037c043813081bf00ac0b88087090e00f49b98663260a01ac0e2402b82e25e3c0018171005601b6043826c80571b340cd816d09e217040b8802b015e01b40088197058e037c114882329c223843a292c50e06198c08282990d920d3c0a7410582e204120a7c011015e5da4364814f107a30c41d6419b82e24dcc04381c4826f1544be34013802607a2090c78705e101ae008853909e201aa088c2f505ce04843f88110822700ec16b82912821042612392d3261d02ee136930f047d01de9c680248007004c18a800300da044a001c07704c2004c12280031c4a15fa03bc077002604242e081e7022501de05d80030026044c27c808d181208b403b4113817611b2084c013021202ec0099373036d02ee0098303181202ec12281368177021c00993cd038101de01e8113091e0f441d44047acfe51ea001c04700ee000c05d85c100da066a05dc0bb002604269b981c4808f004c00180a3008d000e03b806d021e004c9b980bb03ee082c11f8003021205dc3779243057e0b1418981d4821302ec0fb807700264dcc0e2816d00da043c11f846d032e004406f82c71046238446f92c512ce477c36f84cd099e0bdc6bb94cf0792109409840bb810e01de00980770ac24d5403b80bb0212066e0098193066104260518013008f1584023811f257e0364084806280ef02ec0f2819b002613e401e810f052a01e403b82b30292004417d81d5041608fc0e2831d03d50bee00882b3011a08f411781db10461694acb8d73137a1d144b382cf000a5eec151429f99e232e20cdc01326aa157c2a891a9021e2b940cd963c83cb11b40e0c27d01ea004c09bc2990ed60d0a05dd373002500d608f80390c8a1574bb596f48027004c17e802480270bf415b810f03ca0bf417d8323002607048a0803f0a3a047c01a82451c4a04c433495b525225d4c14d804f2702218437181372ab242d41b8943f053e325a01ad34d0a3a023415195b525220d4c116819f045e19a401a826f0536013c9c0819d10c2004405a8823267a12e43719559017502d605a80108383004c0e080a302fe00fc08f942701a6507cada41c1a282004a09bd52f026e070206dc0db2fb20c3c6e28c64857711c427493ae83cb0aec17d82fd0666070c0bb83050cb2079414f846919290cce05e801285fb5c0c00942fb8542004a15dc01323de0a86b81846c8027043c0094051837a588a009c01300a2009415b4259811a081a0e9c3b90609014602881d3010e042a0e9d371040d0146ae494ff00a1060eb3e801080a300dc0f9805081934dc4a1c4013819200940e580130646009414a80250306074c09881c503de00420e9c183002200940db81ef054506de046822e830700940c182451c4a01fa0c1c08d1bbe08b403fd33105fa0bfca2a8e3a80cf01a42d3819d2f7d004e0128323004a0a540e5807f09fa009400880b5030604c41ff801106be19a40098037004a01cc18e829f03a2206c03389ef13e2248c7ac97a7081e1024108817507920064ac5965e830713f41ff802500e611a41b28183002200940db81c304b217cc15141838022058401b81830b6a571c15d82a1183600641af958b02b6068c5e5407fab86072a028c30306a61dac14c9371239601940e993bb00a2013c17d8341085a117441e874100220c6403f851d2e5e136c1cc407f8cb20794681807f194d0326a67830306a61dac14c81d3239a019409381172e020d0406490b528a9032635280c8864b023411f4177836e05da0bac16102e902d615e80b502a50ade15b8206864708fc190c08d04790c7e0ef8201002207bc08a431d8e8a1d5400243199036208c10b431588a20092189d4cf026108e62da823886230234118430f81b65f64afe430d8b8213c40018270836f06740db430ba8260dd43e6849485c746ecad882e2861319a44c882c32d85052e161814a816313b405840a589da0292170c4eb05c10b76bf282dc80530b0c0144305821e01ca0d9c651036502ce37380b2828717dc0a143018f2e1b52178c7990cc9087610e942884a713bcb5c424f849e4f7412942ef89de1b0a170c4710a2e01a436682e085cf231422988c685c723948dd80850b6204ca170c98f13210b7636e82cd2c5250a496b42d98bb212dc2e942d38f060f4a0bbc177041505ae0b584ed1302491ca1680b083c70b340f140df89e6037a15dc4fd06ea1f1c3e6966a856f023411b41b7834606da15ad1ef01d5009e01395bf27010ac63a585748007000c1e742a980060faa152c0030c790a8e001847a853f000c29042958006107a144c0030b1501860018060850f000c90142858006464a141c0031d3109fe0018e908023000c008427d800636ca13dc0031b6109d60018f3084e7000c6da42718006) (q (ReplayFast.packedGroup 6 0x83412b862b002621142d280f504fa145c00185c100d21cb44fc89fb13fe2684008881d2296226408082cd0e2a00fc5748cb719d2255417a832d1aa6126201fc02b001e033c10689b70b820fe4bc193f90931003e0b8800e804f192c04f401d936a565c008400f803a00fc00785c1038d00760078011007e012c030804f004e003c01b801c809f0c0c1a9804e804f003c18183530026145c03481a7004e080c0de402783de009c0ad4061801e0c0c1a99503050606f2025d3cd001d009e2d284e908e21b34013404388e21bb40e8403fae06003e057803f001e0234021802521d608fa021c025001e004c008930f13d6265452089f123be208c02586cd09de023417480af0b8202f410580610085012e007808d00260ba4057851700d202eca4186b1002211cc987825313d6169c472804b0ddd02ee0e0800f815e00fc009851700d243ac11e84ef0d9a004441180bb029205fc0c2819f03aa169c0ce811f001e26d40f6849b0bae069431396f6817700fc875823d0022208c2779201279e08dc0a9847105120c240e8853913d6254c2d385c5033e028c06d40afa806009400880bb018602bc1f089ef13e200dc47a89231eb20c94411808d03ee05bc1af81ef081e081c27c831b0351030e05d81f5002208f40f7823723d6170401292010322004c366816f03aa06fc17d40bb804a00442e080bb02a6030c0c893ce8187004401280bb047a208c0a981d50006170402082cf04324f3c03c8417045102ee05789ef11ea47cc01b808d03ee04c40b792ff052638ec10391c701f605aa021c8e50a2e01a402140af8006023405d4067af72504c38d40438b4a51442ea80090c060212013c4c7062d004e0018013050a00ac13a802704da010cac481b8804f000c188800300260a14015950304e9004e001802700ce010c0dc802b04ea1704057826d011a08c4074831f279a004a057c00300ce045402181b9005609d400882c310461ba401381e10b4a17040578231063a030c009910f040205bc6b940c3822a0c7c09f8102815f0b2c9e68cd9063e07a2013c0030086009c0dc40678006019c08b4075811a00941364067800600ac0f982748087000c01582750086019c8fb828480cf000c061817900ea080404e815700ce07844fe890f11d606ac28a802b04ea13bc05782df010a00247d386f10746004a057c00300ea080404e815700ce07844fe89130a2a00ac13a8043008209341338069015e0aec00984f909a615e2061c00300ce07840d5851500ea080404e8157008600ac13a847323720b7c8fb828509de3e9c057c6cb2659019e00180750402010c2d38171024e09b4277819d06c2243c475948302f211cc288808d2a52019c9d5823080eb000c03a826d0086099c0158275011a030c11840758086000c01596e904e9010e0218003022a08040188157013a01d40f089fd121a23d409b81e90a8202ba09bc003040202740ab811500ea07844fe890d11ea00ac13a803126aa14e4057c0bf06be004203ac0030402169c094802b04ea17040b8812704da06741b0890d23e601d4b1e801280eb19a495c4043800605c413697030621009e021800302e209b418880af2f8e000c0b8826d019e00440b481271046093413386e90b82009c100828d2d4a4c2c33183570f96492403a8a0903d24b942a08bdb1866355462581d702723282057c0cf000609340b8826d024e04dc0138201015e0d5c147930a826f000c08bc171022d02be10c82cf015e010412786630a7200440b4882309de04dc1188441057a12d42074137815e069a03ac4f9026e28240cd4043800605c413680cf002205a40938823049a099c37485c1022a0b0c03a8201063e0d7c00991a926aa04dc021830b0cc614e42af8a0902760b2c661821d107a4cec61985b30d52192c3ba87ed055a5c5419588c482770454008835f00620b0c0b4882309de08c405a8441098a103ca7785d680eb04540088823007e39c4051817f03d200a4334853901b5013e0fd81bc803b033c1658079099e0874264807506060d4c2dd801d25e246cc1ea813b03d651540279460803b033c1658079099e01d409c82af003a472a114c9f52d4a4c2c09c87cb2ea249246198bb283d700dc5e8419b8cfa066a0f3c2c31985024e50480930f4106fe1a993cd23524d5409b822d0cc614e42af8a09053e054c01880b4813f1fb43ba8454809752240cc808500964a42021c4f90086027c4b0419782e20c8a093c127050605c411f8e97019e065c19081bd806e0b2c12e4197819e049c0b8823f0b82023412d823c824f500c0674117862209b2067c02b019e042c08b93f904e1045e0b8846d0056520c0b98473019e042c13081e7015e000c13a851701ea09f42e084ef0d9a019c12f8117053254cc0cb92f4822f06fc0de82971aa5033e0b8846d0056045c09181e700661504274826102c6520c06788f711ea25f44dc84890cc607aa067c02b051a00ec019854104c2058c001812712fa477c0f586830cee09c4a3d82570eea5c54067809b27d200520f5c28d00565da412b947b253a09c2093c0330a8213a4ba58488822f05c423681e70a8200ac130816300ca049c08b91cd03d609c4014801083d700ac07a82dc83cf00ac0fe817105410796a41817283a30b0cb8b41c18606009205ac4ef002202d4411816f06be1c0c4f788f51246) (ReplayFast.packedGroup 6 0x8340d186dd04720b34077871504ae1114753802b041a000c13a8257108a004411081fd06be0174a0997b91b95017668d84c11925016e29b84fb00da5092020c02b0012089c12f822300560024113804101de095a020c02b041a000c13a8517029e31cc0fe403fa906083200ed403003a0b2c0cb401d8012089427e93c28027004c00e802b04e20024112804109fa01e4009801d007e08fc015827105aa0c8201fc0130056007413880092936089200ec03f004a47dc0158009044e00fc001827d01ea007402d974509f64854384832d02250076329921525fa10bc10c82d10f36124c33d801d27be035c134817d00a70cbcb96403f8006485401f84930cf65d2406b403fa3ee00ac1308009044e000c07a827d00b600fc322805280b704d416886dd106a20b4c0287a124e614dcbe3851e807f4bf490a842f28160b4427d952d007e17ac1ed92a880a700ac8fb8009044e000c09a851f011a0126ba78100807f49cc21f92732b4e0502011c0a90aed00763ca86e51449004e004802b0246090409292f7054600aca818122801f32946548721194500260078009025217041528049004600fc007802b003a05cc02680cf041a00240d585a50026145c02989cb02da095c001806080a7145c4778913010a04cc027c2df079201f2024c023007e003c015801d02e6013423980cf041a00240d585a50026145c0348271061a1b340e782ef11ce270c489808502da0b9416f825703fa118432b811b041e0524008813310460f24b438123008648cc0854023807e003c015801d02e611cc067820d001206ac2d280130a2e09843168151009207f404e82e501ba46e4489825700460bbc3b9827080935c0c01fc00f03950076009802b001e007413886cd061a033c1068009035604a428b85c118e607f47398fa7007e070c0c78a66807f003c0158013019e083400481ab18e607f428b801d04e21b3418681290b8239cc7d384710101008e09485c1039a18b40e1818f2f4a1c945eb401d801e00ac00980cf041a002409481ab18e607f417281cb059a145c48589c302da095c2d2827d0b82008c130862d0039008e3b98657032a026200fc08d003d0026007802b019e03d413e80030b82097c00482710046126407885be8047013c47389b70046014c015800f001209c401f8261019e08349fc810b296e02340fe95d70201008e009802b001e033c10685a50a2e013c473803f04c218b40d188eb138a098c2b489b7001209c4024825f01ea09f400185c10a3e16fc08594b7253a1dbc0fe80a30072047c01196912fc5013e007802b007e0984067820d011a04040048271009218b40d185a5003a05cca9482df27fd007663980c703fa042c3098663053244fa004c02b001e033c106803f04c218b40d185a50026145c03484ef0d9a007402789f913f628044c689c511de0024306401d801e00ac01f8261019e083400986cd00d213bc00e802b001e11c4239810b02e600f40ec84c92981013e015800f019e0834009803f04c2013c42384ef0c5a09ec139805b08e211cc23b84750012042c0b988e701a626dc5a881fd0476058c4c49631103e235a02dc00f005600fc13080cf041a004c366806909de0076a28801c801300ac10681a30a2e11c42398009021605cc042803d00a61c9c02e805f16fe1abc0ac404f80261b34277802b001e033c106862d0346169407a827d0a2e01a43068a41138604040e7898d02e611c454d8b8d00a6042c21c803d29bd0126015800f019e083401f82610c5a068c2d280130a2e170403482570cb221140b689c3138e26dc95589ff13820234080804904e20c3436687471032027c2b695950532263444b82eb0f66493455d40498026003c01580cf007e08341308257108a068c28b816d138e27040a187450db6004201fc00f0056097c067820d0026000c01f8123009e0b7c0248271061a02bc08586230a72009402d82570ada5f4404f40af80261b3416f802b001e033c10685a50a2e000c034847112aa27fc04f825700b6009204fc6cd01bd016e32b87ed0eea11841734049804a0124007802b019e009410685a501ea042c02d8257002220740629749090a07f202dc02505ae11843b98a2a809f00ac00780cf041a16940098517000601a404f8271061a1b340578101051e5a1ca1b80112792042c027847104ae2554422862b258a270402d40af839a00ac0078303003d027e012828f05ae4ff201fc013007e0ba4007802b26e20402040d3ef021500fe007802b04be033c009803f0d9a09c4012809f04ae012e04080ec807f003c01581cd019e00fc025801f013f1b74015865701ea09f400182cd08c21dcc10e8111059a1dccbc340618ee6118432b87ed009e0b9c073404b8056003c01f86570442073406780030b820094181846100961d143f685cb009e0b9c9ea8801279210440da81b103fa5ee4008883f06be1f0c67b8ced0d8a33ca025c03f0026003c0158271004a0c34067820d0b4a145c0259689009f1184066404b80561fb432b81cd000601a44fc898d003e11843ba82e715fd00fe015800f019e08342d280130a2e01a412b88450c5600fc138830d0e8e206439689f913f626dc0e7898d138a26842b6847502da182444b88990f5206b42b783af01f100fe007802b04ae033c009803f0e8a1d3c00b8081020100fe015800f019e))) (q (ReplayFast.packedGroup 6 0x4dcc12f826102165ec42d68471131a270c71984c304ad006600c801d860600ac00f4019811a0c0c0128007001247bc0e2400f8586331a003c00900320074104800f038a001c04693cd045d00760098003001200640ef86cd001e0714003801d0a2a11c427596650342002413f821b011a06f411740198026006400384fd001e0074001804904da1b34008947f008901260038003009253fc1884049803a001c009801909d611c428a86cd2cca0234a7f84fd28fe067a022c01309d611c428a85f702ee1bbc0ba8fa6808313aca498057004714e44098308803300640079373056d0066a7f8006801f001c97b81c1001e001c00e85150026000c004822f03be068436681ab2a1e00440ae8155279a11cc10484eb1f4d003e0128007001e17dc00980030dd20024694841503be085c0928845004600643c382cb10c6004441e82c319d5008e69480130632004200cc009024a004c37482cb002220f41ba82a903cd003e003817b00ed001e0b88013000600ac13a86cd0012089c00e851504c2001c12f937302165ec42389664800f00ac13081a30026000c13a801d0bee125c080800704ae1d1c422800f0216008c091804102e6013409582df007608641648233273e004400c95bf101211140e48c9a808300ac00e800704ae003c08580230246125c02440238026000c01582750e8e09843348182801f00ac0049373044d001e004802b044e19442da82610346004c00182750d9a03d413e801d0a2a17dc37480690022058400381b3001e048c1ba835f0586008c02086e524e63fac9b9881302165ec434886690086322c69685fb294234e2020c0090056089c2da81b30ca2125c0808261034603d413e800304ea17dc11c851f0a6e1e8402093c907aa011414e804b191204e460f404b8096324c63e85fd0e4e321c2508c8c809717dc09c81c9184e15f42fe8c1c808b31d409c8bf28083087c004802b044e1944001933f055e0c9c19487ed05cd008e01581230012089c32885b504c2068c009800304ea17dc37486e710560f6c25e8239102214e42ac851f10aa042c655866905c234b464585f9039215f4695400f8056125c080800f0dce0f6c972400f8056125c0808219059256fc00482270b6a001c0d985f701ea09f400786e5141249cc055802303920a040a382a704661dd419d400f801200ac11385f7000603d413e82390a3e14dc93787a0800f007401582610012089c24b81010bee00440b081a301ea09f40098003099e003c003821905924e7c972821d27920f6c020804517ba3e4401d813c808b17a4a588caf0dee0fec656832f1935010660294b118f5001e0158009044e13d408584df0ca2068c009800304ea1b3428a85f7024619a4161802111ce3a0c02097a705b6001c10888f9010a4b1416f805903a204843a288130fda038a020c0130056048c004822709ea042c26f8651000609d436686e9124627bc02c81d10e8a204c3f68299008a5da2010c013058600ac004822709ea042c334865111e624844bc82db132203ecb7b400f801200ac11384f5003a125c080865100261ba4421800f0e8a1fb446288bd04660f12007c02b0012089c27a810b04c2125c080801102c2068c009800304ea1b34010800f13f2280495588ef00b254a4091974f02e500860098003005609d442488470012089c27a810b08e2133c26f86cd04f609cc16f82eb273e048c3348059058627ac4f78c6711ea248c8f985a92f4e0b6c4c8821501fa03fc2a18254801f132401582610346004c00182750d9a14543958693001e239ca9492df02e5003e421802b0012089c27a810b08e2133c26f8497020217dc00882610346004c00182750d9a09f428a80692556263402c86050bf6048c10c82c9273e4b94adf821d07b600842f494b1194e003c63c83fb065e3252010cbd3189e3e446cb401d801200740ff802125ee07da00ec01d004300ac0fe401d803a00240ff401d811a53fc0fa4013802600ac00e8271004211b401280218056016c12b8021041a1dc40a14021801200ac113804104c209f405b802b009606640048227051605cc239804104c20884a3681fd00220d7c02983b1006213ec07a827d00d2097c04e804f0042084410f88c906021e84478882d1ff611e2027c6dd059a087432981e305560bd4ac7404b8056016c00482270082098427d827d00960d3400881fd0062014c111817308e602dc12f804f04221dc40f1404f800600ac13a851700d202740aa88cd11d22434042804f025d014e015804d03c9012e015820d0012089c02082610ca613ec07a800304ea09f412b884502861b74166821d0e2a0174025817d1d16525405981b5106a153c029809280bb00ac106825f0b5a000c13a8257108a0024113804104c2194c28b8221059a1c5402592b7002211240fe836d006202740aa835f13fa0b8c613890b11e207c44e180bf0c1e14e4acd404b8dba0b3427d822128da07f4110801106be019c64940418056016c12b804b00561b74166805b04ae010412f819d039a002411384fb01ea09f41d885af0022111402e855d0aa60464a1d405d850e0044004802b044e08840fe818d0b0a0d7c60d8d491791016e015800901de089a020c0090056089c2da804101ea000c13e82790a3e021c27d8771020d01060e680090056089c27d80f5000609f4008804100b6) (q (ReplayFast.packedGroup 6 0x3ac008800302be043c12180a1058256e41af844511c2237446f896711ea477c207847906f2204c0dd80a70dfa16d41b7401b8006007c001800d01161dc413b80ad0032023c102802f09da004c12180a102be006c03895ff252a238429c80a712ce13ec1e08083002e50ec40997650021006e0018277015a0064082808e801b000c00c808f09e6006c01188e1004e01c4006802f04090036001800d015a008c4708019011e13cc009977704a203aa011c003001a02b4013974b0045009e0018019005a023a011c003258a0034056802b0032023c27987030046009c041402380060034056802b258a006404784f30e06204c01180eb0036286c3a2803b051a00cc05382c9265608cc61880d08067000c00680ad0032023c01180eb252a50dc1024023800600640478023005b0b1c008402380064b1400680ad0056006404784f300460a34ba482c905ea198cac986ff084e1d1419d402b80061b34a6780e08047000c00680ad0486028410c82c92cd24e04aeb401b8006006404780330025003600680030046081400c808f005a0b14279801304860284470897f2eee01c44c880eb029205340b385392d2606ec05394450b6a4fb2006c9270056003400d8011000603ac01182050cd25e5c007401b8006249c015800d01d6008c1028019011e004c0af82c509e65ddc46e88f5023a03ec0588010801b047c00180390032008c3748501099a023c0098243014200340a4814d0376247c9f680f2801b000c01c801900461ba4280808f040a19a401682c5226e574c29c88d9234246ec0dd800d0172088401a801b2bad00ae0018927258a00640478023040a0474334802d058a004c0e6802b0b82059c94a91372ba603ac46f91df023e00fc0c980112b2e022405c82f901c100fe01c806e8057000c00c808f002600ac019c165002100ae00180a70022000c00c808f058a00b4ae988d92376008c10291370a72249c962866909e600ac05c800d006606ea006c0030032023c0099471289603ac04d800d0072047c11a403380060a6400c808f058a00b4ae988dd11ea008c10291370a72047400981cd0b6a06040758c17014900ae001802b07fe0382015c0030b5e1b3438186ff10261d1c2f586470105008e001802326e6029a011c0030032023c01682c509e6004c0b395d311c2237c96291df0022208cacb80b9004603841f9808306f207b429c84c52e464afa011c0030022006404782c5005a004c0b395d311c24b14bac808904d6020a010d5b3037500660018019003f5c0c075401d8006198c33491a90409006600181f3015a540c0458011003253fc0534019800607bc9e682048027000c9b880ca8013000c07585410409001e0538003800600641818009004a02340e240038006007400c400380320c0c012800326e6096400c4003a5ee000c00f800700aa1ac2001c01900060ba400986cd0a2e001c322934d09fa01a400882bd003e07dc0108131060e516c158835f008227ac4f885390dde05d44728f59287654a4409812d08190086003934d00320c0c019400380320c0c0018074803f023400c400780320c0c0038025011a082a00cc007003200ac0ed4019803200ac00f9373046d007e015803f02a6006432280210026007c3668023033e010471f40238022008400c934d005607d404e8013007e13ac0a986690c8a13f400f86cd0046075402481a50fda010c29c943b0b42204c07d81d127b63372021c35f006202444c8403f804200649a6802b0067000c0ee402389d613f40c490a1004642e2015c01929fe008601581012e060082013c81b00210086015802700420a3c00c8007041a191401d82190592061c821824a804f00840158045021607f401980132f62007c29c80112e9612244bf92c5004e095c40d9746804f0a3c0158019000e083432280f506a61dd43f697690cee49cc41583a4804300ac022810b03fa00cc00997b126e209840918669004214e4244897f12fa249c47b838100210086009802b008a042c091866903fa4dc413080190dd20134008816106be008402585e92f7230849b787750fda0f12010c02b003e07f400980450216013400884cf09925ec49b88261007e05cc00c8007041a16bc322805301ea09ec13983530a2e17bc0c6804300a2206c12b80270eea1fb401080c1052e22f44c282f310a65dfca58861d0ad206dc24f404d802600ac022810b03fa5ec49b882610032001c10685af0c8a09ec139801f0bda50ec40980110087004c0a486690d9a145c03482c306be0c2402181d1031a150c29889ef13e204a44918f592f4e103420782150ffe10f4169404b802600ac022810b0cd24dc4130801f003220ac008825700931d1cb3e404580564dc41308007041a03d41a9801900264b342ac84f5008a58fcab380d503fa50ec091866310560044b3e8256808b006427a8559000e00ac10680f506a6007c009874704ae12f406a403f800e00ac01f401f800600ac13a8003046253fc00cc0030012077c00c80090056089a00cc01900120d4c1178011002600240f98125058609fc00382130dd200dc032970305324eecae082a9004e085c18c883d0e8e111469e8cc3066a346200cc009045e071400381af0425001e00c80070012007cb81822e803f001c8f78019000e14540098003001200ac0348275044e04043668ea70192) (ReplayFast.packedGroup 5 0x180070106006404780130116003403d82430142000405384fd0986074c07086cd0e9600140ee80ac800b000c0759373040a003403d80250196004422080130116099404b95b300b206ec4f789f111ea248c7ac814a8003000c006807b004a032c00884410026022c15e800701061fb40028019011e090c05081691046002c313800f01d6002400a93550b42081407d81ef015a01fc070930f000227c41ab96b6802b000c00c808f001e0024075800d004a032c008800b0c5a02e40b485c1000e020c00280130116090c050801701f6587400080e1028a0052000c00300f64c3c4f788f500020d7c98580ac802f00140314015aab615fc4c3400f800a56d2005c0030026022c41184ef001a01ec01280cb08820af400380830fda001400c808f006e002c08f8015001e14e42d080d90c960d5c1ad80b8801f000c00c808f001639c4102800d004a032c0b48013011600a48a080ac8017000c009808b1046003401280cb02d2001c04180050032023c03d8243014203ac00482d9021226e407091f32ab601cc331857f25720812003c003000a006404780130116003401280cb00f621b42238007014e206431c883d08d2356cada8063001216446aa40098a724d5400440078006004c04580050032023c0c580eb0022000c006807b0eaa00940658007015a0074b3e40078006003401280cb02c2206c03d82bd088e1d54b528663097227c47ac84a3081d00160018019011e004c045800d004a032c03d8293015a007400380830eaa001405380112cfa0ad2003c003000e0384006824301420c1437a81f92d290016001800701c20014009808b0032023c14980ad003a003403d82b9004a032c371800b002e03ac004808302c6011a005c00301420a6c12192912702047cba985c1000e0384009808b001a009406586e32a5e42d400b8011107a208c5d940078006004c0458005040a13ac00c808f052602b400e800d00f60ae413791c5056204344f589ef0a72002c4918007290602547d5800f014e00242d3822b0375003e00191ef0022003c075400780061b34275847101725144b778021000d00160018013011600640478293015a0074006807b057200940658243014239c49b99355235213e407580a70a72154435c93910062058c023800507a2038436680b48033000c006802501ca032a00bc0030536004c00680a100e61da407b84230dea0bfc8d64013801a0094a01846c801b000c00c808f001a022c009803d09ee121c299937320d2198c07580a7091e01ac0564013800600640478205130200340458771053209dc056802f09da004c00d8663090644fc04180172e06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44483 : (runProg 6 (evenMask 217) (s44483,get4 s44483 0) p44483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h68 h71 h85 h94 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s44483 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3132 121),(R Z7194 u104 104),(R u1 Z5 1)⟩,⟨Z819,Z3825,Z819,Z819⟩,⟨Z1518,Z5099,Z1518,Z1518⟩,⟨Z2390,(R Z6204 u104 104),Z2390,Z2390⟩⟩,⟨⟨(R u8 Z309 8),Z3274,Z7408,(R u8 Z309 8)⟩,⟨Z1016,Z4172,Z1016,Z1016⟩,⟨Z1712,Z5233,Z1712,Z1712⟩,⟨(R u116 Z2579 116),Z6558,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R Z586 u4 4),Z3434,(R Z7544 u104 104),(R Z586 u4 4)⟩,⟨(R Z1199 u71 71),Z4408,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z1957 u104 104),(R Z5550 u100 100),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2777,Z6949,Z2777,Z2777⟩⟩,⟨⟨Z704,Z3641,(R Z7775 u104 104),Z704⟩,⟨(R u27 Z1374 27),Z4656,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2222,(R Z5788 u100 100),Z2222,Z2222⟩,⟨(R u57 Z2926 57),(R Z7085 u71 71),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3176,(R Z7239 u94 94),(R u65 Z31 65)⟩,⟨Z883,Z3864,Z883,Z883⟩,⟨(R u27 Z1570 27),Z5121,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2432,Z6314,Z2432,Z2432⟩⟩,⟨⟨(R u65 Z434 65),Z3294,(R Z7441 u94 94),(R u65 Z434 65)⟩,⟨(R u85 Z1073 85),Z4236,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1808,Z5283,Z1808,Z1808⟩,⟨(R u116 Z2624 116),(R Z6626 u104 104),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u68 Z608 68),Z3489,Z7651,(R u68 Z608 68)⟩,⟨(R u8 Z1221 8),Z4468,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2020 8),(R Z5614 u100 100),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2811,(R Z6993 u104 104),Z2811,Z2811⟩⟩,⟨⟨Z731,Z3697,Z731,Z731⟩,⟨Z1394,Z4708,Z1394,Z1394⟩,⟨(R u108 (R Z2275 u100 100) 108),Z6043,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u121 Z2945 121),(R Z7117 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3210 u94 94),(R Z7296 u94 94),(R u65 Z67 65)⟩,⟨Z921,Z3891,Z921,Z921⟩,⟨Z1620,(R Z5156 u100 100),Z1620,Z1620⟩,⟨(R Z2460 u44 44),Z6454,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨Z485,Z3313,(R Z7465 u104 104),Z485⟩,⟨Z1112,Z4296,Z1112,Z1112⟩,⟨(R u37 Z1881 37),Z5440,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u116 Z2695 116),(R Z6896 u71 71),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z666 u69 69),Z3563,Z7687,(R Z666 u69 69)⟩,⟨(R Z1252 u72 72),Z4532,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2135,Z5651,Z2135,Z2135⟩,⟨Z2857,(R (R Z7042 u71 71) u94 94),Z2857,Z2857⟩⟩,⟨⟨(R Z771 u71 71),Z3750,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1426 91),Z5053,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2329,(R Z6102 u71 71),Z2329,Z2329⟩,⟨(R u121 Z2976 121),(R (R Z7137 u71 71) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3257,(R Z7347 u94 94),(R (R u68 Z191 68) u100 100)⟩,⟨(R u91 Z967 91),Z4112,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1652,Z5179,Z1652,Z1652⟩,⟨Z2537,Z6491,Z2537,Z2537⟩⟩,⟨⟨(R u27 Z518 27),Z3378,Z7507,(R u27 Z518 27)⟩,⟨Z1154,Z4356,Z1154,Z1154⟩,⟨(R u37 Z1906 37),Z5493,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u101 Z2740 101),(R Z6924 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z683,Z3596,(R Z7725 u94 94),Z683⟩,⟨Z1327,Z4592,Z1327,Z1327⟩,⟨(R u108 Z2158 108),Z5748,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z2885 u52 52),(R Z7065 u71 71),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z789,Z3784,Z789,Z789⟩,⟨Z1502,Z5074,Z1502,Z1502⟩,⟨Z2369,(R Z6136 u71 71),Z2369,Z2369⟩,⟨Z3052,(R Z7165 u71 71),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3142 121),Z7203,(R u1 Z11 1)⟩,⟨Z826,Z3833,Z826,Z826⟩,⟨Z1522,(R Z5105 u100 100),Z1522,Z1522⟩,⟨Z2403,Z6225,Z2403,Z2403⟩⟩,⟨⟨(R u8 Z356 8),Z3278,Z7425,(R u8 Z356 8)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z4188,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨Z1737,Z5240,Z1737,Z1737⟩,⟨(R u116 Z2583 116),Z6584,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3441,(R (R Z7635 u94 94) u104 104),(R (R Z590 u4 4) u44 44)⟩,⟨(R u8 Z1207 8),Z4424,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1961 37),Z5587,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2790,Z6972,Z2790,Z2790⟩⟩,⟨⟨Z712,Z3652,(R Z7806 u104 104),Z712⟩,⟨(R u91 Z1380 91),Z4668,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2255 108),Z5849,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2932 121),(R Z7090 u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨Z35,Z3186,Z7248,Z35⟩,⟨Z896,Z3874,Z896,Z896⟩,⟨(R u91 Z1584 91),Z5127,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2437,Z6332,Z2437,Z2437⟩⟩,⟨⟨(R u65 Z447 65),Z3300,(R Z7445 u104 104),(R u65 Z447 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4252,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1815 u100 100),Z5297,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2646,Z6701,Z2646,Z2646⟩⟩,⟨⟨Z618,Z3496,(R Z7661 u104 104),Z618⟩,⟨Z1231,Z4484,Z1231,Z1231⟩,⟨(R u8 Z2030 8),Z5623,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2827,(R Z7001 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z738,Z3713,Z738,Z738⟩,⟨(R u27 Z1398 27),Z4724,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2287 37),Z6056,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2949 57),(R (R Z7122 u71 71) u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3231,Z7301,(R u65 Z71 65)⟩,⟨Z927,Z4060,Z927,Z927⟩,⟨Z1627,Z5162,Z1627,Z1627⟩,⟨Z2465,(R Z6463 u104 104),Z2465,Z2465⟩⟩,⟨⟨Z497,Z3317,Z7476,Z497⟩,⟨(R u85 Z1122 85),Z4312,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1889 101),Z5452,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6901,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨Z671,Z3569,(R Z7692 u94 94),Z671⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4548,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2140 u44 44),(R Z5671 u100 100),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2862,(R Z7047 u71 71),Z2862,Z2862⟩⟩,⟨⟨(R Z775 u71 71),Z3756,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1447,Z5060,Z1447,Z1447⟩,⟨Z2342,(R Z6112 u71 71),Z2342,Z2342⟩,⟨(R u121 Z2980 121),(R Z7143 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3262,(R Z7362 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z980 91),Z4124,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1656 u94 94),Z5187,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2560,(R Z6495 u94 94),Z2560,Z2560⟩⟩,⟨⟨(R u91 Z544 91),Z3385,(R Z7512 u94 94),(R u91 Z544 91)⟩,⟨Z1158,Z4367,Z1158,Z1158⟩,⟨(R u37 Z1910 37),Z5505,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2753,Z6934,Z2753,Z2753⟩⟩,⟨⟨Z687,Z3604,Z7739,Z687⟩,⟨Z1347,Z4608,Z1347,Z1347⟩,⟨Z2170,Z5752,Z2170,Z2170⟩,⟨(R u116 Z2890 116),(R Z7070 u71 71),(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u8 Z794 8),Z3792,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1506,Z5084,Z1506,Z1506⟩,⟨Z2375,(R (R Z6140 u71 71) u104 104),Z2375,Z2375⟩,⟨(R (R Z3077 u44 44) u52 52),Z7173,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3155,Z7228,(R u1 Z18 1)⟩,⟨Z830,Z3845,Z830,Z830⟩,⟨Z1553,Z5109,Z1553,Z1553⟩,⟨Z2414,Z6288,Z2414,Z2414⟩⟩,⟨⟨(R u8 Z363 8),Z3282,Z7431,(R u8 Z363 8)⟩,⟨(R u68 Z1029 68),Z4204,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z1761 u100 100),Z5245,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2592,(R Z6608 u104 104),Z2592,Z2592⟩⟩,⟨⟨(R u108 Z595 108),Z3447,(R Z7641 u94 94),(R u108 Z595 108)⟩,⟨Z1212,Z4440,Z1212,Z1212⟩,⟨(R u37 Z1971 37),Z5596,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2797,Z6977,Z2797,Z2797⟩⟩,⟨⟨(R Z720 u94 94),Z3665,(R Z7811 u104 104),(R Z720 u94 94)⟩,⟨(R u91 Z1384 91),Z4676,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2262 108),Z5870,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2936 121),(R (R Z7107 u71 71) u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3196,(R Z7257 u104 104),(R u1 Z43 1)⟩,⟨Z905,Z3881,Z905,Z905⟩,⟨(R u91 Z1591 91),Z5134,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2444,Z6342,Z2444,Z2444⟩⟩,⟨⟨Z471,Z3304,(R Z7453 u104 104),Z471⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4268,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),Z5320,(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨(R u116 Z2678 116),(R Z6886 u71 71),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z640,Z3512,(R Z7666 u104 104),Z640⟩,⟨Z1238,Z4500,Z1238,Z1238⟩,⟨(R u57 Z2070 57),Z5635,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2839,(R Z7014 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z749,Z3721,Z749,Z749⟩,⟨(R u27 Z1402 27),Z4917,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),(R Z6069 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2953 57),(R (R Z7127 u71 71) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3239,(R Z7332 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z933,Z4076,Z933,Z933⟩,⟨Z1631,Z5168,Z1631,Z1631⟩,⟨(R u108 Z2473 108),Z6476,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z504,Z3327,Z7482,Z504⟩,⟨(R u85 Z1128 85),Z4324,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1894 101),(R Z5466 u100 100),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2708 37),Z6907,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z675,Z3575,(R (R Z7697 u94 94) u104 104),Z675⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4563 u100 100),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2145 108),Z5703,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2869,(R Z7053 u71 71),Z2869,Z2869⟩⟩,⟨⟨(R u8 Z779 8),Z3762,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1470,Z5065,Z1470,Z1470⟩,⟨Z2351,(R Z6122 u71 71),Z2351,Z2351⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7149 u71 71) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨Z272,Z3266,(R Z7376 u104 104),Z272⟩,⟨Z990,Z4140,Z990,Z990⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5191,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2567 u52 52),(R (R Z6504 u94 94) u104 104),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3412,(R Z7523 u104 104),(R u91 Z554 91)⟩,⟨Z1173,Z4380,Z1173,Z1173⟩,⟨(R u37 Z1914 37),Z5512,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2762,(R Z6938 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z691,Z3616,(R Z7746 u104 104),Z691⟩,⟨(R Z1356 u94 94),Z4624,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2195 u44 44),(R Z5772 u100 100),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u116 Z2898 116),(R (R Z7074 u71 71) u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z804,Z3814,Z804,Z804⟩,⟨Z1510,Z5088,Z1510,Z1510⟩,⟨Z2379,(R Z6158 u71 71),Z2379,Z2379⟩,⟨(R u108 Z3097 108),Z7179,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3172,Z7233,(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z3860,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1560 27),Z5115,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2428,(R Z6306 u94 94),Z2428,Z2428⟩⟩,⟨⟨(R u8 Z373 8),Z3288,(R Z7435 u94 94),(R u8 Z373 8)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z4220,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨Z1773,Z5266,Z1773,Z1773⟩,⟨(R Z2618 u52 52),(R Z6620 u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u68 Z602 68),Z3460,Z7646,(R u68 Z602 68)⟩,⟨(R u8 Z1217 8),Z4456,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u101 Z1995 101),Z5606,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2803,(R Z6982 u94 94),Z2803,Z2803⟩⟩,⟨⟨Z724,Z3689,Z7836,Z724⟩,⟨(R u91 Z1389 91),Z4692,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z6030 u71 71),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u121 Z2941 121),(R Z7112 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3206 u94 94),(R Z7270 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨Z910,Z3885,Z910,Z910⟩,⟨(R u91 Z1598 91),Z5144,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2451,Z6390,Z2451,Z2451⟩⟩,⟨⟨Z480,Z3309,Z7459,Z480⟩,⟨Z1108,Z4284,Z1108,Z1108⟩,⟨(R u37 Z1876 37),Z5431,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u116 Z2686 116),(R Z6891 u71 71),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z647,Z3540,Z7680,Z647⟩,⟨(R Z1248 u72 72),(R Z4516 u100 100),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2117,Z5642,Z2117,Z2117⟩,⟨Z2853,(R Z7037 u71 71),Z2853,Z2853⟩⟩,⟨⟨Z757,Z3745,Z757,Z757⟩,⟨(R u91 Z1422 91),Z4988,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z6084,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2972,(R Z7132 u71 71),Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3246,Z7340,(R u68 Z181 68)⟩,⟨(R u27 Z941 27),Z4096,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1642,Z5174,Z1642,Z1642⟩,⟨(R Z2485 u104 104),Z6486,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z509,Z3372,Z7502,Z509⟩,⟨Z1137,Z4340,Z1137,Z1137⟩,⟨(R u101 Z1899 101),Z5479,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2732 101),Z6917,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z679,Z3589,(R (R Z7710 u94 94) u104 104),Z679⟩,⟨Z1318,(R Z4576 u100 100),Z1318,Z1318⟩,⟨(R u108 Z2154 108),Z5735,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2879,(R Z7059 u71 71),Z2879,Z2879⟩⟩,⟨⟨(R u8 Z785 8),Z3776,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1489,Z5070,Z1489,Z1489⟩,⟨Z2355,(R (R Z6126 u71 71) u94 94),Z2355,Z2355⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7160 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3270,Z7402,(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1012 u4 4) u52 52),Z4156,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5215,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2573,Z6536,Z2573,Z2573⟩⟩,⟨⟨Z560,Z3418,(R Z7531 u104 104),Z560⟩,⟨Z1181,Z4396,Z1181,Z1181⟩,⟨(R u101 Z1938 101),Z5528,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2771,Z6944,Z2771,Z2771⟩⟩,⟨⟨Z698,Z3633,(R Z7770 u104 104),Z698⟩,⟨(R u27 Z1364 27),Z4644,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2201 108),(R Z5782 u100 100),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2915 57),(R Z7080 u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z810,Z3820,Z810,Z810⟩,⟨Z1514,Z5093,Z1514,Z1514⟩,⟨Z2383,(R Z6166 u71 71),Z2383,Z2383⟩,⟨(R u57 Z3112 57),Z7190,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3136 121),Z7196,(R u1 Z6 1)⟩,⟨Z822,Z3828,Z822,Z822⟩,⟨Z1519,Z5100,Z1519,Z1519⟩,⟨Z2392,Z6216,Z2392,Z2392⟩⟩,⟨⟨(R u8 Z310 8),Z3275,Z7410,(R u8 Z310 8)⟩,⟨(R u68 Z1018 68),Z4176,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1726,Z5236,Z1726,Z1726⟩,⟨(R u116 Z2580 116),Z6561,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3436,(R Z7545 u104 104),(R (R Z587 u4 4) u44 44)⟩,⟨Z1201,Z4412,Z1201,Z1201⟩,⟨Z1958,Z5570,Z1958,Z1958⟩,⟨Z2778,(R Z6951 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z706,Z3642,Z7789,Z706⟩,⟨(R u27 Z1377 27),Z4657,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2250 108),Z5829,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2929 57),(R Z7086 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3178,(R (R Z7240 u94 94) u104 104),(R u65 Z32 65)⟩,⟨Z885,Z3866,Z885,Z885⟩,⟨(R u27 Z1571 27),Z5123,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2433,(R Z6317 u104 104),Z2433,Z2433⟩⟩,⟨⟨(R u65 Z437 65),Z3297,(R Z7442 u94 94),(R u65 Z437 65)⟩,⟨(R u85 Z1075 85),Z4240,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨Z1811,Z5293,Z1811,Z1811⟩,⟨(R u116 Z2626 116),(R Z6628 u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3491,(R Z7652 u104 104),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1223,Z4472,Z1223,Z1223⟩,⟨(R u8 Z2021 8),(R Z5615 u100 100),(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2813,Z6995,Z2813,Z2813⟩⟩,⟨⟨Z733,Z3707,Z733,Z733⟩,⟨(R u27 Z1395 27),Z4712,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,Z6044,Z2276,Z2276⟩,⟨Z2946,(R (R Z7118 u71 71) u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3211,Z7297,(R u65 Z68 65)⟩,⟨Z922,Z3922,Z922,Z922⟩,⟨Z1621,Z5158,Z1621,Z1621⟩,⟨(R Z2461 u44 44),Z6458,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨Z486,Z3314,(R Z7466 u104 104),Z486⟩,⟨Z1113,Z4300,Z1113,Z1113⟩,⟨(R u37 Z1883 37),Z5441,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6898 u71 71),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R Z668 u69 69),Z3564,(R Z7688 u94 94),(R Z668 u69 69)⟩,⟨(R Z1253 u72 72),Z4536,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2137,Z5656,Z2137,Z2137⟩,⟨Z2858,(R Z7043 u71 71),Z2858,Z2858⟩⟩,⟨⟨(R Z772 u71 71),Z3752,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1427 91),Z5057,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2332,(R Z6106 u71 71),Z2332,Z2332⟩,⟨(R u121 Z2977 121),(R Z7139 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u100 100),Z3258,(R Z7348 u94 94),(R (R (R u68 Z192 68) u72 72) u100 100)⟩,⟨(R u91 Z970 91),Z4116,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1653 u94 94),Z5180,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2541,Z6492,Z2541,Z2541⟩⟩,⟨⟨(R u27 Z522 27),Z3380,Z7509,(R u27 Z522 27)⟩,⟨Z1155,Z4360,Z1155,Z1155⟩,⟨(R u37 Z1907 37),Z5495,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6926,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z684,Z3599,(R Z7733 u104 104),Z684⟩,⟨Z1329,Z4596,Z1329,Z1329⟩,⟨(R u108 Z2159 108),Z5749,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u116 Z2886 116),(R Z7066 u71 71),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u8 Z791 8),Z3786,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1503,Z5076,Z1503,Z1503⟩,⟨Z2371,(R (R Z6137 u71 71) u104 104),Z2371,Z2371⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7166 u71 71),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z3143 121),Z7205,(R u1 Z13 1)⟩,⟨(R Z827 u72 72),Z3835,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1524,Z5106,Z1524,Z1524⟩,⟨Z2404,Z6246,Z2404,Z2404⟩⟩,⟨⟨(R u8 Z357 8),Z3279,(R Z7426 u104 104),(R u8 Z357 8)⟩,⟨Z1026,Z4192,Z1026,Z1026⟩,⟨Z1755,Z5241,Z1755,Z1755⟩,⟨Z2585,Z6593,Z2585,Z2585⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3443,(R Z7637 u94 94),(R (R Z591 u4 4) u44 44)⟩,⟨(R u8 Z1209 8),Z4428,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1962 37),Z5589,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2792,Z6973,Z2792,Z2792⟩⟩,⟨⟨Z715,Z3656,(R Z7807 u104 104),Z715⟩,⟨(R u91 Z1381 91),Z4669,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2256 108),Z5851,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2933 121),(R Z7092 u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3187,(R Z7249 u104 104),(R u1 Z40 1)⟩,⟨Z898,Z3875,Z898,Z898⟩,⟨(R u91 Z1585 91),Z5129,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2438,Z6338,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z450 65),Z3301,Z7447,(R u65 Z450 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4256,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1819,Z5308,Z1819,Z1819⟩,⟨(R u116 Z2674 116),Z6706,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z621,Z3508,(R Z7662 u104 104),Z621⟩,⟨Z1232,Z4488,Z1232,Z1232⟩,⟨(R u8 Z2031 8),Z5626,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2829,(R Z7010 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z739,Z3715,Z739,Z739⟩,⟨(R u27 Z1399 27),Z4728,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2290 37),(R Z6058 u94 94),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2950 57),(R (R Z7123 u71 71) u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z88,Z3233,Z7304,Z88⟩,⟨Z930,Z4064,Z930,Z930⟩,⟨Z1628,Z5163,Z1628,Z1628⟩,⟨(R u108 Z2467 108),(R Z6464 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z498,Z3319,Z7477,Z498⟩,⟨(R u85 Z1124 85),Z4316,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1890 101),Z5460,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2700,Z6902,Z2700,Z2700⟩⟩,⟨⟨Z672,Z3570,(R Z7694 u94 94),Z672⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4552,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2141 u44 44),Z5689,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2863,(R Z7050 u71 71),Z2863,Z2863⟩⟩,⟨⟨(R Z776 u71 71),Z3757,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1450,Z5062,Z1450,Z1450⟩,⟨Z2345,(R Z6113 u71 71),Z2345,Z2345⟩,⟨(R u121 Z2981 121),(R Z7144 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3263,(R Z7371 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z982 91),Z4128,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1657,Z5188,Z1657,Z1657⟩,⟨(R Z2562 u52 52),(R (R Z6501 u94 94) u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u91 Z546 91),Z3386,(R (R Z7514 u94 94) u104 104),(R u91 Z546 91)⟩,⟨Z1167,Z4368,Z1167,Z1167⟩,⟨(R u37 Z1911 37),Z5508,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2755,(R Z6935 u94 94),Z2755,Z2755⟩⟩,⟨⟨Z688,Z3613,(R Z7742 u104 104),Z688⟩,⟨Z1353,Z4612,Z1353,Z1353⟩,⟨Z2181,(R Z5760 u100 100),Z2181,Z2181⟩,⟨(R u116 Z2892 116),(R (R Z7071 u71 71) u94 94),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u8 Z795 8),Z3810,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1507,Z5085,Z1507,Z1507⟩,⟨Z2376,(R Z6146 u71 71),Z2376,Z2376⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7176,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3158,Z7229,(R u65 Z19 65)⟩,⟨(R u1 Z833 1),Z3854,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1554 27),Z5112,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2418,Z6294,Z2418,Z2418⟩⟩,⟨⟨(R u8 Z367 8),Z3283,Z7432,(R u8 Z367 8)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z4208,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R Z1762 u100 100),Z5246,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2594,(R Z6610 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u68 Z596 68),Z3449,(R Z7642 u94 94),(R u68 Z596 68)⟩,⟨(R u8 Z1213 8),Z4444,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1972 37),Z5599,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2800,Z6979,Z2800,Z2800⟩⟩,⟨⟨(R Z721 u94 94),Z3666,(R Z7815 u104 104),(R Z721 u94 94)⟩,⟨(R u91 Z1385 91),Z4680,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2265 108),Z5871,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2937 121),(R Z7108 u71 71),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3198,(R Z7266 u104 104),(R u1 Z44 1)⟩,⟨Z906,Z3882,Z906,Z906⟩,⟨(R u91 Z1592 91),Z5135,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2445,Z6354,Z2445,Z2445⟩⟩,⟨⟨Z472,Z3305,Z7455,Z472⟩,⟨Z1095,Z4272,Z1095,Z1095⟩,⟨(R u37 Z1873 37),(R Z5381 u100 100),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u116 Z2680 116),(R Z6887 u71 71),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z642,Z3514,Z7673,Z642⟩,⟨Z1240,Z4504,Z1240,Z1240⟩,⟨Z2086,Z5636,Z2086,Z2086⟩,⟨Z2841,(R Z7015 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z751,Z3722,Z751,Z751⟩,⟨(R u27 Z1403 27),Z4935,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),(R Z6070 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2954 57),(R Z7128 u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3240,Z7333,(R u68 (R u65 Z118 65) 68)⟩,⟨Z934,Z4080,Z934,Z934⟩,⟨Z1632,Z5171,Z1632,Z1632⟩,⟨(R u108 Z2474 108),Z6482,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z506,Z3337,Z7486,Z506⟩,⟨(R u85 Z1131 85),Z4328,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1895 101),(R Z5469 u100 100),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2712 37),Z6908,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z676,Z3577,(R (R Z7706 u94 94) u104 104),Z676⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4564 u100 100),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2147 108),(R Z5716 u100 100),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2873,(R Z7056 u71 71),Z2873,Z2873⟩⟩,⟨⟨Z780,Z3763,Z780,Z780⟩,⟨(R Z1473 u21 21),Z5066,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2352,(R Z6123 u71 71),Z2352,Z2352⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7150 u71 71) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨Z293,Z3267,Z7399,Z293⟩,⟨Z1000,Z4144,Z1000,Z1000⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5192,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2568 116),(R Z6522 u94 94),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3413,Z7525,(R u91 Z555 91)⟩,⟨(R u85 Z1175 85),(R Z4384 u100 100),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1915 37),Z5515,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2764,Z6940,Z2764,Z2764⟩⟩,⟨⟨Z692,Z3619,(R Z7747 u104 104),Z692⟩,⟨Z1357,Z4628,Z1357,Z1357⟩,⟨(R u108 Z2197 108),(R Z5773 u100 100),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2900,(R Z7076 u71 71),Z2900,Z2900⟩⟩,⟨⟨Z806,Z3816,Z806,Z806⟩,⟨Z1511,Z5089,Z1511,Z1511⟩,⟨Z2380,(R Z6161 u71 71),Z2380,Z2380⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7180 u104 104),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3173,Z7235,(R u65 Z25 65)⟩,⟨(R u65 Z866 65),Z3861,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1564 27),Z5116,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2429,(R Z6308 u94 94),Z2429,Z2429⟩⟩,⟨⟨Z406,Z3291,(R (R Z7436 u94 94) u104 104),Z406⟩,⟨(R u116 (R u68 Z1035 68) 116),Z4227,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨Z1787,Z5267,Z1787,Z1787⟩,⟨(R Z2619 u52 52),(R Z6621 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u108 Z604 108),Z3464,Z7647,(R u108 Z604 108)⟩,⟨(R u8 Z1218 8),Z4460,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1996 101),Z5607,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2804,(R (R Z6984 u94 94) u104 104),Z2804,Z2804⟩⟩,⟨⟨Z725,Z3690,Z725,Z725⟩,⟨(R u91 Z1390 91),Z4696,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2272 108),(R Z6032 u71 71),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2942 121),(R Z7113 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3207 u94 94),(R Z7271 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨Z911,Z3886,Z911,Z911⟩,⟨Z1606,Z5146,Z1606,Z1606⟩,⟨Z2455,Z6393,Z2455,Z2455⟩⟩,⟨⟨Z481,Z3310,Z7460,Z481⟩,⟨Z1109,Z4287,Z1109,Z1109⟩,⟨(R u37 Z1878 37),Z5432,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u116 Z2688 116),(R Z6892 u71 71),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z650,Z3543,Z7681,Z650⟩,⟨Z1249,Z4520,Z1249,Z1249⟩,⟨Z2124,Z5647,Z2124,Z2124⟩,⟨Z2854,(R Z7038 u71 71),Z2854,Z2854⟩⟩,⟨⟨Z760,Z3746,Z760,Z760⟩,⟨(R u91 Z1423 91),Z5010,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z6090,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2973 121),(R Z7134 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3247,Z7342,(R (R u68 Z188 68) u72 72)⟩,⟨(R u27 Z945 27),Z4100,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1649,Z5175,Z1649,Z1649⟩,⟨(R u57 Z2490 57),Z6488,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z510,Z3373,Z7503,Z510⟩,⟨Z1140,Z4344,Z1140,Z1140⟩,⟨(R u101 Z1901 101),Z5487,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2734 101),Z6920,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z680,Z3591,(R (R Z7711 u94 94) u104 104),Z680⟩,⟨Z1319,(R Z4580 u100 100),Z1319,Z1319⟩,⟨(R u108 Z2155 108),Z5736,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2880 u52 52),(R (R Z7060 u71 71) u104 104),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u8 Z786 8),Z3780,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u85 Z1493 85),Z5071,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2358,(R Z6130 u71 71),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7161 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3271,(R Z7403 u104 104),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4160,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5221,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2574,(R Z6538 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z565,Z3420,(R Z7540 u104 104),Z565⟩,⟨Z1183,Z4400,Z1183,Z1183⟩,⟨(R u101 Z1939 101),Z5529,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2774,Z6945,Z2774,Z2774⟩⟩,⟨⟨Z699,Z3635,(R Z7771 u104 104),Z699⟩,⟨(R u27 Z1365 27),Z4648,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2203 108),(R Z5784 u100 100),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2917 57),(R Z7081 u71 71),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z813,Z3822,Z813,Z813⟩,⟨Z1515,Z5095,Z1515,Z1515⟩,⟨Z2385,Z6186,Z2385,Z2385⟩,⟨(R u57 Z3116 57),(R Z7191 u94 94),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3137 121),Z7197,(R u1 Z9 1)⟩,⟨(R Z824 u72 72),Z3829,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1520,Z5101,Z1520,Z1520⟩,⟨Z2394,Z6222,Z2394,Z2394⟩⟩,⟨⟨Z326,Z3276,(R Z7423 u94 94),Z326⟩,⟨(R u68 Z1021 68),Z4180,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1734,(R Z5237 u100 100),Z1734,Z1734⟩,⟨(R u116 Z2581 116),Z6564,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z588 u44 44),Z3437,(R Z7633 u94 94),(R Z588 u44 44)⟩,⟨(R u8 Z1204 8),Z4416,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1959 37),Z5582,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2779,Z6956,Z2779,Z2779⟩⟩,⟨⟨Z708,Z3644,(R Z7803 u104 104),Z708⟩,⟨(R u91 Z1378 91),Z4660,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2252 108),Z5847,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2930 121),(R (R Z7087 u71 71) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3180,(R Z7242 u94 94),(R u65 Z33 65)⟩,⟨Z892,Z3868,Z892,Z892⟩,⟨(R u27 Z1572 27),Z5125,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2434,(R Z6318 u104 104),Z2434,Z2434⟩⟩,⟨⟨(R u65 Z441 65),Z3298,(R Z7443 u94 94),(R u65 Z441 65)⟩,⟨(R u85 Z1077 85),Z4244,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1813 u100 100),Z5294,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2627 116),Z6662,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u108 Z610 108),Z3493,Z7657,(R u108 Z610 108)⟩,⟨Z1228,(R Z4476 u100 100),Z1228,Z1228⟩,⟨(R u8 Z2027 8),(R Z5616 u100 100),(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2815,Z6998,Z2815,Z2815⟩⟩,⟨⟨Z735,Z3708,Z735,Z735⟩,⟨(R u27 Z1396 27),Z4716,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2278 37),Z6046,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2947 57),(R (R Z7119 u71 71) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3219,Z7298,(R u65 Z69 65)⟩,⟨Z924,Z4052,Z924,Z924⟩,⟨Z1622,Z5159,Z1622,Z1622⟩,⟨(R u108 Z2462 108),(R Z6461 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z488,Z3315,(R Z7467 u104 104),Z488⟩,⟨Z1114,Z4304,Z1114,Z1114⟩,⟨(R u37 Z1885 37),Z5442,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6899 u71 71),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R Z669 u69 69),Z3566,(R (R Z7689 u94 94) u104 104),(R Z669 u69 69)⟩,⟨Z1254,Z4540,Z1254,Z1254⟩,⟨(R Z2138 u44 44),Z5659,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2859,(R Z7044 u71 71),Z2859,Z2859⟩⟩,⟨⟨Z773,Z3754,Z773,Z773⟩,⟨(R u91 Z1428 91),Z5058,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2336,(R Z6109 u71 71),Z2336,Z2336⟩,⟨(R u121 Z2978 121),(R Z7140 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u100 100),Z3259,(R Z7354 u104 104),(R (R (R u68 Z193 68) u72 72) u100 100)⟩,⟨(R u91 Z971 91),Z4120,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1654 u94 94),Z5181,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2548,(R Z6493 u94 94),Z2548,Z2548⟩⟩,⟨⟨(R u27 Z531 27),Z3382,Z7510,(R u27 Z531 27)⟩,⟨Z1156,Z4363,Z1156,Z1156⟩,⟨(R u37 Z1908 37),Z5497,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6930,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z685,Z3602,Z7735,Z685⟩,⟨Z1330,Z4600,Z1330,Z1330⟩,⟨Z2161,Z5750,Z2161,Z2161⟩,⟨Z2887,(R Z7067 u71 71),Z2887,Z2887⟩⟩,⟨⟨(R u8 Z792 8),Z3787,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1504,Z5079,Z1504,Z1504⟩,⟨Z2373,(R (R Z6138 u71 71) u104 104),Z2373,Z2373⟩,⟨(R Z3074 u52 52),(R Z7170 u71 71),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3144 121),(R Z7207 u104 104),(R u1 Z15 1)⟩,⟨(R Z828 u72 72),Z3837,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1525,Z5107,Z1525,Z1525⟩,⟨Z2406,(R Z6262 u104 104),Z2406,Z2406⟩⟩,⟨⟨(R u8 Z361 8),Z3280,Z7428,(R u8 Z361 8)⟩,⟨(R u68 Z1027 68),Z4196,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R Z1759 u100 100),Z5242,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2586,Z6596,Z2586,Z2586⟩⟩,⟨⟨Z592,Z3445,(R Z7638 u94 94),Z592⟩,⟨Z1210,(R Z4432 u100 100),Z1210,Z1210⟩,⟨(R u37 Z1969 37),Z5591,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2793,(R Z6974 u104 104),Z2793,Z2793⟩⟩,⟨⟨(R Z718 u94 94),Z3661,(R Z7809 u104 104),(R Z718 u94 94)⟩,⟨(R u91 Z1382 91),Z4671,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2259 108),Z5859,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2934 121),(R Z7093 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3192,Z7251,(R u1 Z41 1)⟩,⟨Z901,Z3879,Z901,Z901⟩,⟨(R u91 Z1586 91),Z5131,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2439,Z6340,Z2439,Z2439⟩⟩,⟨⟨Z455,Z3302,Z7450,Z455⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4260,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5309,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u116 Z2675 116),(R Z6884 u71 71),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z634,Z3509,(R Z7664 u104 104),Z634⟩,⟨Z1234,Z4492,Z1234,Z1234⟩,⟨Z2032,Z5632,Z2032,Z2032⟩,⟨Z2830,(R Z7011 u104 104),Z2830,Z2830⟩⟩,⟨⟨Z742,Z3716,Z742,Z742⟩,⟨(R u27 Z1400 27),Z4732,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),(R Z6060 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2951 57),(R (R Z7125 u71 71) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3234,Z7305,(R u1 Z101 1)⟩,⟨Z931,Z4068,Z931,Z931⟩,⟨Z1629,Z5164,Z1629,Z1629⟩,⟨(R u108 Z2468 108),Z6470,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z499,Z3321,Z7478,Z499⟩,⟨(R u85 Z1125 85),Z4319,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1891 101),Z5462,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2703 37),Z6905,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z673,Z3572,(R Z7695 u94 94),Z673⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4556 u100 100),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2143 u44 44),Z5691,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2867,(R Z7051 u71 71),Z2867,Z2867⟩⟩,⟨⟨Z777,Z3759,Z777,Z777⟩,⟨Z1457,(R Z5063 u100 100),Z1457,Z1457⟩,⟨Z2348,(R Z6114 u71 71),Z2348,Z2348⟩,⟨(R u121 Z2982 121),(R (R Z7146 u71 71) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨Z247,Z3264,(R Z7372 u104 104),Z247⟩,⟨Z985,Z4132,Z985,Z985⟩,⟨(R Z1658 u94 94),Z5189,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2563 u52 52),(R (R Z6502 u94 94) u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u91 Z548 91),Z3388,(R Z7517 u94 94),(R u91 Z548 91)⟩,⟨(R Z1169 u21 21),Z4372,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1912 37),Z5510,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2758,Z6936,Z2758,Z2758⟩⟩,⟨⟨Z689,Z3614,(R Z7743 u104 104),Z689⟩,⟨(R Z1354 u94 94),Z4616,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2193 u44 44),(R Z5767 u100 100),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2894,(R Z7072 u71 71),Z2894,Z2894⟩⟩,⟨⟨Z796,Z3811,Z796,Z796⟩,⟨Z1508,Z5086,Z1508,Z1508⟩,⟨Z2377,(R Z6150 u71 71),Z2377,Z2377⟩,⟨(R u116 (R u108 Z3095 108) 116),(R Z7177 u94 94),(R u116 (R u108 Z3095 108) 116),(R u116 (R u108 Z3095 108) 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3160,(R Z7230 u104 104),(R u65 Z21 65)⟩,⟨(R u1 Z840 1),Z3858,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1558 27),Z5113,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2424,Z6302,Z2424,Z2424⟩⟩,⟨⟨(R u8 Z368 8),Z3284,Z7433,(R u8 Z368 8)⟩,⟨(R u68 Z1032 68),Z4212,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1763,Z5261,Z1763,Z1763⟩,⟨(R Z2615 u52 52),(R Z6612 u104 104),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R u108 Z598 108),Z3452,Z7643,(R u108 Z598 108)⟩,⟨(R u8 Z1215 8),Z4448,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1973 37),Z5601,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2801,Z6980,Z2801,Z2801⟩⟩,⟨⟨(R Z722 u94 94),Z3668,(R Z7816 u104 104),(R Z722 u94 94)⟩,⟨(R u91 Z1387 91),Z4684,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2268 108),Z5872,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2939 121),(R Z7109 u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3201,(R Z7267 u104 104),(R u1 Z45 1)⟩,⟨Z908,Z3883,Z908,Z908⟩,⟨(R u91 Z1596 91),Z5136,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2449,(R Z6358 u94 94),Z2449,Z2449⟩⟩,⟨⟨Z475,Z3306,Z7456,Z475⟩,⟨Z1106,(R Z4276 u100 100),Z1106,Z1106⟩,⟨(R u37 Z1874 37),Z5414,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u116 Z2682 116),(R Z6889 u71 71),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z643,Z3515,Z7675,Z643⟩,⟨Z1242,Z4508,Z1242,Z1242⟩,⟨(R u121 Z2093 121),Z5637,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2842,Z7024,Z2842,Z2842⟩⟩,⟨⟨Z753,Z3742,Z753,Z753⟩,⟨(R u27 Z1404 27),Z4984,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),(R Z6071 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2955 57),(R (R Z7129 u71 71) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3241,(R Z7335 u104 104),(R u65 Z129 65)⟩,⟨Z935,(R Z4084 u100 100),Z935,Z935⟩,⟨Z1640,Z5172,Z1640,Z1640⟩,⟨Z2477,Z6484,Z2477,Z2477⟩⟩,⟨⟨Z507,Z3339,Z7487,Z507⟩,⟨Z1133,(R Z4332 u100 100),Z1133,Z1133⟩,⟨(R u101 Z1896 101),(R Z5471 u100 100),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2714 37),(R Z6909 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z677,Z3578,(R (R Z7707 u94 94) u104 104),Z677⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4568 u100 100),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2148,Z5723,Z2148,Z2148⟩,⟨Z2874,(R (R Z7057 u71 71) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z782 8),Z3764,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u85 Z1487 85),Z5067,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2353,(R Z6124 u71 71),Z2353,Z2353⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7151 u71 71) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3268,(R Z7400 u94 94),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1010 u4 4),Z4148,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5209,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2570 116),(R Z6525 u94 94),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3415,Z7526,(R u91 Z557 91)⟩,⟨(R u85 Z1176 85),Z4388,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1936 101),Z5517,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2766,Z6941,Z2766,Z2766⟩⟩,⟨⟨Z694,Z3620,Z7756,Z694⟩,⟨(R Z1358 u94 94),Z4636,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2198 108),(R Z5775 u100 100),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u116 Z2903 116),(R Z7077 u71 71),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z807,Z3817,Z807,Z807⟩,⟨Z1512,Z5090,Z1512,Z1512⟩,⟨Z2381,(R Z6162 u71 71),Z2381,Z2381⟩,⟨Z3105,Z7182,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3174,Z7237,(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3862,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1565 27),Z5119,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2430,Z6310,Z2430,Z2430⟩⟩,⟨⟨(R u1 Z411 1),Z3292,(R Z7438 u94 94),(R u1 Z411 1)⟩,⟨(R u85 Z1070 85),Z4228,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1788,(R Z5270 u100 100),Z1788,Z1788⟩,⟨(R u116 Z2621 116),(R Z6622 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u68 Z605 68),Z3465,Z7649,(R u68 Z605 68)⟩,⟨Z1219,Z4463,Z1219,Z1219⟩,⟨(R u101 Z1998 101),(R Z5610 u100 100),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2805,(R Z6986 u94 94),Z2805,Z2805⟩⟩,⟨⟨Z726,Z3691,Z726,Z726⟩,⟨(R u91 Z1392 91),Z4700,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z6041,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 Z2943 121),(R Z7115 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3208 u94 94),Z7293,(R u68 (R u65 Z65 65) 68)⟩,⟨Z914,Z3888,Z914,Z914⟩,⟨Z1609,Z5147,Z1609,Z1609⟩,⟨(R Z2457 u44 44),(R Z6450 u94 94),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z482,Z3311,(R Z7462 u104 104),Z482⟩,⟨Z1110,Z4288,Z1110,Z1110⟩,⟨(R u37 Z1879 37),Z5436,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u116 Z2691 116),(R (R Z6893 u71 71) u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z656,Z3546,Z7685,Z656⟩,⟨(R Z1250 u72 72),Z4524,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2126,Z5648,Z2126,Z2126⟩,⟨Z2855,(R Z7039 u71 71),Z2855,Z2855⟩⟩,⟨⟨Z763,Z3747,Z763,Z763⟩,⟨(R u91 Z1424 91),(R Z5020 u100 100),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z6093,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2974 121),(R Z7135 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),Z3251,(R Z7343 u94 94),(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨(R u27 Z954 27),Z4104,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1650,Z5176,Z1650,Z1650⟩,⟨(R u121 Z2516 121),Z6489,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z511,Z3375,(R Z7504 u104 104),Z511⟩,⟨(R Z1147 u94 94),Z4348,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5488,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6921 u94 94),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z681,Z3593,(R Z7718 u94 94),Z681⟩,⟨Z1321,(R Z4584 u100 100),Z1321,Z1321⟩,⟨(R u108 Z2156 108),Z5737,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z2881 u52 52),(R Z7062 u71 71),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z787,Z3782,Z787,Z787⟩,⟨(R Z1496 u94 94),Z5072,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2367,(R Z6132 u71 71),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7162 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3272,Z7405,(R Z298 u69 69)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4164,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5222,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2577,(R Z6540 u104 104),Z2577,Z2577⟩⟩,⟨⟨Z566,Z3432,(R Z7541 u104 104),Z566⟩,⟨(R u85 Z1187 85),Z4404,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1940 101),Z5536,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2775,Z6947,Z2775,Z2775⟩⟩,⟨⟨Z701,Z3637,(R Z7773 u104 104),Z701⟩,⟨(R u27 Z1371 27),Z4652,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2205 108),(R Z5785 u100 100),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2923 57),(R Z7083 u71 71),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z815,Z3823,Z815,Z815⟩,⟨Z1516,Z5096,Z1516,Z1516⟩,⟨Z2388,Z6194,Z2388,Z2388⟩,⟨(R u57 Z3118 57),Z7192,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3138 121),Z7199,(R u1 Z10 1)⟩,⟨(R Z825 u72 72),Z3830,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1521,Z5103,Z1521,Z1521⟩,⟨Z2401,Z6224,Z2401,Z2401⟩⟩,⟨⟨(R u8 Z355 8),Z3277,Z7424,(R u8 Z355 8)⟩,⟨(R u116 Z1022 116),Z4184,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1735,Z5239,Z1735,Z1735⟩,⟨(R u116 Z2582 116),(R Z6570 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3439,(R Z7634 u94 94),(R (R Z589 u4 4) u44 44)⟩,⟨Z1206,Z4420,Z1206,Z1206⟩,⟨(R u37 Z1960 37),Z5583,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2786,(R Z6971 u94 94),Z2786,Z2786⟩⟩,⟨⟨Z710,Z3651,(R Z7805 u104 104),Z710⟩,⟨(R u91 Z1379 91),Z4664,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2253 108),Z5848,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2931 121),(R Z7089 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3181,(R Z7243 u94 94),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3873,Z894,Z894⟩,⟨(R u91 Z1580 91),Z5126,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2435,(R Z6320 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z443 65),Z3299,Z7444,(R u65 Z443 65)⟩,⟨(R u85 Z1083 85),Z4248,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1814 u100 100),Z5296,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2630 116),Z6665,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3495,Z7659,(R u108 (R u68 Z611 68) 108)⟩,⟨Z1229,Z4480,Z1229,Z1229⟩,⟨(R u8 Z2029 8),Z5619,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2824,Z6999,Z2824,Z2824⟩⟩,⟨⟨Z737,Z3712,Z737,Z737⟩,⟨(R u27 Z1397 27),Z4720,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2285 37),Z6054,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2948 57),(R (R (R Z7120 u71 71) u94 94) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3225,(R Z7299 u104 104),(R u65 Z70 65)⟩,⟨Z926,Z4056,Z926,Z926⟩,⟨Z1626,Z5161,Z1626,Z1626⟩,⟨Z2464,(R Z6462 u104 104),Z2464,Z2464⟩⟩,⟨⟨Z496,Z3316,Z7474,Z496⟩,⟨Z1115,Z4308,Z1115,Z1115⟩,⟨(R u37 Z1888 37),Z5443,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z6900 u71 71),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R Z670 u69 69),Z3568,(R Z7691 u94 94),(R Z670 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4544,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2139 u44 44),Z5661,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2861,(R (R Z7045 u71 71) u104 104),Z2861,Z2861⟩⟩,⟨⟨(R Z774 u71 71),Z3755,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1429 91),Z5059,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2341,(R Z6110 u71 71),Z2341,Z2341⟩,⟨(R u121 Z2979 121),(R Z7142 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3260,Z7356,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z977 91),Z4123,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1655 u94 94),Z5182,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2551,(R Z6494 u94 94),Z2551,Z2551⟩⟩,⟨⟨(R u91 Z541 91),Z3384,Z7511,(R u91 Z541 91)⟩,⟨Z1157,Z4364,Z1157,Z1157⟩,⟨(R u37 Z1909 37),Z5504,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6932,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z686,Z3603,Z7738,Z686⟩,⟨Z1331,Z4604,Z1331,Z1331⟩,⟨Z2168,Z5751,Z2168,Z2168⟩,⟨Z2889,(R Z7068 u71 71),Z2889,Z2889⟩⟩,⟨⟨Z793,Z3789,Z793,Z793⟩,⟨Z1505,Z5081,Z1505,Z1505⟩,⟨Z2374,(R (R Z6139 u71 71) u104 104),Z2374,Z2374⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7171 u71 71),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3150 121),(R Z7227 u94 94),(R u1 Z16 1)⟩,⟨(R Z829 u72 72),Z3841,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1526,Z5108,Z1526,Z1526⟩,⟨Z2408,Z6285,Z2408,Z2408⟩⟩,⟨⟨(R u8 Z362 8),Z3281,Z7429,(R u8 Z362 8)⟩,⟨(R u116 Z1028 116),Z4200,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1760 u100 100),Z5243,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2587,(R Z6606 u104 104),Z2587,Z2587⟩⟩,⟨⟨(R u68 Z593 68),Z3446,(R Z7640 u94 94),(R u68 Z593 68)⟩,⟨(R u8 Z1211 8),Z4436,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1970 37),Z5594,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2794,Z6976,Z2794,Z2794⟩⟩,⟨⟨Z719,Z3663,(R Z7810 u104 104),Z719⟩,⟨(R u91 Z1383 91),Z4672,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2261 108),Z5869,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2935 121),(R Z7094 u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3195,Z7252,(R u1 Z42 1)⟩,⟨Z904,Z3880,Z904,Z904⟩,⟨(R u91 Z1590 91),Z5132,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2443,Z6341,Z2443,Z2443⟩⟩,⟨⟨Z459,Z3303,Z7451,Z459⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4264,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),Z5312,(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨(R u116 Z2677 116),(R Z6885 u71 71),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z639,Z3510,(R Z7665 u104 104),Z639⟩,⟨Z1236,Z4496,Z1236,Z1236⟩,⟨(R u57 Z2067 57),Z5634,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2837,(R Z7013 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z747,Z3719,Z747,Z747⟩,⟨(R u27 Z1401 27),Z4906,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),Z6062,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2952 57),(R (R Z7126 u71 71) u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3236,(R Z7312 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z932,Z4072,Z932,Z932⟩,⟨Z1630,Z5165,Z1630,Z1630⟩,⟨Z2471,Z6474,Z2471,Z2471⟩⟩,⟨⟨Z501,Z3323,Z7481,Z501⟩,⟨(R u85 Z1127 85),Z4320,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1892 101),Z5463,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2706 37),(R Z6906 u94 94),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z674,Z3574,(R Z7696 u94 94),Z674⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4560 u100 100),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2144 108),Z5702,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2868,(R Z7052 u71 71),Z2868,Z2868⟩⟩,⟨⟨Z778,Z3760,Z778,Z778⟩,⟨(R Z1469 u21 21),Z5064,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2350,(R Z6121 u71 71),Z2350,Z2350⟩,⟨Z2998,(R (R Z7147 u71 71) u104 104),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3265,(R Z7375 u104 104),(R u8 Z261 8)⟩,⟨Z989,Z4136,Z989,Z989⟩,⟨Z1659,Z5190,Z1659,Z1659⟩,⟨(R Z2565 u52 52),(R (R Z6503 u94 94) u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3390,(R Z7519 u94 94),(R u91 Z550 91)⟩,⟨(R Z1170 u21 21),Z4376,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1913 37),(R Z5511 u100 100),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2760,Z6937,Z2760,Z2760⟩⟩,⟨⟨Z690,Z3615,(R Z7745 u104 104),Z690⟩,⟨(R Z1355 u94 94),Z4620,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2194 u44 44),(R Z5770 u100 100),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u116 Z2896 116),(R Z7073 u71 71),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u8 Z797 8),Z3813,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1509,Z5087,Z1509,Z1509⟩,⟨Z2378,(R Z6152 u71 71),Z2378,Z2378⟩,⟨(R u116 Z3096 116),Z7178,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3169,Z7232,(R u65 Z22 65)⟩,⟨(R u65 Z859 65),Z3859,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),Z5114,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2427,Z6304,Z2427,Z2427⟩⟩,⟨⟨(R u8 Z369 8),Z3285,(R Z7434 u94 94),(R u8 Z369 8)⟩,⟨(R u116 Z1033 116),(R Z4216 u100 100),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1765,Z5262,Z1765,Z1765⟩,⟨(R Z2616 u52 52),(R Z6618 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3456,(R Z7644 u104 104),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1216,Z4452,Z1216,Z1216⟩,⟨(R u37 Z1974 37),Z5604,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2802,Z6981,Z2802,Z2802⟩⟩,⟨⟨(R Z723 u94 94),Z3670,(R Z7817 u104 104),(R Z723 u94 94)⟩,⟨(R u91 Z1388 91),Z4688,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z5882 u71 71),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u121 Z2940 121),(R (R Z7110 u71 71) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3205,(R Z7269 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨Z909,Z3884,Z909,Z909⟩,⟨(R u91 Z1597 91),Z5137,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2450,(R Z6370 u104 104),Z2450,Z2450⟩⟩,⟨⟨Z478,Z3308,Z7458,Z478⟩,⟨Z1107,Z4280,Z1107,Z1107⟩,⟨(R u37 Z1875 37),Z5430,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u116 Z2684 116),(R (R Z6890 u71 71) u94 94),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z644,Z3539,Z7677,Z644⟩,⟨Z1245,Z4512,Z1245,Z1245⟩,⟨Z2112,Z5641,Z2112,Z2112⟩,⟨Z2850,Z7029,Z2850,Z2850⟩⟩,⟨⟨Z754,Z3743,Z754,Z754⟩,⟨(R u91 Z1421 91),Z4987,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),(R Z6072 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2956 57),(R Z7131 u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3245,Z7337,(R u68 Z175 68)⟩,⟨Z936,Z4088,Z936,Z936⟩,⟨Z1641,Z5173,Z1641,Z1641⟩,⟨(R u108 Z2480 108),Z6485,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z508,Z3341,(R Z7501 u94 94),Z508⟩,⟨Z1134,Z4336,Z1134,Z1134⟩,⟨(R u101 Z1898 101),(R Z5472 u100 100),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2729 101),Z6911,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z678,Z3579,(R (R Z7709 u94 94) u104 104),Z678⟩,⟨Z1307,(R Z4572 u100 100),Z1307,Z1307⟩,⟨Z2150,Z5734,Z2150,Z2150⟩,⟨Z2875,(R Z7058 u71 71),Z2875,Z2875⟩⟩,⟨⟨Z783,Z3775,Z783,Z783⟩,⟨(R u85 Z1488 85),Z5069,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2354,(R (R Z6125 u71 71) u94 94),Z2354,Z2354⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7158 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3269,Z7401,(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1011 u52 52),(R Z4152 u100 100),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5214,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2571 116),(R Z6528 u94 94),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3417,Z7528,(R u91 Z558 91)⟩,⟨(R u85 Z1178 85),Z4392,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1937 101),Z5518,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2768,Z6943,Z2768,Z2768⟩⟩,⟨⟨Z695,Z3632,Z7766,Z695⟩,⟨(R u27 Z1363 27),Z4640,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2200 108),(R Z5778 u100 100),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R Z2909 u104 104),(R Z7079 u71 71),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z809,Z3818,Z809,Z809⟩,⟨Z1513,Z5091,Z1513,Z1513⟩,⟨Z2382,(R Z6165 u71 71),Z2382,Z2382⟩,⟨(R u57 Z3106 57),Z7188,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3175,(R Z7238 u94 94),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3863,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1566 27),Z5120,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2431,Z6312,Z2431,Z2431⟩⟩,⟨⟨(R u1 Z417 1),Z3293,(R Z7439 u94 94),(R u1 Z417 1)⟩,⟨(R u85 Z1072 85),Z4232,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1791,(R Z5276 u100 100),Z1791,Z1791⟩,⟨(R u116 Z2623 116),(R Z6624 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3488,Z7650,(R u108 (R u68 Z606 68) 108)⟩,⟨(R u8 Z1220 8),Z4464,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5613 u100 100),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2806,(R Z6987 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z728,Z3694,Z728,Z728⟩,⟨(R u91 Z1393 91),Z4704,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6042,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 Z2944 121),(R Z7116 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3209 u94 94),Z7295,(R u65 Z66 65)⟩,⟨Z920,Z3890,Z920,Z920⟩,⟨Z1615,(R Z5153 u100 100),Z1615,Z1615⟩,⟨(R Z2458 u44 44),(R Z6452 u94 94),(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨Z484,Z3312,(R Z7463 u104 104),Z484⟩,⟨Z1111,Z4292,Z1111,Z1111⟩,⟨(R u37 Z1880 37),Z5439,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6895 u71 71),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R Z665 u69 69),Z3550,Z7686,(R Z665 u69 69)⟩,⟨(R Z1251 u72 72),Z4528,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2134,Z5649,Z2134,Z2134⟩,⟨Z2856,(R Z7041 u71 71),Z2856,Z2856⟩⟩,⟨⟨Z766,Z3749,Z766,Z766⟩,⟨(R u91 Z1425 91),Z5052,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z6096,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2975 121),(R Z7136 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z3252,(R (R Z7345 u94 94) u104 104),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨(R u91 Z964 91),Z4108,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1651,Z5177,Z1651,Z1651⟩,⟨(R u121 Z2519 121),Z6490,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z512,Z3376,Z7506,Z512⟩,⟨Z1148,Z4352,Z1148,Z1148⟩,⟨Z1905,Z5490,Z1905,Z1905⟩,⟨(R u101 Z2738 101),Z6922,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z682,Z3595,(R Z7724 u94 94),Z682⟩,⟨Z1324,(R Z4588 u100 100),Z1324,Z1324⟩,⟨(R u108 Z2157 108),Z5747,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z2884 u52 52),(R Z7063 u71 71),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u8 Z788 8),Z3783,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1501,Z5073,Z1501,Z1501⟩,⟨Z2368,(R Z6134 u71 71),Z2368,Z2368⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7164 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3273,Z7406,(R u8 Z308 8)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4168,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5231,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2578 116),Z6552,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z577,Z3433,(R Z7543 u104 104),Z577⟩,⟨(R u85 Z1189 85),Z4407,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1941 101),(R Z5547 u100 100),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2776,(R Z6948 u94 94),Z2776,Z2776⟩⟩,⟨⟨Z702,Z3639,(R Z7774 u104 104),Z702⟩,⟨(R u27 Z1372 27),Z4655,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2214,(R Z5787 u100 100),Z2214,Z2214⟩,⟨(R u57 Z2924 57),(R (R Z7084 u71 71) u94 94),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z816,Z3824,Z816,Z816⟩,⟨Z1517,Z5098,Z1517,Z1517⟩,⟨Z2389,(R Z6202 u104 104),Z2389,Z2389⟩,⟨(R u57 Z3124 57),Z7193,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44483 ok44483)
