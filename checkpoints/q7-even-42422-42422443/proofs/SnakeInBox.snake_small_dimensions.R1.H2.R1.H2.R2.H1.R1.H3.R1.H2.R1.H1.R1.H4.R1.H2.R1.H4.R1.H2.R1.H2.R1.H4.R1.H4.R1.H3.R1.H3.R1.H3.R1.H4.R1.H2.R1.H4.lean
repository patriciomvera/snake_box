import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s40633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178789) (lf 1044913185855356942) (lf 155653)) (node (lf 87046200935750735069642768) (lf 1116994971229945914) (lf 999900278654746680) (lf 87046200935750735069642768)) (node (lf 13758980291) (lf 1117018059967332396) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280644) (lf 124804502372372) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812062219) (lf 3244369) (lf 8117414150532183326740) (lf 1812062219)) (node (lf 11068532865973856010252) (lf 819741997224149020) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 131406606491791) (lf 9150548929844295155764) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389501029) (lf 1022424878693253158) (lf 8389501029) (lf 8389501029))) (node (node (lf 810731505810817156) (lf 3506559) (lf 7969930271034297679894) (lf 810731505810817156)) (node (lf 31339772813353) (lf 1035941170838618140) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553853078) (lf 9150593969139103825978) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007221) (lf 7674485122781442850828) (lf 2007221) (lf 2007221))) (node (node (lf 33537051025421) (lf 138547391594540) (lf 882793492458749984) (lf 33537051025421)) (node (lf 13356277955) (lf 8486421095098641645598) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 9150612004428334268512) (lf 123710025162959) (lf 123710025162959)) (node (lf 8523849825) (lf 8191201122429109239820) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1204359) (lf 3457327) (lf 7231799298206673846292) (lf 1204359)) (node (lf 12013854883) (lf 1135019265344110668) (lf 8117459208518689669180) (lf 12013854883)) (node (lf 51132458639373) (lf 963870381587218478) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407277777095) (lf 1022424877619511318) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42334217805837) (lf 3473761) (lf 8191345242015231868948) (lf 42334217805837)) (node (lf 12282388643) (lf 117653515894812) (lf 12282388643) (lf 12282388643)) (node (lf 14027448521) (lf 8264979114614571089974) (lf 14027448521) (lf 14027448521)) (node (lf 8523735119) (lf 103360737296444) (lf 8523735119) (lf 8523735119))) (node (node (lf 6715326495144419672198) (lf 117656804573212) (lf 738675005445144602) (lf 6715326495144419672198)) (node (lf 1531963) (lf 1135032458745249820) (lf 1531963) (lf 1531963)) (node (lf 136903762043033) (lf 8486466156383682871372) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783975) (lf 6124994649384040972300) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302559) (lf 136348368306222) (lf 8560226086891635212320) (lf 1302559)) (node (lf 15369609413) (lf 8486529181489698734110) (lf 15369609413) (lf 15369609413)) (node (lf 9371954918370892693662) (lf 9372081032898448162936) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3178761) (lf 5903624714399380570126) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3440955) (lf 6789122476433113088020) (lf 1351813)) (node (lf 56628003282983) (lf 1026943869269082208) (lf 990906273405468734) (lf 56628003282983)) (node (lf 130306155323533) (lf 1144027563506122798) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751456828358694338600) (lf 1022435873004388378) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81605370723245044522893318) (lf 3228009) (lf 7674566193072293806102) (lf 81605370723245044522893318)) (node (lf 99517816152213) (lf 139646432821276) (lf 99517816152213) (lf 99517816152213)) (node (lf 134155184308420) (lf 9150548930943806783542) (lf 134155184308420) (lf 134155184308420)) (node (lf 130857723298000) (lf 124807857881150) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10268893333) (lf 819742002525945886) (lf 936833390257618970) (lf 10268893333)) (node (lf 33539064504365) (lf 1134993975837818910) (lf 33539064504365) (lf 33539064504365)) (node (lf 14765605018) (lf 9372081008709192351820) (lf 14765605018) (lf 14765605018)) (node (lf 136905641238713) (lf 6125039685380314759180) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52231030431771) (lf 1026919680013271092) (lf 8117414159328276348964) (lf 52231030431771)) (node (lf 127008023109831) (lf 1008905279020367916) (lf 127008023109831) (lf 127008023109831)) (node (lf 6510321697) (lf 1022431474018287628) (lf 6510321697) (lf 6510321697)) (node (lf 3326223) (lf 8191029986742780477454) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598033) (lf 3293511) (lf 747678906165018644) (lf 598033)) (node (lf 7046766631) (lf 1135032459349426276) (lf 8560289168072744091736) (lf 7046766631)) (node (lf 52232104501263) (lf 8486322028001467220020) (lf 52232104501263) (lf 52232104501263)) (node (lf 909355) (lf 1044959918857977888) (lf 909355) (lf 909355))) (node (node (lf 1812127763) (lf 3424633) (lf 828744798969462806) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 963872580610506780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 8486421110491804434490) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 1022435876628267088) (lf 2007157) (lf 2007157))) (node (node (lf 10404224882845061103626) (lf 8925855788) (lf 7231871362397781671968) (lf 10404224882845061103626)) (node (lf 34638576148511) (lf 9371756724247253647390) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690001999) (lf 9372081009808703979598) (lf 53332690001999) (lf 53332690001999)) (node (lf 139104597409980) (lf 8191093036038052151308) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 122606218076311) (lf 1035927978913873974) (lf 891803990382592038) (lf 122606218076311)) (node (lf 7047159881) (lf 1008918473160097836) (lf 7047159881) (lf 7047159881)) (node (lf 1013431976714764496) (lf 124804099719182) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277083) (lf 8560009904213916385294) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548871) (lf 3326245) (lf 8560181040999756775438) (lf 548871)) (node (lf 10625756950164750401552) (lf 1144016568994218042) (lf 8191327247407931654200) (lf 10625756950164750401552)) (node (lf 1695947) (lf 1135033558256893996) (lf 1695947) (lf 1695947)) (node (lf 134705812644005) (lf 1022435872601735188) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624254603) (lf 3424599) (lf 936830091722735636) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 963857187447488540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297806) (lf 8486511179185817124916) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389500973) (lf 1022438072832983078) (lf 8389500973) (lf 8389500973))) (node (node (lf 47832447049751) (lf 86870478536732) (lf 8560280124589605617686) (lf 47832447049751)) (node (lf 94300641405253634983526424) (lf 1008923970718318620) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12691792317210438467608) (lf 9371972912422530613306) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147479) (lf 5903624713299868942348) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477269) (lf 98964972404782) (lf 990879885126254624) (lf 33537319477269)) (node (lf 11953832472922519257092) (lf 8265069173412979130398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025097375) (lf 9298194964217533874272) (lf 123710025097375) (lf 123710025097375)) (node (lf 211114689265784) (lf 972854491232059404) (lf 211114689265784) (lf 211114689265784)))) (node (node (node (lf 1335435) (lf 3473717) (lf 8559964871516177481748) (lf 1335435)) (node (lf 55528357437477) (lf 1008919575289135182) (lf 8191291220809935880252) (lf 55528357437477)) (node (lf 100344827939107644646129676) (lf 1144014369366392878) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805189808295) (lf 1022438071759241238) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9463480452) (lf 3391845) (lf 6789095455934860443670) (lf 9463480452)) (node (lf 6863008549520194945170) (lf 138546786959388) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101206733) (lf 9371783759039157452854) (lf 15101206733) (lf 15101206733)) (node (lf 2089199) (lf 1022425979681292348) (lf 2089199) (lf 2089199))) (node (node (lf 7896026205551422750854) (lf 126452897726492) (lf 6936804518712649908250) (lf 7896026205551422750854)) (node (lf 94905178124558541550600218) (lf 1144040757645852700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885001) (lf 8412724216084984234060) (lf 16711885001) (lf 16711885001)) (node (lf 16577781943) (lf 8117243009348296425484) (lf 16577781943) (lf 16577781943))) (node (node (lf 52229017165851) (lf 139646903238702) (lf 8560280130087163756576) (lf 52229017165851)) (node (lf 56630687948871) (lf 9298194927933650157598) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690051105) (lf 1022398488668962828) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293449) (lf 8117234003248553295886) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3350935) (lf 7674566191972782178324) (lf 188423)) (node (lf 88859811084653856798556166) (lf 1117015860944044037) (lf 1044956066809086014) (lf 88859811084653856798556166)) (node (lf 8707854109071898132676) (lf 1026943867054456878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835916005) (lf 1022407286104293408) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 113259295359110) (lf 3359083) (lf 8560009908611962896406) (lf 113259295359110)) (node (lf 6936804533563976614036) (lf 1035926877187244060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134155184144532) (lf 9298167919530025418806) (lf 134155184144532) (lf 134155184144532)) (node (lf 974899) (lf 127558583386174) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 918821194462494750) (lf 1044919782925123610) (lf 10805780629)) (node (lf 68723570860077) (lf 837756396002197534) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555702301) (lf 9150548944137946316878) (lf 53332555702301) (lf 53332555702301)) (node (lf 1121531563521802424) (lf 7231844329804901122060) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 52231030431759) (lf 1135006071070359604) (lf 999889283538468900) (lf 52231030431759)) (node (lf 8486466157489772093574) (lf 963870381587218476) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510223393) (lf 1044912086344032268) (lf 6510223393) (lf 6510223393)) (node (lf 3277077) (lf 693632412101591054) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605869320014184452) (lf 3391821) (lf 6936804515414115024916) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 1117019160485757030) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 8264979113515059462196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958125) (lf 1022420480512458788) (lf 1958125) (lf 1958125))) (node (node (lf 10403111059) (lf 3375485) (lf 846759197478977558) (lf 10403111059)) (node (lf 101717107859607) (lf 1116994970222805020) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653084887) (lf 7896134307331279798330) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566565) (lf 1022438076188426328) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671579275) (lf 100064484048940) (lf 828750296527601696) (lf 10671579275)) (node (lf 69823216705567) (lf 8412535039611866890270) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332689936415) (lf 9298167937122211463254) (lf 53332689936415) (lf 53332689936415)) (node (lf 2089087) (lf 8117315066942334484492) (lf 2089087) (lf 2089087))) (node (node (lf 8191075032088930599054) (lf 1144014369836744758) (lf 999890383050096678) (lf 8191075032088930599054)) (node (lf 15638012103) (lf 1135020364117164076) (lf 15638012103) (lf 15638012103)) (node (lf 1013431976446263456) (lf 1022435872199081998) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522845) (lf 7305658328797149446158) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 8191345238716696985614) (lf 548883)) (node (lf 15100813465) (lf 1008918475777507404) (lf 891816085010497596) (lf 15100813465)) (node (lf 1679437) (lf 1144052852273938476) (lf 1679437) (lf 1679437)) (node (lf 8707908163813707907236) (lf 1022401787874983958) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476885643) (lf 3227993) (lf 1044916484390240276) (lf 11476885643)) (node (lf 3959873587) (lf 1116979577059786780) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 9150611980239078457396) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941709) (lf 124806918291512) (lf 1941709) (lf 1941709))) (node (node (lf 84023517546408279848181766) (lf 98964972404764) (lf 6936696432321592819738) (lf 84023517546408279848181766)) (node (lf 136901614297269) (lf 1135024762163740700) (lf 136901614297269) (lf 136901614297269)) (node (lf 12691900407449987383320) (lf 9298276008120105762874) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523800631) (lf 666609714825691148) (lf 8523800631) (lf 8523800631))) (node (node (lf 51131384602653) (lf 102263507337262) (lf 8117450185926272122912) (lf 51131384602653)) (node (lf 112713432342723) (lf 8412679154799943008286) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967038111) (lf 9372081019704308629600) (lf 14967038111) (lf 14967038111)) (node (lf 3260675) (lf 8117459182130410602508) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3473719) (lf 6936669407425293664276) (lf 1597603)) (node (lf 125906229436579) (lf 1144027564110495822) (lf 8560262131081817030716) (lf 125906229436579)) (node (lf 114912724082829) (lf 1144016568389681198) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076843046387410583718) (lf 1022407285701640218) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1171471) (lf 3539301) (lf 7969687076654419230742) (lf 1171471)) (node (lf 31339638464533) (lf 102258474074140) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482329) (lf 9150503894947532996662) (lf 16443482329) (lf 16443482329)) (node (lf 17114718415) (lf 1022435875286089788) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825410071) (lf 138547525812252) (lf 8117396139432208695322) (lf 3825410071)) (node (lf 103916399583387) (lf 810734797835304990) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150593986187843141784) (lf 9371954907919625748556) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121032793) (lf 6125012663782550487052) (lf 8121032793) (lf 8121032793))) (node (node (lf 34636831121423) (lf 837768495663366196) (lf 8191102056431446442020) (lf 34636831121423)) (node (lf 98531217821735768226848774) (lf 98959536537644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510338129) (lf 1022407284762116108) (lf 6510338129) (lf 6510338129)) (node (lf 3244301) (lf 6124994650483552600078) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3227973) (lf 8560009907512451268628) (lf 1237127)) (node (lf 127005875298467) (lf 1135030260326170720) (lf 8117504250012521594950) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 1035953265466703918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712016101) (lf 1022420480244023328) (lf 16712016101) (lf 16712016101))) (node (node (lf 2214731791) (lf 3506539) (lf 6789149499130388987926) (lf 2214731791)) (node (lf 9002857884217955877012) (lf 837769590141796380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721031) (lf 9371972910223507357750) (lf 52232775721031) (lf 52232775721031)) (node (lf 111830139851395718072385586) (lf 1022438074846249028) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 1026907585519583262) (lf 6789140497428692369440) (lf 14563942553)) (node (lf 68723570810909) (lf 1116979577059917854) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101305037) (lf 8486511193479468286030) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 8117288045344570212364) (lf 1024123) (lf 1024123))) (node (node (lf 86441664369572064459407374) (lf 837769595174993974) (lf 7231952430489609371686) (lf 86441664369572064459407374)) (node (lf 5436416071) (lf 1135007169977434156) (lf 5436416071) (lf 5436416071)) (node (lf 123710025212065) (lf 1022401787338113038) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211543) (lf 6125039686479826386958) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253509) (lf 3539277) (lf 7674674278363839266836) (lf 1253509)) (node (lf 12550758563) (lf 1144040758250029158) (lf 12550758563) (lf 12550758563)) (node (lf 131405666967751) (lf 9371783757939645825076) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958115) (lf 1022431475628900388) (lf 1958115) (lf 1958115))) (node (node (lf 1220629) (lf 3473789) (lf 8191201127926667378710) (lf 1220629)) (node (lf 135801968320663) (lf 1026932871938015260) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 9298086856935755857978) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114405) (lf 1044959922884509788) (lf 16712114405) (lf 16712114405))) (node (node (lf 837756402512576650) (lf 113258757996588) (lf 8191183119025716002848) (lf 837756402512576650)) (node (lf 69823216607263) (lf 7527109338470707314718) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364418591) (lf 9371972927815693402198) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457101795695841518534718) (lf 828739301411323916) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999886538786652302) (lf 927843786880041018) (lf 7969840217733447778360) (lf 999886538786652302)) (node (lf 14564335817) (lf 1035945568885194796) (lf 14564335817) (lf 14564335817)) (node (lf 811075) (lf 1022399588717477908) (lf 811075) (lf 811075)) (node (lf 3490079) (lf 8191183109130111352846) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 6124994653782087483412) (lf 1204357)) (node (lf 11208532131) (lf 1035940073541779532) (lf 999902477678002236) (lf 11208532131)) (node (lf 51132458688525) (lf 1116991671687872558) (lf 51132458688525) (lf 51132458688525)) (node (lf 57731273252903) (lf 1022418280549646358) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 15944059559947) (lf 3244383) (lf 8117504222524730900500) (lf 15944059559947)) (node (lf 12550840499) (lf 98959536521244) (lf 12550840499) (lf 12550840499)) (node (lf 12396644407632368042000) (lf 9371981916323250487348) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1957999) (lf 1022435875017654328) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 102263507337244) (lf 8117288053041151606810) (lf 118209782161559)) (node (lf 12416622745) (lf 1117015860944044060) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 8265069198701746569292) (lf 14564384921) (lf 14564384921)) (node (lf 17114800375) (lf 8117234002149041668108) (lf 17114800375) (lf 17114800375))) (node (node (lf 51131384569869) (lf 123154228576302) (lf 8191246169420499304480) (lf 51131384569869)) (node (lf 15369543875) (lf 8486511167091189219358) (lf 15369543875) (lf 15369543875)) (node (lf 140202699579599) (lf 9372081021903331885156) (lf 140202699579599) (lf 140202699579599)) (node (lf 3482023) (lf 8117540246923703418892) (lf 3482023) (lf 3482023)))) (node (node (node (lf 303109) (lf 3277113) (lf 8117261028144852451348) (lf 303109)) (node (lf 1026919682161262724) (lf 1117010364392734806) (lf 990899676335603774) (lf 1026919682161262724)) (node (lf 121510062301381) (lf 1135019264605519918) (lf 121510062301381) (lf 121510062301381)) (node (lf 57731273498665) (lf 1022420479841370138) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 43433863667727) (lf 3457383) (lf 6125039690877872898070) (lf 43433863667727)) (node (lf 93091568025196665124454420) (lf 125351036829724) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443449493) (lf 9298086854736732602422) (lf 16443449493) (lf 16443449493)) (node (lf 15906709713) (lf 1022439173821022268) (lf 15906709713) (lf 15906709713))) (node (node (lf 5972893717) (lf 86870344450078) (lf 8117414153830718210074) (lf 5972893717)) (node (lf 103366643761306) (lf 963857187447603230) (lf 103366643761306) (lf 103366643761306)) (node (lf 14966939803) (lf 9298194953222417596492) (lf 14966939803) (lf 14966939803)) (node (lf 113643491687329514818043960) (lf 7674539165976971395084) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 34636696870935) (lf 963869285229969460) (lf 8117396144929766834212) (lf 34636696870935)) (node (lf 127007486189767) (lf 136347495284780) (lf 127007486189767) (lf 127007486189767)) (node (lf 6510321753) (lf 1022420478901846028) (lf 6510321753) (lf 6510321753)) (node (lf 3211535) (lf 7305586271203111387150) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204807) (lf 3162439) (lf 738671706910261268) (lf 204807)) (node (lf 126456052375686) (lf 1035953267547095140) (lf 8560262142076933308496) (lf 126456052375686)) (node (lf 44535523106831) (lf 1135043453861691438) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117020816129425608) (lf 1022431475360464928) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5436088337) (lf 3359091) (lf 8117315072439892623382) (lf 5436088337)) (node (lf 34638441930775) (lf 1116992771199516700) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641470487) (lf 9298276005921082507318) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023651) (lf 1022435875957178438) (lf 2023651) (lf 2023651))) (node (node (lf 17044376608787) (lf 1134993976442454046) (lf 8117306070738196004896) (lf 17044376608787)) (node (lf 139100906021045) (lf 6862999530218191224862) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305037) (lf 9150611994532729618510) (lf 15101305037) (lf 15101305037)) (node (lf 8389566573) (lf 6789140486433576091660) (lf 8389566573) (lf 8389566573))) (node (node (lf 88521357582479) (lf 1008906381015384118) (lf 8560118003799113007142) (lf 88521357582479)) (node (lf 5973286981) (lf 1116994970222805036) (lf 5973286981) (lf 5973286981)) (node (lf 123709890961617) (lf 1022418280012775438) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326231) (lf 7674566188674247294990) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1138699) (lf 3457359) (lf 8560117993903508357140) (lf 1138699)) (node (lf 11068316684945203691532) (lf 1144050653854679160) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 113813078204559) (lf 9150512901047276126260) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859755) (lf 1022418281623388198) (lf 1859755) (lf 1859755))) (node (node (lf 10182836931263069331460) (lf 3383707) (lf 990874387568115734) (lf 10182836931263069331460)) (node (lf 9076626847213796245654) (lf 1144026463994478620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568621101254) (lf 9298122885732774887482) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2072821) (lf 6124958620587021942796) (lf 2072821) (lf 2072821))) (node (node (lf 51129505521691) (lf 125353386082348) (lf 7969840204539308245024) (lf 51129505521691)) (node (lf 1515681) (lf 9297996769550045495326) (lf 1515681) (lf 1515681)) (node (lf 15101321431) (lf 9298276023513268551766) (lf 15101321431) (lf 15101321431)) (node (lf 17114775774) (lf 846753699920838668) (lf 17114775774) (lf 17114775774))) (node (node (lf 53328528793629) (lf 1026922978548154426) (lf 882806686598283320) (lf 53328528793629)) (node (lf 1663051) (lf 1117015860944044076) (lf 1663051) (lf 1663051)) (node (lf 1859779) (lf 1022408384810631188) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 936826793187852302) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 7305793436785970806798) (lf 548869)) (node (lf 10625756950164884652056) (lf 1135009369605242938) (lf 1044936275599540280) (lf 10625756950164884652056)) (node (lf 1679563) (lf 1135032458745249836) (lf 1679563) (lf 1679563)) (node (lf 107598678076773038304280612) (lf 1022424877485293588) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9597722763) (lf 3260753) (lf 8191201126827155750932) (lf 9597722763)) (node (lf 34637770711055) (lf 837756396002066460) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 9298122882434240004148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693645) (lf 1022425978204897318) (lf 7315693645) (lf 7315693645))) (node (node (lf 1237015) (lf 3539327) (lf 8191291199919214952470) (lf 1237015)) (node (lf 66524279136309) (lf 1117005965339246620) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 9298167921729048674362) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 8117206980551277395980) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069837) (lf 138547525812268) (lf 891800691847708704) (lf 51129237069837)) (node (lf 13624729795) (lf 9150503881753393463326) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862871) (lf 9298185957018279116896) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523817057) (lf 8560136003903971360780) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1335431) (lf 3522863) (lf 7674521155976508391444) (lf 1335431)) (node (lf 12013887651) (lf 1144026464464650316) (lf 8191246184813662093372) (lf 12013887651)) (node (lf 59929625468941) (lf 1008906378532012078) (lf 59929625468941) (lf 59929625468941)) (node (lf 135805324288199) (lf 1022425977131155478) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 8560280123490093989908) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 123151745122332) (lf 12282388627) (lf 12282388627)) (node (lf 15101206735) (lf 8486340043499488362550) (lf 15101206735) (lf 15101206735)) (node (lf 8523735087) (lf 882808887701962812) (lf 8523735087) (lf 8523735087))) (node (node (lf 7895918115861830975622) (lf 123154362794012) (lf 6789149501329412243482) (lf 7895918115861830975622)) (node (lf 34638710399003) (lf 1144039658134208540) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272265) (lf 9150548943038434689100) (lf 15101272265) (lf 15101272265)) (node (lf 17114783959) (lf 6936651388628737638412) (lf 17114783959) (lf 17114783959))) (node (node (lf 18144022454295) (lf 136348502523950) (lf 8117540257918819696672) (lf 18144022454295)) (node (lf 8412634141899923931268) (lf 9150611968144450551838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 124807858315334) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 6789068429939049660430) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1613957) (lf 3473723) (lf 6936696429023057936404) (lf 1613957)) (node (lf 56628540153895) (lf 1026943869403299936) (lf 999913472794427454) (lf 56628540153895)) (node (lf 121509793800333) (lf 1008923970718318638) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282196222757367775272) (lf 1022438072027676698) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 113810124955787) (lf 3260777) (lf 7969714098252183502870) (lf 113810124955787)) (node (lf 103916265447573) (lf 837768490630152220) (lf 103916265447573) (lf 103916265447573)) (node (lf 120960776175764) (lf 8412724203990356328502) (lf 120960776175764) (lf 120960776175764)) (node (lf 958563) (lf 124808529051710) (lf 958563) (lf 958563))) (node (node (lf 10805780631) (lf 819742002660163614) (lf 972862187813453850) (lf 10805780631)) (node (lf 33539064504349) (lf 1144001175226777630) (lf 33539064504349) (lf 33539064504349)) (node (lf 14899822746) (lf 8265105228598277226574) (lf 14899822746) (lf 14899822746)) (node (lf 136904835801273) (lf 6789122472035066576908) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636696838159) (lf 1035926879268028468) (lf 8191201135623248773156) (lf 34636696838159)) (node (lf 7896134315035445444742) (lf 1116991671687872556) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6510288977) (lf 1022435872064864268) (lf 6510288977) (lf 6510288977)) (node (lf 3178773) (lf 5903651735997144842254) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335897) (lf 3342663) (lf 7231871355800711905300) (lf 335897)) (node (lf 3825541157) (lf 1135032459483644004) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929465414) (lf 9150404814656219037748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811051) (lf 1022408385884373028) (lf 811051) (lf 811051))) (node (node (lf 10134659219) (lf 3449251) (lf 7674674279463350894614) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1008908577555300380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 9150503897146556252218) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389599349) (lf 1022438075651555408) (lf 8389599349) (lf 8389599349))) (node (node (lf 102815008776339) (lf 9060073516) (lf 7969741125347505913888) (lf 102815008776339)) (node (lf 69823216705591) (lf 6863008537417445982238) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 8412724221582542372950) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104597278908) (lf 6789149493632830849036) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 122606218076303) (lf 1116992772072472630) (lf 936839987327385638) (lf 122606218076303)) (node (lf 13490512069) (lf 1144026463994478636) (lf 13490512069) (lf 13490512069)) (node (lf 8302034753247350751392) (lf 1022424877082640398) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375389) (lf 738668408375377934) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 8117504219226196017166) (lf 155659)) (node (lf 10805829785) (lf 927853682484691020) (lf 8560280143281303289912) (lf 10805829785)) (node (lf 13893197963) (lf 1144040757645852716) (lf 13893197963) (lf 13893197963)) (node (lf 128108474179749) (lf 1022438071625023508) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403045515) (lf 3473751) (lf 972858889278570516) (lf 10403045515)) (node (lf 1466419) (lf 1008893184392282140) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 9150593965840568942644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315497005) (lf 1044959919260631078) (lf 7315497005) (lf 7315497005))) (node (node (lf 84022336846697872777953286) (lf 8925839388) (lf 8560289131788860375062) (lf 84022336846697872777953286)) (node (lf 11511308765289750265880) (lf 1026938369496236060) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12691900407449987498008) (lf 9150620990736868098106) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147447) (lf 6124985642184786214924) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129505521685) (lf 98965106622510) (lf 999887084515213344) (lf 51129505521685)) (node (lf 97926681079912863791333380) (lf 9150512888952648220702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202833862815) (lf 9371981940512506298464) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162371) (lf 990868890009976844) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3522869) (lf 5903651739295679725588) (lf 1597579)) (node (lf 55528894341157) (lf 1117005966346223694) (lf 8560226102284798001212) (lf 55528894341157)) (node (lf 100344827939109294114897932) (lf 1008908577555300398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266394310) (lf 1022439171270885398) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112159649513604) (lf 3424613) (lf 6936669408524805292054) (lf 112159649513604)) (node (lf 1482805) (lf 139646432804892) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 7896125297933001785398) (lf 15101206729) (lf 15101206729)) (node (lf 1958095) (lf 936852083230507068) (lf 1958095) (lf 1958095))) (node (node (lf 1253401) (lf 136347495137287) (lf 828746997992718362) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 1135043453861691420) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711884953) (lf 8486511192379956658252) (lf 16711884953) (lf 16711884953)) (node (lf 16577650871) (lf 8191029985643268849676) (lf 16577650871) (lf 16577650871))) (node (node (lf 18144022421519) (lf 139647037456430) (lf 6789149506826970382372) (lf 18144022421519)) (node (lf 98530627489893313900199942) (lf 9298275992726942973982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690018385) (lf 1022399588180606988) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 8191020979543525720078) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3547567) (lf 7969714097152671875092) (lf 319495)) (node (lf 88859811120682653817520134) (lf 1117015861816655968) (lf 7969930296323065118788) (lf 88859811120682653817520134)) (node (lf 8117504253868195217548) (lf 1117015860944044078) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712016103) (lf 1022408385615937568) (lf 16712016103) (lf 16712016103))) (node (node (lf 113260302033030) (lf 3391851) (lf 6125057705276382412822) (lf 113260302033030)) (node (lf 9002857885867424759972) (lf 1116991671687872540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 9371954895824997842998) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 1022425980218163268) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 927828393717252126) (lf 7969930273233320935450) (lf 12416393365)) (node (lf 68723570860061) (lf 918821190502826014) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 9298122896727891165262) (lf 68725987057693) (lf 68725987057693)) (node (lf 9187586568371679461560) (lf 7305631306099873546252) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 86441664369572614550798358) (lf 1135006071204577332) (lf 8560280132286187012132) (lf 86441664369572614550798358)) (node (lf 8486466157489704943750) (lf 1008906378532012076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 106389051217826615441096736) (lf 1044959917515800588) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293461) (lf 7674539167076483022862) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1106053) (lf 3440973) (lf 828743699457835028) (lf 1106053)) (node (lf 3154485291) (lf 1135033558861054054) (lf 3154485291) (lf 3154485291)) (node (lf 114912858300615) (lf 8486340042399976734772) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941731) (lf 124805576114212) (lf 1941731) (lf 1941731))) (node (node (lf 12013723795) (lf 3391869) (lf 7305757412386998288406) (lf 12013723795)) (node (lf 135802102669479) (lf 1135009369000722460) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 8265069188806141919290) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 1022439175700070488) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550660251) (lf 102263507337260) (lf 7674674284960909033504) (lf 12550660251)) (node (lf 34638307647519) (lf 9150404802561591132190) (lf 34638307647519) (lf 34638307647519)) (node (lf 69825498701855) (lf 9371954913417183887446) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523735135) (lf 8191102043237306908684) (lf 8523735135) (lf 8523735135))) (node (node (lf 999887088878043286) (lf 1144014369970962486) (lf 1044926379994890278) (lf 999887088878043286)) (node (lf 14027399365) (lf 1144027563506122796) (lf 14027399365) (lf 14027399365)) (node (lf 1013430876934635680) (lf 1022438071222370318) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408159) (lf 6936804512115580141582) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548899) (lf 3326247) (lf 8560289127390813863950) (lf 548899)) (node (lf 123156108132504) (lf 1026932874152804428) (lf 936852081955291196) (lf 123156108132504)) (node (lf 51132727140427) (lf 819754091852234798) (lf 51132727140427) (lf 51132727140427)) (node (lf 9003056068993060733092) (lf 1022405086409916438) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624369291) (lf 3277145) (lf 7305793440084505690132) (lf 13624369291)) (node (lf 3959840803) (lf 1134993975837704220) (lf 3959840803) (lf 3959840803)) (node (lf 101553310987325458780586000) (lf 9371972909123995729972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484325) (lf 1022424879901212728) (lf 16980484325) (lf 16980484325))) (node (node (lf 100615582834835) (lf 98959536390151) (lf 720660606935629850) (lf 100615582834835)) (node (lf 12416639129) (lf 1144031961552699420) (lf 12416639129) (lf 12416639129)) (node (lf 15101272279) (lf 9372062984415078187066) (lf 15101272279) (lf 15101272279)) (node (lf 7986798679) (lf 7305577262904345001996) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537050976269) (lf 102263641554990) (lf 8191237162221244547104) (lf 33537050976269)) (node (lf 13490495683) (lf 9298122870339612098590) (lf 13490495683) (lf 13490495683)) (node (lf 17114587343) (lf 9150621013826612281444) (lf 17114587343) (lf 17114587343)) (node (lf 3293443) (lf 7969930265536739541004) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 693635710636474388) (lf 7158066364012550996100)) (node (lf 98967120789636) (lf 1008923973335646294) (lf 8191345264005464424508) (lf 98967120789636)) (node (lf 121509793849541) (lf 963882476215304238) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076870067985174806694) (lf 1022408385213284378) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 25840603766799) (lf 3359079) (lf 8117261029244364079126) (lf 25840603766799)) (node (lf 33538661720085) (lf 113254932529180) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832836757) (lf 9298077847537477845046) (lf 14832836757) (lf 14832836757)) (node (lf 16040927441) (lf 990895278759051324) (lf 16040927441) (lf 16040927441))) (node (node (lf 5972893719) (lf 139646903238684) (lf 846761396502233114) (lf 5972893719)) (node (lf 102816351084699) (lf 819741997224263710) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967087307) (lf 9298185946023162839116) (lf 14967087307) (lf 14967087307)) (node (lf 8121032761) (lf 6789095450437302304780) (lf 8121032761) (lf 8121032761))) (node (node (lf 52229017165839) (lf 837768495797583924) (lf 8560036937906308562980) (lf 52229017165839)) (node (lf 98531217821735768159698950) (lf 117653515911212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332689952801) (lf 1022408384273760268) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260685) (lf 6789077437138304417806) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3260741) (lf 6125057704176870785044) (lf 1368199)) (node (lf 100066766635142) (lf 1135030260460388448) (lf 8191345269503022563398) (lf 100066766635142)) (node (lf 8707854109071898083468) (lf 1144039658134208558) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638241481) (lf 124805307678752) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957263) (lf 3539307) (lf 6936723451720333836310) (lf 5435957263)) (node (lf 9002857885867424645268) (lf 963870381587218460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775720983) (lf 9150620988537844842550) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023669) (lf 1022439174357893188) (lf 2023669) (lf 2023669))) (node (node (lf 14564139161) (lf 1035914784774340638) (lf 6936714450018637217824) (lf 14564139161)) (node (lf 68723570745373) (lf 1134993975837835294) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980386013) (lf 9150593980134220103758) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 8191075021639542636556) (lf 1040507) (lf 1040507))) (node (node (lf 88521357615255) (lf 837769595309211702) (lf 7674674288259443916838) (lf 88521357615255)) (node (lf 5973286983) (lf 1144014369366392876) (lf 5973286983) (lf 5973286983)) (node (lf 123710025179345) (lf 1022405085873045518) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227927) (lf 6789122473134578204686) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646725) (lf 3359055) (lf 7969822183543728963604) (lf 1646725)) (node (lf 12550758539) (lf 1135043454465704056) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 9150503893848021368884) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958091) (lf 1022435873675477028) (lf 1958091) (lf 1958091))) (node (node (lf 83417800140907063963435012) (lf 3506557) (lf 8560136009401529499670) (lf 83417800140907063963435012)) (node (lf 828762948696850582) (lf 1035940071326973980) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122609976533143) (lf 9371873833230728282170) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040053) (lf 1044959923018727518) (lf 2040053) (lf 2040053))) (node (node (lf 18143888236565) (lf 123154228576300) (lf 8560118000500578123808) (lf 18143888236565)) (node (lf 1548473) (lf 8264979101420431556638) (lf 1548473) (lf 1548473)) (node (lf 69825364353055) (lf 9150621006130030886998) (lf 69825364353055) (lf 69825364353055)) (node (lf 140204310388959) (lf 7969822179145682452492) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1318945) (lf 963872583899070522) (lf 8117414170323392626744) (lf 1318945)) (node (lf 15638077641) (lf 1135024762163740716) (lf 15638077641) (lf 15638077641)) (node (lf 811043) (lf 1022401787740766228) (lf 811043) (lf 811043)) (node (lf 3522847) (lf 8560117990604973473806) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 6789077440436839301140) (lf 1335429)) (node (lf 11476967587) (lf 1117004866700378188) (lf 1044938474622795836) (lf 11476967587)) (node (lf 51132727140421) (lf 1135006070465789998) (lf 51132727140421) (lf 51132727140421)) (node (lf 108203214782563847118798918) (lf 846759199962005526) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 42333143932939) (lf 3277151) (lf 8191291198819703324692) (lf 42333143932939)) (node (lf 12148170915) (lf 100059182366748) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573325) (lf 9298276004821570879540) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735143) (lf 1022438074040942648) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615985488019) (lf 102263641554972) (lf 8191075029336124031002) (lf 100615985488019)) (node (lf 16711622837) (lf 1135030259721961500) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509769) (lf 9298086866831360507980) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130791) (lf 8191020978444014092300) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280084) (lf 123154362794030) (lf 7969930276531855818784) (lf 85837127663781805736280084)) (node (lf 13758963909) (lf 9150593953745941037086) (lf 13758963909) (lf 13758963909)) (node (lf 122609976598687) (lf 9298276032309361573990) (lf 122609976598687) (lf 122609976598687)) (node (lf 3514795) (lf 8191345237617185357836) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 3309881) (lf 8191048004439824875540) (lf 565253)) (node (lf 125356406513796) (lf 1135024762768031830) (lf 990900775847247934) (lf 125356406513796)) (node (lf 130306155323589) (lf 1144026463994478638) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500754985) (lf 1022424877887946778) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81604190059559036492267526) (lf 3506535) (lf 6789122477532624715798) (lf 81604190059559036492267526)) (node (lf 101716973740181) (lf 126450682675228) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832672917) (lf 9371873831031705026614) (lf 14832672917) (lf 14832672917)) (node (lf 1941737) (lf 1044938474623098940) (lf 1941737) (lf 1941737))) (node (node (lf 3825475609) (lf 86870478667806) (lf 8560136011600552755226) (lf 3825475609)) (node (lf 846779546229620890) (lf 1008893184392396830) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14899970250) (lf 9371981929517390020684) (lf 14899970250) (lf 14899970250)) (node (lf 136905775456473) (lf 7969687071156861091852) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 52228882915351) (lf 963869285364187188) (lf 846766894060372004) (lf 52228882915351)) (node (lf 127008023060679) (lf 138546786975788) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332555800609) (lf 124803965501452) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244303) (lf 7674521152677973508110) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204805) (lf 3211591) (lf 8560027921910960783380) (lf 204805)) (node (lf 1035927981061849222) (lf 1035953267681312868) (lf 8191345275000580702288) (lf 1035927981061849222)) (node (lf 52232238784527) (lf 1144050653250650158) (lf 52232238784527) (lf 52232238784527)) (node (lf 893027) (lf 1022435873407041568) (lf 893027) (lf 893027))) (node (node (lf 1204243) (lf 3391859) (lf 8191102048734865047574) (lf 1204243)) (node (lf 31339772698647) (lf 1135007169977434140) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 9372062982216054931510) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023603) (lf 1022438074980466758) (lf 2023603) (lf 2023603))) (node (node (lf 32437673631771) (lf 1134993976576671774) (lf 6789149504627947126816) (lf 32437673631771)) (node (lf 16980091061) (lf 8264952079822667284510) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 9298194954321929224270) (lf 16980386013) (lf 16980386013)) (node (lf 8389369917) (lf 6936714439023520940044) (lf 8389369917) (lf 8389369917))) (node (node (lf 122606352326807) (lf 1008906381149601846) (lf 846767993571999782) (lf 122606352326807)) (node (lf 7047028805) (lf 1135009369000722476) (lf 7047028805) (lf 7047028805)) (node (lf 123709890961569) (lf 846754801915494414) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162395) (lf 7969714093854136991758) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1006739467) (lf 3490127) (lf 846758097967349780) (lf 1006739467)) (node (lf 11068532865973856059428) (lf 1144052852743716988) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 122609439694991) (lf 9298086853637220974644) (lf 122609439694991) (lf 122609439694991)) (node (lf 1663147) (lf 846767996055027750) (lf 1663147) (lf 1663147))) (node (node (lf 10268876947) (lf 3408255) (lf 999881586957074454) (lf 10268876947)) (node (lf 1107986675685179542) (lf 963883575726948380) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 999917878962077846) (lf 9371909862027747311674) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16980549813) (lf 6789041407241773760524) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944730714125) (lf 126452763508780) (lf 8117414157129253093408) (lf 15944730714125)) (node (lf 12617973920) (lf 9371783745845017919518) (lf 12617973920) (lf 12617973920)) (node (lf 15101321423) (lf 9372062999808240975958) (lf 15101321423) (lf 15101321423)) (node (lf 17114710238) (lf 7674692288364302270476) (lf 17114710238) (lf 17114710238))) (node (node (lf 53328528777241) (lf 1035930177802911802) (lf 936849882932035640) (lf 53328528777241)) (node (lf 5302231115) (lf 1135030259721961516) (lf 5302231115) (lf 5302231115)) (node (lf 1859747) (lf 1022418280415428628) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 972855590743687182) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 7969885230639977381902) (lf 90119)) (node (lf 10625756950164884652048) (lf 1135009369739460666) (lf 7969930289725995352120) (lf 10625756950164884652048)) (node (lf 13758980235) (lf 1144039658134208556) (lf 13758980235) (lf 13758980235)) (node (lf 107598678076771388835266596) (lf 1022425976996937748) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403029131) (lf 3342673) (lf 8560136008302017871892) (lf 10403029131)) (node (lf 11142328850567594852390) (lf 918821190502694940) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8191291231262545068174) (lf 9371909858729212428340) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315693613) (lf 1022431475763118118) (lf 7315693613) (lf 7315693613))) (node (node (lf 47830836371475) (lf 3244417) (lf 8191327228716233981974) (lf 47830836371475)) (node (lf 11511025036863824265240) (lf 1135020364117164060) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526963769431) (lf 9371954898024021098554) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817079) (lf 8190993956846249820172) (lf 8523817079) (lf 8523817079))) (node (node (lf 51131384569883) (lf 139646903238700) (lf 936836688792502304) (lf 51131384569883)) (node (lf 1017924579749298371) (lf 9298077834343338311710) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 123710025162911) (lf 9371972933313251541088) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389599329) (lf 891789696731430924) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1597575) (lf 3375413) (lf 7969669061156398088212) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1144026464598868044) (lf 7969930291925018607676) (lf 8338730055520019054755)) (node (lf 100344827939109294114947140) (lf 1116992771199516718) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 135805324288167) (lf 1022431474689376278) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 5903651740395191353366) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 126450682658844) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 9150422830154240180278) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449731119) (lf 1022424880169648188) (lf 7449731119) (lf 7449731119))) (node (node (lf 7896026202252887867526) (lf 125353386082332) (lf 747682204699901978) (lf 7896026202252887867526)) (node (lf 94905178124558541550665770) (lf 1117019159478976540) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711950553) (lf 9298122895628379537484) (lf 16711950553) (lf 16711950553)) (node (lf 17114783927) (lf 675616914080448524) (lf 17114783927) (lf 17114783927))) (node (node (lf 18144022454287) (lf 138547391594542) (lf 8191327234213792120864) (lf 18144022454287)) (node (lf 1630279) (lf 9371972897029367824414) (lf 1630279) (lf 1630279)) (node (lf 53332690051153) (lf 639588119544446988) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227913) (lf 6936642382528994508814) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3506491) (lf 720657308400746516) (lf 1105927)) (node (lf 56628540203047) (lf 1035951068523839584) (lf 990910671452045374) (lf 56628540203047)) (node (lf 130305886822541) (lf 1135024762163740718) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282196222757233557544) (lf 1022439171539320858) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 86871016292486) (lf 3309929) (lf 8117288050842128351254) (lf 86871016292486)) (node (lf 101716973625493) (lf 1008905279020367900) (lf 101716973625493) (lf 101716973625493)) (node (lf 134155184308372) (lf 8486511180285328752694) (lf 134155184308372) (lf 134155184308372)) (node (lf 958515) (lf 124809065988158) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 837756401035460638) (lf 990876586591371290) (lf 12416393367)) (node (lf 68723570860085) (lf 810734797835321374) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 8412679181188222074958) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933528) (lf 6936696424625011425292) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 52228882882575) (lf 1116991672560844852) (lf 8560136017098110894116) (lf 52228882882575)) (node (lf 8486430125394151096454) (lf 1135006070465789996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 53332287299617) (lf 1022438071088152588) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 6789095451536813932558) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598041) (lf 3244363) (lf 8117315071340380995604) (lf 598041)) (node (lf 7046766629) (lf 1144039658604183652) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465358) (lf 9297978767246163886132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 614443) (lf 1022418281489170468) (lf 614443) (lf 614443))) (node (node (lf 10403094675) (lf 3187075) (lf 8117396137233185439766) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 1026922976333217820) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 9298077849736501100602) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131109) (lf 1022439175163199568) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671579283) (lf 98964972404780) (lf 8117315077937450762272) (lf 10671579283)) (node (lf 34638576082975) (lf 7527091324072197799966) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690001951) (lf 8486511197877514797142) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104060407996) (lf 747674508118507532) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 122606218043535) (lf 1135007170581987382) (lf 972868784883220518) (lf 122606218043535)) (node (lf 14027399367) (lf 963883575726948396) (lf 14027399367) (lf 14027399367)) (node (lf 1013431976714764448) (lf 1022425976594284558) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473693) (lf 7305649321597894688782) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 8191291195521168441358) (lf 548875)) (node (lf 123705863954585) (lf 963882479503720524) (lf 8560289150480558047288) (lf 123705863954585)) (node (lf 1663171) (lf 1135043453861691436) (lf 1663171) (lf 1663171)) (node (lf 9003074085041039229124) (lf 1022439171136667668) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476787339) (lf 3178841) (lf 990873288056487956) (lf 11476787339)) (node (lf 3691421747) (lf 1026907583170199580) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092016033906830) (lf 9298167918430513791028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941733) (lf 846777891659677752) (lf 1941733) (lf 1941733))) (node (node (lf 84023517438318590189256710) (lf 8925855772) (lf 6125039693076896153626) (lf 84023517438318590189256710)) (node (lf 11511308765289616048152) (lf 1035945568885194780) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691900403601495359512) (lf 9298194943326812946490) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800679) (lf 6789068428839538032652) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537319477261) (lf 100064484048942) (lf 1044923081460006944) (lf 33537319477261)) (node (lf 11953940559313576148996) (lf 9298086841542593069086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 14967038159) (lf 9298276029010826690656) (lf 14967038159) (lf 14967038159)) (node (lf 3195139) (lf 999876089398935564) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3408183) (lf 6125012668180596998164) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1135020364721520718) (lf 8117540273311982485564) (lf 88253503491431971867082756)) (node (lf 114912724082885) (lf 1116994970222805038) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266394278) (lf 1044959918186889238) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112159649513604) (lf 3457381) (lf 693636810148102166) (lf 112159649513604)) (node (lf 33538930286629) (lf 98959536537628) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008921229322191048) (lf 8265060179407863906358) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114718439) (lf 1022431477239513148) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 136348502523932) (lf 7674674281662374150170) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 1144050653250650140) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904298930377) (lf 9150593979034708475980) (lf 136904298930377) (lf 136904298930377)) (node (lf 9372063017957162926262) (lf 5903651734897633214476) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 34636831121431) (lf 819754097153851444) (lf 6936723459416915230756) (lf 34636831121431)) (node (lf 98531217785703672605851654) (lf 9372062969021915398174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338137) (lf 1022401787203895308) (lf 6510338137) (lf 6510338137)) (node (lf 3178765) (lf 5682272792713718054926) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3178821) (lf 8117288049742616723476) (lf 581639)) (node (lf 88859811120685952419553286) (lf 1117015860944044039) (lf 8560226106682844512324) (lf 88859811120685952419553286)) (node (lf 8707800064226900869260) (lf 1135030259721961518) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257865) (lf 1022418281220735008) (lf 15638257865) (lf 15638257865))) (node (node (lf 927828394254614662) (lf 3441003) (lf 6936714444521079078934) (lf 927828394254614662)) (node (lf 9002857885867424759956) (lf 1135006070465789980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721043) (lf 8486529194683838267446) (lf 52232775721043) (lf 52232775721043)) (node (lf 811059) (lf 1022431477776384068) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 963857190736281630) (lf 8191345245313766752282) (lf 14563877013)) (node (lf 33538661785629) (lf 1008893184392413214) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718491165) (lf 9371909873022863589454) (lf 68725718491165) (lf 68725718491165)) (node (lf 1121531562716496056) (lf 7674566187574735667212) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 86441664369572614550798350) (lf 1144013270325116980) (lf 6936804525309719674918) (lf 86441664369572614550798350)) (node (lf 1646665) (lf 1026920777309929516) (lf 1646665) (lf 1646665)) (node (lf 123710025212121) (lf 1022398488803180558) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326229) (lf 7969687072256372719630) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253511) (lf 3457357) (lf 7231952420594004721684) (lf 1253511)) (node (lf 3959791659) (lf 1135033558995271782) (lf 3959791659) (lf 3959791659)) (node (lf 122609573945547) (lf 9150422829054728552500) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941707) (lf 1022424878559035428) (lf 1941707) (lf 1941707))) (node (node (lf 12013756563) (lf 3416479) (lf 7969840199041750106134) (lf 12013756563)) (node (lf 135802102669463) (lf 1144016568389681180) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 8486430117691059191866) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 1044959922616074328) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627475) (lf 102263641554988) (lf 7969822190140798730272) (lf 12550627475)) (node (lf 69823216672815) (lf 9297978755151535980574) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418639) (lf 9150611998930776129622) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523735103) (lf 8560036924712169029644) (lf 8523735103) (lf 8523735103))) (node (node (lf 999887088878043278) (lf 918836587491065914) (lf 8117504232420335550502) (lf 999887088878043278)) (node (lf 14564270277) (lf 1008923970718318636) (lf 14564270277) (lf 14564270277)) (node (lf 827491) (lf 1022439170734014478) (lf 827491) (lf 827491)) (node (lf 3440927) (lf 828740400922951694) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 5903633724897170210836) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1026932874287022156) (lf 972880879511126076) (lf 1335331)) (node (lf 51132458688581) (lf 837768490630152238) (lf 51132458688581) (lf 51132458688581)) (node (lf 9003074083391570215076) (lf 1022407285433204758) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 8560172037099036901396) (lf 7453250302387237781643)) (node (lf 3959840787) (lf 1144001175226662940) (lf 3959840787) (lf 3959840787)) (node (lf 12396576851988690042896) (lf 9150620987438333214772) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906676941) (lf 1022425979412856888) (lf 15906676941) (lf 15906676941))) (node (node (lf 100615985504407) (lf 98965106622492) (lf 7674566195271317061658) (lf 100615985504407)) (node (lf 16711622839) (lf 1026943867054456860) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 9372080998813587701818) (lf 14564384969) (lf 14564384969)) (node (lf 7986798647) (lf 7674512144379207122956) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129237020685) (lf 112159112134702) (lf 7674737335355692335136) (lf 51129237020685)) (node (lf 13758931139) (lf 9371909846634584522782) (lf 13758931139) (lf 13758931139)) (node (lf 14966972575) (lf 9371981942711529554020) (lf 14966972575) (lf 14966972575)) (node (lf 3326211) (lf 8117504218126684389388) (lf 3326211) (lf 3326211)))) (node (node (node (lf 106501) (lf 3211577) (lf 7674539170375017906196) (lf 106501)) (node (lf 125355399856260) (lf 1026938371845161046) (lf 8560280145480326545468) (lf 125355399856260)) (node (lf 112713566560397) (lf 1008918473160097838) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 1022418280818081818) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 3408231) (lf 8191048005539336503318) (lf 43433863553039)) (node (lf 93091568025198314593337380) (lf 117653515911196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449541) (lf 9371864823832450269238) (lf 16443449541) (lf 16443449541)) (node (lf 1958121) (lf 1022438074309378108) (lf 1958121) (lf 1958121))) (node (node (lf 2214797333) (lf 139647037456412) (lf 7674692296060883664922) (lf 2214797333)) (node (lf 103366643826858) (lf 837756396002181150) (lf 103366643826858) (lf 103366643826858)) (node (lf 14967087259) (lf 9371972922318135263308) (lf 14967087259) (lf 14967087259)) (node (lf 8120901689) (lf 6936669403027247153164) (lf 8120901689) (lf 8120901689))) (node (node (lf 52231030448159) (lf 918833288956182580) (lf 6936804524210208047140) (lf 52231030448159)) (node (lf 127007083520195) (lf 123151745138732) (lf 127007083520195) (lf 127007083520195)) (node (lf 6510338081) (lf 1022418279878557708) (lf 6510338081) (lf 6510338081)) (node (lf 3326221) (lf 6936651389728249266190) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3293509) (lf 6789140490831622602772) (lf 1630343)) (node (lf 126455045701766) (lf 1144037459580928096) (lf 8117540284307098763344) (lf 126455045701766)) (node (lf 1695823) (lf 1135033558256893998) (lf 1695823) (lf 1695823)) (node (lf 136904835899593) (lf 1022424878290599968) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214731789) (lf 3285391) (lf 747680005676646422) (lf 2214731789)) (node (lf 1499191) (lf 1008906378532012060) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 9298194941127789690934) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 1044959921273897028) (lf 2007267) (lf 2007267))) (node (node (lf 7969822190145161576596) (lf 1116979577059786757) (lf 738678303980027936) (lf 7969822190145161576596)) (node (lf 12685107381) (lf 1144001175226794014) (lf 12685107381) (lf 12685107381)) (node (lf 1810637) (lf 9298167932724164952142) (lf 1810637) (lf 1810637)) (node (lf 1007675) (lf 8560009903114404757516) (lf 1007675) (lf 1007675))) (node (node (lf 88521357615247) (lf 918834388467810358) (lf 8117396146029278461990) (lf 88521357615247)) (node (lf 7047028807) (lf 1008908577555300396) (lf 7047028807) (lf 7047028807)) (node (lf 123710025179297) (lf 1022407284896333838) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277079) (lf 6936696425724523053070) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646745) (lf 3408207) (lf 8117396136133673811988) (lf 1646745)) (node (lf 102266058326154) (lf 1135043454599921784) (lf 102266058326154) (lf 102266058326154)) (node (lf 122609573945487) (lf 9298077846437966217268) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958059) (lf 1022438072698765348) (lf 1958059) (lf 1958059))) (node (node (lf 10182728842672787832836) (lf 3539325) (lf 936831191234363414) (lf 10182728842672787832836)) (node (lf 1107986675685277862) (lf 1117004865827602460) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135804653068439) (lf 8265105217603160948794) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712114357) (lf 5460875833932270125068) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143888236557) (lf 123154362794028) (lf 846764695037116448) (lf 18143888236557)) (node (lf 12685090977) (lf 8486340030305348829214) (lf 12685090977) (lf 12685090977)) (node (lf 12913153249393488019486) (lf 9298194958719975735382) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 140204243271902) (lf 8117396131735627300876) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 18144022470681) (lf 1008908580038639674) (lf 8191201146618365050936) (lf 18144022470681)) (node (lf 15638143177) (lf 1144031961552699436) (lf 15638143177) (lf 15638143177)) (node (lf 1876195) (lf 1022405086275698708) (lf 1876195) (lf 1876195)) (node (lf 3178785) (lf 846754799432466446) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 6936651393026784149524) (lf 1597573)) (node (lf 12013838499) (lf 1117004866834595916) (lf 8560172059089269456956) (lf 12013838499)) (node (lf 44535388872717) (lf 1144013269854748718) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214782563847118798886) (lf 82470016368662) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 24740957921293) (lf 3318163) (lf 8117540251321749930004) (lf 24740957921293)) (node (lf 12148170899) (lf 102258474057756) (lf 12148170899) (lf 12148170899)) (node (lf 14027448525) (lf 9372062981116543303732) (lf 14027448525) (lf 14027448525)) (node (lf 7449927759) (lf 1022439173552586808) (lf 7449927759) (lf 7449927759))) (node (node (lf 118209782145171) (lf 112159246352412) (lf 6125057707475405668378) (lf 118209782145171)) (node (lf 16711622809) (lf 1144037459110920220) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930391) (lf 9371873843126332932172) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 8559955859918876213260) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280076) (lf 125353251864622) (lf 8117504229121800667168) (lf 85837127663781805736280076)) (node (lf 125907840344261) (lf 9298167906335885885470) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202699579551) (lf 9372063008604333998182) (lf 140202699579551) (lf 140202699579551)) (node (lf 3547567) (lf 8560280119092047478796) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3359035) (lf 6051252713483388846100) (lf 1155205)) (node (lf 1368103) (lf 1135024762902249558) (lf 999907975236206654) (lf 1368103)) (node (lf 114912724033677) (lf 1008919572671741998) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282196222757368004648) (lf 1022425977399590938) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 81605370651179753903570950) (lf 3178857) (lf 6936696430122569564182) (lf 81605370651179753903570950)) (node (lf 103915996995749) (lf 136347495284764) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443482261) (lf 8265105215404137693238) (lf 16443482261) (lf 16443482261)) (node (lf 1941713) (lf 1044959920737026108) (lf 1941713) (lf 1941713))) (node (node (lf 5972959257) (lf 810734803271188510) (lf 882790193923866650) (lf 5972959257)) (node (lf 102816283967642) (lf 1026907583170314270) (lf 102816283967642) (lf 102816283967642)) (node (lf 14899970202) (lf 9298276018015710412876) (lf 14899970202) (lf 14899970202)) (node (lf 136905775456441) (lf 8117261023746805940236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 34636696870927) (lf 1008905281503756340) (lf 7231970443788607258660) (lf 34636696870927)) (node (lf 118211393151171) (lf 139646432821292) (lf 118211393151171) (lf 118211393151171)) (node (lf 6510321745) (lf 1022424876948422668) (lf 6510321745) (lf 6510321745)) (node (lf 3260687) (lf 7969669057857863204878) (lf 3260687) (lf 3260687)))) (node (node (node (lf 204817) (lf 3227975) (lf 6789149498030877360148) (lf 204817)) (node (lf 2751782949) (lf 1117018060839911524) (lf 8191345279398627213400) (lf 2751782949)) (node (lf 52232104534087) (lf 1144052852273938478) (lf 52232104534087) (lf 52232104534087)) (node (lf 892971) (lf 1022438072430329888) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 3424627) (lf 8560036930209727168534) (lf 1543675923)) (node (lf 30239992635415) (lf 1144014369366392860) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 9372080996614564446262) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 1022439174492110918) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 1144001175697211422) (lf 6936723457217891975200) (lf 85231410240267290920763402)) (node (lf 138551150198964) (lf 9150395795362336374814) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980353229) (lf 9298276019115222040654) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 738667308863750156) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122606352326799) (lf 1026920779524898870) (lf 8117414160427787976742) (lf 122606352326799)) (node (lf 5973352521) (lf 1144016568389681196) (lf 5973352521) (lf 5973352521)) (node (lf 123709890896033) (lf 1022420479036063758) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195163) (lf 8117288046444081840142) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1812045835) (lf 3178833) (lf 7674692292762348781588) (lf 1812045835)) (node (lf 11068532865973856059404) (lf 1144052852877934716) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 131406606491847) (lf 9371873829932193398836) (lf 131406606491847) (lf 131406606491847)) (node (lf 1071986468854513834) (lf 1022420480646676518) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 12147925139) (lf 3441023) (lf 1044917583901868054) (lf 12147925139)) (node (lf 1107986125593821334) (lf 1008919572671741980) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568621101206) (lf 8412724206189379584058) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2007269) (lf 6936615359831718608908) (lf 2007269) (lf 2007269))) (node (node (lf 33537051025429) (lf 136348368306220) (lf 8191201133424225517600) (lf 33537051025429)) (node (lf 4765294659) (lf 7896125284738862252062) (lf 4765294659) (lf 4765294659)) (node (lf 17114603743) (lf 9372081014206750490710) (lf 17114603743) (lf 17114603743)) (node (lf 140204243271902) (lf 7969840193544191967244) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 53328528777233) (lf 1035930177937129530) (lf 972878680487870520) (lf 53328528777233)) (node (lf 12175202411205714526218) (lf 1144037459110920236) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1876069) (lf 846758100450377748) (lf 1876069) (lf 1876069)) (node (lf 3293473) (lf 990869989521604622) (lf 3293473) (lf 3293473)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 8191246159524894654478) (lf 155655)) (node (lf 10625756950164884619280) (lf 1144016568860000314) (lf 8117504242315940200504) (lf 10625756950164884619280)) (node (lf 13893198019) (lf 1117019159478976556) (lf 13893198019) (lf 13893198019)) (node (lf 130307766132933) (lf 1022431474555158548) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476770955) (lf 3408215) (lf 882786895388983316) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 927828389891653660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781587041621250719886) (lf 8412724202890844700724) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501005) (lf 1022435873809694758) (lf 8389501005) (lf 8389501005))) (node (node (lf 47832446984211) (lf 139647037456389) (lf 8191345243114743496726) (lf 47832446984211)) (node (lf 11511308765289750364184) (lf 1144027563506122780) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12691900407449987498056) (lf 8486529196882861523002) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147495) (lf 5682263784414951669772) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888187405) (lf 139647037456428) (lf 972865486348337184) (lf 18143888187405)) (node (lf 1613893) (lf 7896134291938117009438) (lf 1613893) (lf 1613893)) (node (lf 140202833862863) (lf 9150621011627589025888) (lf 140202833862863) (lf 140202833862863)) (node (lf 1729451534465302624) (lf 936825693676224524) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 1204363) (lf 3424565) (lf 8191029990041315360788) (lf 1204363)) (node (lf 1351717) (lf 963883579015348302) (lf 8117504244514963456060) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 1135007169977434158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608413863) (lf 1022435872735952918) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 6125012669280108625942) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 136347495268380) (lf 12550824083) (lf 12550824083)) (node (lf 14027432137) (lf 9297996782744185028662) (lf 14027432137) (lf 14027432137)) (node (lf 1958119) (lf 891816086956720188) (lf 1958119) (lf 1958119))) (node (node (lf 7896026205551489900678) (lf 126452763508764) (lf 7969741122048971030554) (lf 7896026205551489900678)) (node (lf 94905178124558541550665754) (lf 1135033558256893980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272217) (lf 9371909871923351961676) (lf 15101272217) (lf 15101272217)) (node (lf 16577781975) (lf 7969669056758351577100) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636831121435) (lf 138547525812270) (lf 8191345248612301635616) (lf 34636831121435)) (node (lf 47834058006599) (lf 9150620975343705309214) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338141) (lf 1022395190134030348) (lf 6510338141) (lf 6510338141)) (node (lf 3260681) (lf 666610814337318926) (lf 3260681) (lf 3260681)))) (node (node (node (lf 122887) (lf 3522875) (lf 7305631310497920057364) (lf 122887)) (node (lf 88858040197222780681601030) (lf 1035951068658057312) (lf 1044953867785797694) (lf 88858040197222780681601030)) (node (lf 130306960629901) (lf 1144031961552699438) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257893) (lf 1044959918455324698) (lf 15638257893) (lf 15638257893))) (node (node (lf 927828394254614662) (lf 3342697) (lf 8191075027137100775446) (lf 927828394254614662)) (node (lf 103915996881045) (lf 1026919677798285340) (lf 103915996881045) (lf 103915996881045)) (node (lf 134154915709076) (lf 9150593966940080570422) (lf 134154915709076) (lf 134154915709076)) (node (lf 974947) (lf 124809468690494) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 837756401169678366) (lf 999883785980330010) (lf 14563877015)) (node (lf 33539064438813) (lf 819741997224280094) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057741) (lf 8486466157483194499150) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121531563521933496) (lf 720652910354235404) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52231030431767) (lf 1116991672695062580) (lf 990882084149510180) (lf 52231030431767)) (node (lf 8486466154191170060422) (lf 1144013269854748716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510288929) (lf 1022439170599796748) (lf 6510288929) (lf 6510288929)) (node (lf 3227925) (lf 6936669404126758780942) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598057) (lf 3375437) (lf 8191102047635353419796) (lf 598057)) (node (lf 7046897705) (lf 1144039658738401380) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929432590) (lf 9371765743541136310324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 109412288176133264657432618) (lf 846766896543399972) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013707411) (lf 3219847) (lf 8191183113528157863958) (lf 12013707411)) (node (lf 101717107957911) (lf 1035930175722176540) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881991) (lf 9371864826031473524794) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131061) (lf 1044959922079203408) (lf 8121131061) (lf 8121131061))) (node (node (lf 102815008776331) (lf 98965106622508) (lf 6936804522011184791584) (lf 102815008776331)) (node (lf 69823216705583) (lf 8264961087021922041886) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 9150593984532266614870) (lf 69825498701903) (lf 69825498701903)) (node (lf 1139544861982818492) (lf 7969741114352389636108) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 720663361889681550) (lf 1135007170716205110) (lf 990883183661137958) (lf 720663361889681550)) (node (lf 14564270279) (lf 1026933971449659436) (lf 14564270279) (lf 14564270279)) (node (lf 1013431976714698912) (lf 1022431474152505358) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490077) (lf 747675607630135310) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 8191327224318187470862) (lf 286739)) (node (lf 15100813471) (lf 1008918475643289676) (lf 882808885621538876) (lf 15100813471)) (node (lf 1663115) (lf 1144050653250650156) (lf 1663115) (lf 1663115)) (node (lf 9003074085041039229092) (lf 1044959918052671508) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624270987) (lf 3211609) (lf 999880487445446676) (lf 13624270987)) (node (lf 3959857203) (lf 1035914782559158300) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 9371954894725486215220) (lf 1712209) (lf 1712209)) (node (lf 2072813) (lf 1022420481854636088) (lf 2072813) (lf 2072813))) (node (node (lf 84023517546404981246148614) (lf 9060073500) (lf 6789122479731647971354) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 1117010363385823260) (lf 12416639157) (lf 12416639157)) (node (lf 103972048137830297584074776) (lf 9371981919621785370682) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800663) (lf 6936642381429482881036) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129505521677) (lf 100064618266670) (lf 7674728328156437577760) (lf 51129505521677)) (node (lf 11953940561512800755716) (lf 8265105202209998159902) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 17114587351) (lf 9372063005305799114848) (lf 17114587351) (lf 17114587351)) (node (lf 3227907) (lf 1044912086343729164) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3424567) (lf 6789095454835348815892) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 1135020364855738446) (lf 8191327249606954909756) (lf 88255274414891845003001860)) (node (lf 121510062301387) (lf 1135009369000722478) (lf 121510062301387) (lf 121510062301387)) (node (lf 8781695141208057757862) (lf 1022405086678351898) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13691363460) (lf 3506533) (lf 7674539171474529533974) (lf 13691363460)) (node (lf 33538930286613) (lf 100059182383132) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832836805) (lf 8486421108292781178934) (lf 14832836805) (lf 14832836805)) (node (lf 16040911055) (lf 972880880249536572) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797335) (lf 138547391594524) (lf 7969822186842263846938) (lf 2214797335)) (node (lf 103916399648923) (lf 1144052852273938460) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930329) (lf 9298167931624653324364) (lf 136904298930329) (lf 136904298930329)) (node (lf 2039929) (lf 6051225687487578062860) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165847) (lf 819754097288069172) (lf 747687702258040868) (lf 52229017165847)) (node (lf 98531217821732469624815622) (lf 9372080983420424912926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690018337) (lf 1022405085738827788) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 5903633721598635327502) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3195205) (lf 8191075026037589147668) (lf 1171591)) (node (lf 88859811120685952352403462) (lf 1117015861950873696) (lf 8560262135479863541828) (lf 88859811120685952352403462)) (node (lf 8707854109071898132620) (lf 1144037459110920238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915977) (lf 846764697520144416) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140973581) (lf 3457387) (lf 738672806421889046) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 1144013269854748700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587159) (lf 9150611981338590085174) (lf 48934106587159) (lf 48934106587159)) (node (lf 679987) (lf 1022435875822960708) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 1008893187010068510) (lf 6125057710773940551712) (lf 12416458905)) (node (lf 68723570810925) (lf 1035914782559289374) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843421) (lf 8412724217184495861838) (lf 1843421) (lf 1843421)) (node (lf 1121530463204868280) (lf 7969714092754625363980) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 86441664369572614550765582) (lf 1144013270459334708) (lf 828753595062485030) (lf 86441664369572614550765582)) (node (lf 4899528773) (lf 1116992771199516716) (lf 4899528773) (lf 4899528773)) (node (lf 123710025212113) (lf 1022399588314824718) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162391) (lf 8191048001141289992206) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646727) (lf 3490125) (lf 7305739396888977145876) (lf 1646727)) (node (lf 3959808043) (lf 1144040758115811430) (lf 3959808043) (lf 3959808043)) (node (lf 122609573945543) (lf 9297996781644673400884) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941675) (lf 1022425978070679588) (lf 1941675) (lf 1941675))) (node (node (lf 801725406134829203) (lf 3441021) (lf 8117414151631694954518) (lf 801725406134829203)) (node (lf 100617327796375) (lf 1008918473160097820) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 9150512904345811009594) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980582645) (lf 1022439175968505948) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627467) (lf 112159112134700) (lf 8117396142730743578656) (lf 12550627467)) (node (lf 69823216672799) (lf 9371765731446508404766) (lf 69823216672799) (lf 69823216672799)) (node (lf 52232641437727) (lf 9298185951520720978006) (lf 52232641437727) (lf 52232641437727)) (node (lf 8523604031) (lf 6936804511016068513804) (lf 8523604031) (lf 8523604031))) (node (node (lf 999887088878010510) (lf 918836587625283642) (lf 846777889176649784) (lf 999887088878010510)) (node (lf 15638012101) (lf 1026938369496236076) (lf 15638012101) (lf 15638012101)) (node (lf 843875) (lf 1044959917650018318) (lf 843875) (lf 843875)) (node (lf 3473695) (lf 7305739393590442262542) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 6051207677487115059220) (lf 1138821)) (node (lf 2617548835) (lf 1035940073407561804) (lf 990895278289043516) (lf 2617548835)) (node (lf 42336231399437) (lf 1008905279020367918) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892455) (lf 1022408384944848918) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3342681) (lf 8117459186528457113620) (lf 1155085)) (node (lf 12282405043) (lf 3087368220) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632502259728) (lf 9298194940028278063156) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16980484301) (lf 1022431476971077688) (lf 16980484301) (lf 16980484301))) (node (node (lf 118208171548823) (lf 100064618266652) (lf 7969714100451206758426) (lf 118208171548823)) (node (lf 136901614297241) (lf 1035951066443415580) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711885015) (lf 7896134317226884448332) (lf 16711885015) (lf 16711885015)) (node (lf 7986667575) (lf 7969660049559096819724) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569877) (lf 113258757996590) (lf 8117459193125526880288) (lf 51131384569877)) (node (lf 125907840311491) (lf 8412724190796216795166) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587295) (lf 9372063007504822370404) (lf 17114587295) (lf 17114587295)) (node (lf 3416479) (lf 8191291194421656813580) (lf 3416479) (lf 3416479)))) (node (node (node (lf 172037) (lf 3227961) (lf 7969687075554907602964) (lf 172037)) (node (lf 1026919682161262724) (lf 1035945571099918422) (lf 8560289152679581302844) (lf 1026919682161262724)) (node (lf 121509793849485) (lf 1117004865827602478) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500755045) (lf 846761398985261082) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 43432789794827) (lf 3424615) (lf 8559982887014198624278) (lf 43432789794827)) (node (lf 93091568025198314593337364) (lf 123151745138716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564237461) (lf 8265069186607118663734) (lf 14564237461) (lf 14564237461)) (node (lf 1958097) (lf 999902478013808700) (lf 1958097) (lf 1958097))) (node (node (lf 3825410069) (lf 86870478651422) (lf 7969840201240773361690) (lf 3825410069)) (node (lf 103366643826842) (lf 918821190502809630) (lf 103366643826842) (lf 103366643826842)) (node (lf 14832722075) (lf 9150621000632472748108) (lf 14832722075) (lf 14832722075)) (node (lf 66527500640313) (lf 693631312589963276) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 17044242358287) (lf 927840488345157684) (lf 828752495550857252) (lf 17044242358287)) (node (lf 118211393167559) (lf 125351036829740) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332555800657) (lf 846753702403866636) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162383) (lf 675618013592076302) (lf 3162383) (lf 3162383)))) (node (node (node (lf 139271) (lf 3342661) (lf 6936714443421567451156) (lf 139271)) (node (lf 1035927981061849222) (lf 1144037459715145824) (lf 8191327260602071187536) (lf 1035927981061849222)) (node (lf 52232238784583) (lf 1144040757645852718) (lf 52232238784583) (lf 52232238784583)) (node (lf 16712016073) (lf 1022425977802244128) (lf 16712016073) (lf 16712016073))) (node (node (lf 5435957261) (lf 3482023) (lf 7674593214670058078230) (lf 5435957261)) (node (lf 34638441930791) (lf 1035927976698888220) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426915254295) (lf 9371981917422762115126) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007219) (lf 1022431477910601798) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 1116979578067157022) (lf 7674584212968361459744) (lf 1269787)) (node (lf 16980091067) (lf 6715425577628246376478) (lf 16980091067) (lf 16980091067)) (node (lf 2072797) (lf 9371954909019137376334) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 6125057699778824273932) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326811) (lf 927841587856785462) (lf 8191183122324250886182) (lf 122606352326811)) (node (lf 5436416069) (lf 1035930175722176556) (lf 5436416069) (lf 5436416069)) (node (lf 123710025113761) (lf 1022408384407977998) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293463) (lf 720654009865863182) (lf 3293463) (lf 3293463)))) (node (node (node (lf 109961364422788) (lf 3440975) (lf 8191183112428646236180) (lf 109961364422788)) (node (lf 33538124849165) (lf 1144050653720461432) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439695047) (lf 9371864822732938641460) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859787) (lf 1044959919126413348) (lf 1859787) (lf 1859787))) (node (node (lf 10182836929063844724740) (lf 3359103) (lf 972859988790198294) (lf 10182836929063844724740)) (node (lf 1107986675685277846) (lf 1135019264605519900) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 135804116066455) (lf 8486466146488078221370) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 5903597691702104670220) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477275) (lf 125353251864620) (lf 7674692299359418548256) (lf 33537319477275)) (node (lf 1548449) (lf 9150422816960100646942) (lf 1548449) (lf 1548449)) (node (lf 105785658228184424395685918) (lf 9371981935014948159574) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114775790) (lf 8191183108030599725068) (lf 17114775790) (lf 17114775790))) (node (node (lf 18144022470673) (lf 1008908580172857402) (lf 8560136028093227171896) (lf 18144022470673)) (node (lf 8560262142083443769540) (lf 1026943867054456876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892579) (lf 1022407285298987028) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 8117414147233648443406) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 675621312126959636) (lf 1138823)) (node (lf 11476983971) (lf 1135019265209892940) (lf 7969885255928744820796) (lf 11476983971)) (node (lf 51132727140365) (lf 837769590141796398) (lf 51132727140365) (lf 51132727140365)) (node (lf 108203214782563297027211302) (lf 124804636590102) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 42333143965709) (lf 3375457) (lf 8560262109091584475156) (lf 42333143965709)) (node (lf 12550856883) (lf 112155286667292) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573321) (lf 9372080995515052818484) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449927727) (lf 1044959920468590648) (lf 7449927727) (lf 7449927727))) (node (node (lf 118209782210711) (lf 113258757996572) (lf 6936714446720102334490) (lf 118209782210711)) (node (lf 1116994424628740248) (lf 1117018059967332380) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123709622509721) (lf 8265105227498765598796) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130743) (lf 5903633720499123699724) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663780156267462668) (lf 126452897726510) (lf 8191291205416773091360) (lf 85837127663780156267462668)) (node (lf 15369576645) (lf 9371954882630858309662) (lf 15369576645) (lf 15369576645)) (node (lf 140202699514015) (lf 9372081023002843512934) (lf 140202699514015) (lf 140202699514015)) (node (lf 3383707) (lf 8560289126291302236172) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1220741) (lf 3391803) (lf 6125039689778361270292) (lf 1220741)) (node (lf 30239724216359) (lf 1144031962157006934) (lf 972891874627551294) (lf 30239724216359)) (node (lf 121510062301325) (lf 1135020364117164078) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282128667113555558440) (lf 1022431474957811738) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81605370723237347941498886) (lf 3211625) (lf 720658407912374294) (lf 81605370723237347941498886)) (node (lf 103915996995733) (lf 138546786975772) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443285653) (lf 8486466144289054965814) (lf 16443285653) (lf 16443285653)) (node (lf 1908945) (lf 124807723647038) (lf 1908945) (lf 1908945))) (node (node (lf 5973155865) (lf 810734803405406238) (lf 891797393312825370) (lf 5973155865)) (node (lf 1548349) (lf 1116979577059901470) (lf 1548349) (lf 1548349)) (node (lf 122060556288154) (lf 9372062994310682837068) (lf 122060556288154) (lf 122060556288154)) (node (lf 136905641238745) (lf 8191048000041778364428) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 52228882915343) (lf 1008905281637974068) (lf 7969840206738331500580) (lf 52228882915343)) (node (lf 127007486173379) (lf 837768490630152236) (lf 127007486173379) (lf 127007486173379)) (node (lf 53332555735073) (lf 1022425976460066828) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293455) (lf 8117243010447808053262) (lf 3293455) (lf 3293455)))) (node (node (node (lf 335889) (lf 3260743) (lf 6936723450620822208532) (lf 335889)) (node (lf 3825541159) (lf 1117018059967332359) (lf 8560280160873489334360) (lf 3825541159)) (node (lf 43435743043599) (lf 8264961099116549947444) (lf 43435743043599) (lf 43435743043599)) (node (lf 909387) (lf 1022439171941974048) (lf 909387) (lf 909387))) (node (node (lf 1812111379) (lf 3252619) (lf 6936804516513626652694) (lf 1812111379)) (node (lf 34638307581975) (lf 927843783054671900) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 8265060181606887161914) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135256306630834) (lf 1044959921408114758) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 10404098780955983101962) (lf 1144001175831429150) (lf 747685503234785312) (lf 10404098780955983101962)) (node (lf 34638576148527) (lf 9297969747952281223198) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 9372062995410194464846) (lf 1826911) (lf 1826911)) (node (lf 139104597410012) (lf 7231862344203410636812) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 87421577519247) (lf 1035927978779656246) (lf 882796790993633318) (lf 87421577519247)) (node (lf 7047094345) (lf 963882476215304236) (lf 7047094345) (lf 7047094345)) (node (lf 123709622460577) (lf 78071969857550) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244315) (lf 8191075022739054264334) (lf 3244315) (lf 3244315)))) (node (node (node (lf 5033271307) (lf 3211601) (lf 7969840197942238478356) (lf 5033271307)) (node (lf 90673421238057828838834188) (lf 86864505847836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609439662223) (lf 8265105214304626065460) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941613) (lf 124805710331942) (lf 1941613) (lf 1941613))) (node (node (lf 12147957909) (lf 3473791) (lf 8191246163922941165590) (lf 12147957909)) (node (lf 1515577) (lf 1026933971449659420) (lf 1515577) (lf 1515577)) (node (lf 1108004270018969750) (lf 8486511182484352008250) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16443547829) (lf 639588117061419020) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237069845) (lf 136348502523948) (lf 8560136014899087638560) (lf 51129237069845)) (node (lf 5033746499) (lf 8265060166213724373022) (lf 5033746499) (lf 5033746499)) (node (lf 15101321375) (lf 8486529217773582450784) (lf 15101321375) (lf 15101321375)) (node (lf 8523849849) (lf 8117414146134136815628) (lf 8523849849) (lf 8523849849))) (node (node (lf 10625473221738958618640) (lf 1116994971095728186) (lf 990893079265787960) (lf 10625473221738958618640)) (node (lf 13893214411) (lf 1035953265466703916) (lf 13893214411) (lf 13893214411)) (node (lf 57731139018789) (lf 1022420479438716948) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326241) (lf 999877188910563342) (lf 3326241) (lf 3326241)))))))
set_option maxRecDepth 524288 in
private def p40633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c6a066d38716ba4c8c3518753266a208c4e389c5271a14d40b7816d15964cb43f5879711d64a2406687f10f3624043b892b30e061c3c6318c81053e15e436f8c8b0f024c12944d3350af64c846458c9b0a924a22066cb5d02ae2b2c0b78823138e31e406680b9039a06447fa47eba71a2b2c0ab938716ba4c8c351875310461fac47d92b9264e1dc2475d38d159605bc99a8535138a23ac9c9933919364e5c3748c910d2a31cc0568bc301420d4c7bf5393a71a4cd429a932327262b2c5e18353242d4e5e3a9867f0eba0d4c5e152b9a66a208c2bc858d191631e40fc92b8a72b127424353938eca326a9c8c3ef00ed4e364e389c5266e4e3464d87810a9e322a9c7c6a70cf94e364e289c70aae4cda9c5c6350d814e2620185550a814cde9c0833b0a820a941539336a70f4e1c64587812686326a9c3c57f26691f6e47287daa70b1fec9c1c7a700d14e0633d8540906f237c41b534f82d64d22991c37116ba4d3c33793812646326a9c0d33526ff1e042bf8c8aa69f0db4631829f06e24d3c5ae537d919623b443a537b912a20ee44e883aa6f3144c2f253778c4e19623cfc79f10294dd634886c0a6e31b6c19a536d86ae4ce29b3c8cf0ccd1dd63548774a6731d943b1866f26714cd69b88acb02de4d7441189c7138a4cd464d937526da4dac5e18acb138a31cc0569366a6eb153c9ae53358aa60d5c99a93750cf60cd29bac5530a754dc69ae9375081e4dc29bac9c7138a4ccc9b9d36f06794dc62a7853ea6df19ec2a15333854a0a9c9998542a66b0a9499a853aa6db1534639936b880614ea9b4c79711d54d9e0508f9aa6a34d4444453638dae13129aed36326ba4d9637c9358a6c70d5c9ae536180ea084a944d28918e54d7664d8c8b0f024d729afc0e902514d7664e935b8d521dea9acc68f0ec14d5e14f8334a6930a7c19b531b99160d5c3c08c9a90474c6c33d855f10464d5c64e931b04e609c433d86750abe271c4e28b5d0ae615c49a48c79190205b401983bd018a12329abd31b0cea4d5a9aac36b048a435298dd355263632749abc55f0ef54d569aa8c81263632742af86730d6231e42b7882316b94d5698d8c9d0abe4d363918778a63f05ac995531ba6360cf49a68c7926aa2d742b5931ea6ab4c6c9a7c16b06794d1e251848aa6370a949a3934f18f215cc98d8b5ca69f4d3c64082a7053e0a9436d855f138e27149a9931b16ba15ac645816f00660ef497285010a3e04829a9c55f0a854d3e2af934f0a854d4647188fc880f102c2038032a69b15cc9a6534f8ae24d360b58b5ca69717bc30f53498abe15cc9368c78a68f1034207867b138e271499a8033054e0cf29a2c7230ee94d0e3479322a68317dc2fd825491931e7c4648666a67f144c10785850bd14cf63ae933b8cce23a447c88c8a6731b5c19a5337881e4cca99ac09302da4cce2068032a6634c6447e532f853e0cf2996c5f90bf600ca995c5910a854ca646b886ca64f1c3c640532584ce09948db53238df20d5c3b053218a964c7e9568c8aa63b1cac08f82f6a637157c411c16b0a85117e2f7883f10861e5c3cc881d116a233c144861f08be199a3cec79d1045207e40f931991c622da98bc26f05094c561d4861e8a37146c03b531391ae233a988c77111fe1e644108284a61f19d419a530d85220c92985c26f05220cb2984c72b0b22047c28053078df2155c3af53058df2326a981c55b26031be43af52ff90b222f297ec8d710414bee41088d711fd4be6185806910721e9e46a87a685a70e041e242378082086411b42c985921b5c16952f78f8a4bd647387f6a5e703540ff52f181ce1b7a977c29906694bb6090872b02454bae14b82f6a5d300fc14b82a302014b9e09d813f1fb54b9636d84f8a5c713a436f52e1807e052c03b42578c4e0fa412b52df843208d411986ff05994b7610c8234a5b71c0416652d980aa0e0c1ff83c2a5af17d42fc83a2a5ab460c1ea918c88ef11dc96983c9078e11bc1c08448a5a70f8c1f2844888ef11dc93452d182a60fd496652cf84c209948a7425780a6095a966c05300ed4b2e0728100a59314e433e52c781ca052c08052c5880619f212bc25700620f1a278c4f10dbd4b0e02a83e900ed4b062fb87210dbd4afe07282c5020102a601e80a89007239c40152bd80a6086412b425980a6096242cc8e510b112962528076a5770cb40e8883f11da1faa95cc0b903994ade34986f70ec14ad618e8076a5671d4c388836f0ee123661f980768cb7196c3ae88e90f3e20f446c83250cc61b4232dc65b0cba1b4419292b191ba238c42052af8a9e14942f252ad8a9e15ec93f52ab8ea60da494392790ee14aa60508f96a54f155c94f52a582ca05a401952a391f220f2950c20b022a07ba94fc5950a754a76248929b87f6109a94cd20f1ef2107490952758d1649d2938c5ed0dda1a149385297823e13f294ac29905a14a4e2fa860ca5231f4c46f87baa51f1cac36f528d844e09ea945c4030a814a2634b8764a50f1d4c1b4815b068e09b4194528586360b32941c3ed0e89072e08481caa503163493fc4090a7549f62c6926ca4f717d41d08614a4f323ec93bc8ed107d49d6050827ea4e70a3c192527184561812937c7b711ca21f2936c4090a8549ae148832a91ef23e447b526987060f2a933c7250ef949962ab853aa4c715841fd83a908c5) (ReplayFast.packedGroup 6 0x15149fe461f851a17b447888ef11ae238c45c882f0c3e187417083a50c6a17fc1589062a7ef17dc9fb54058e3e0a7c8e882550c96500e37993eaa8032104471882f05c54ffe8da90cd05b646b2414c8291033235c40c53fd8a4a130a9fdc03d008612a4229534782f638ba939c6ab268d44361379272a07f44347a0817b207d4fde325871b10d94fd63798746a7cf00fc01e804127e921e646b8878a7bb38047a2817b222138060b981871e6922b601f804127cd20fe7008dbb030e394a213c4270c9629ac31a804327d229842f6803f00d6006c02089a504aa1a7c41f88ad13ca1c54122861d116623e445393dd0dea0c6c167829914060d7c8d753dd8c6a010c9f48a610bda272437686030d0a2602154c2a90dbd22b645689c923b31bd48ec48ad862a1c7c4d2806b084e192c00d8255107e18d402193e914c217b437682f505160a7c501875504de260434283410c06229c45588ad11f2238c46b883d102e20a4195827f057205ec497483f884e192c535869f0c6a010c9f48a610bda00fc02093f713ca1c54122861d116a23b441f93dd13921bd418d82c9059e0a6419f828b14064fe63aa826f06be0c929fbc04327d2298438f831505ea0a5c9ee89c8a7eb41648aa81871eb94fce15a93f1915a235c41453ef84f64fb645588e3102d4f761158980a78318749d38324a5634bf442146d1a5621b428ecc03f00820a5c9ee44278082109c8ec86d50bee29ac035801b134a0954731824527dd4766213804327d2298436a86d90e8e2604115831b1391425612e8e8aa1274f040345063807e010c83190930c3242528e8c31505e9109e37984269147010402191ab23b217fc8e8486d8d4e18b23bac59d0ee9109e2138a7b10431c6432fc6a90eed109e9f68a2d0d561b042518a51084e1c0c38d871d0e3e29ac51d89e50d36158c32f88ff11ae208434d89a513020db4122826b0509197e3a9877106da2692213d3ed145a109c4ac8747081216542a186df02d6006400d93eb06360aa2213c04327d229849f68a2d0d561b0424784a3093a1d149f88503143e1a0c528803f0992151449781f90b96228445188d7114a21b448084270cbe4acc9f74427884e02844c053f194a2158c28b8a3aa7db4fb42b3856d14a228ec38e851d0e894fb6035801b13024fb4535871b0d4e18b43a3831504a54fb64d293ed27df4fac4f253ed8e1a09ac350875306da091498853eb862a1c7c3a353e98bea4fa245bc8b711c621da9f4c6f10ca218329f3c31b059d4f9628b84f8a7c7235c45653e1930a1e044b953df939a1e044de53dd862a0b3a9edc525098d1ede02388e50f6e02f29ecc047017a0dc405f53d7892e081c44188d50ff51e9646f87a500d11ffe442820110921ffa990c497264201a29eac8ab11c623ba9e9c14500ed4f462958748862f0c5c03b53cfa732236c3a453cd911a1f3e47287ce91b7053c03b42dd8d3a1c543cd88b505ba23b446d86d093af11644eb53cb88b2135451353ab84024eac3e947c591ce1f129e4c34517a94f1e5e393c5868a2f729e1c3d90a214f069cf87a2a77f1fe410453bd93b61e044f553bb81ba043297ac14702411ebe97a87aea7730db461753b7851e0a4463253b585c623f49d9c8e3105d237647188dd0da1224646f8890a7631fd49d7c8e50f6d4eb644893ab91be1fe29d4c70d0d3613fc27e855f074a1dc4998861aa74f324442153a586be33729d1c52f00ed4e8643f939f91ce1eba9cec2db25f14e6e08f82f8a733054403b539786c60d9c613539386920d144b2538d87e21d129c3c0490fa204329bfca41148601da9b8d27710594ce628887a780d21e9c4495321a6421e9299ac3dd027a1714288932789324c8e448932191be220298dca6514ce01da989c51709f922261b987488fdf09b41a483288fdb0e0426044678fde119c2e185c909c6073c44488e30fd91fbe43b887911c6235c44487ef09c6171c0e752878e421ab43bb47eb8e2e1faa33fd3710eed03364718888815b19fc63680cd193a4cd43378669138e27142c7859719022d749898c9b0d2231cc5e18777250e1b6c392833d18c64d7c29a816f02122b2c0568f2981423ca2989c67f18da4cd43378357067214d499c487b914a21ea986c15300ed19fe33f868f1935211e42588468cff19fc5e152878a8e15f464552679062324646b88b88cff1d541a4926711f223a49438c9d0cfe19b4348868d18e63244374875d0a8a151c645857d0a754c162c5877aa50f4c3493388f911d209b41a487550cfe19b43c08c8b0d221a346398c910bda1ba43ae8545255a150463c81570d420fec19486672626210a933c349107a499c64e930516ba4a1c5655305869220f49338c9d260a4c361b38c18a60b0d2441e9267193a4dfc41e875504da0d2419481570cda150a935c75506c64c32933c26d260a2d742cb926b24ce318a982c26d0cd24c1498ac75505220d84192530598c64ae63928776a5134a8c474526b8eaa19b493581570a85499e334926690e723e443948eb8bde4c52411c6770a811fae08482e48f370ea430d47998dae0a942608395006503360668c188f2f152434580a1253903360668c9b0f2e1e046454797a70e2d7499a857b18f202e43cb88ff0f32208499186a3178609ac14340cd86ae03323cbc0cd26461a8c3a9933510461dc43878c810af2)) (q (ReplayFast.packedGroup 6 0x1e4400a47938f2600523c7c78f00291e363c68014864b1d54192432d8eaa0cb2193c755064d0cae3aa832a8ebb1d443ae47718ea61dc2301c5ed0c050e0e02a83829f3717e47cd52f580a24bd2456c6f5115921b62fb886c92f712744bd53fb8d224fea93fc59324fd4bb602892ec85a70154169535f80a24d7a963c03f258d4b2e01f92caa83f0214054425380a6094a12ac05304a9096e029825a878f01541e343cb80aa0f2a1e2c05507890f0e02a83c2879301541e4526980aa49a211ac041046908962fd8224870b17e41c24101807e0402064c04f019118ce2fb863282470144091412580a20492094c0510251049e02881268197013c06540c5809e0312063c04f018d02ae01e80aa815f00f4057412180a20482307c5f50c1d184e2fa86128c6317dc318462f8bee18ba316c5f70c5918ae2fb862a84670104119423b808208ea11cc04104710e8e02183a28c2317d430846158bea18529f4c68d27d14d060299340a5af010c96b537da6fa199aa0ec6692829506e05992f8a83314942f554178a4a1d32a0ac7190eed1e2e3c58014a8270424870541187a24c82a07c2d923d55036062808d011f023c33e540b878e17e436f54098dbe03bca0154078cf21b7aa02d40522ee170c8bc54058b92171c91254038cf219dc04a932ca7fb488430c91dca7cf11b42e784ac88d71a6c30e438388d60e0c1e253df8daa1b643a253db8d4615cc05c92b325f60a229e8d3d10ada15cc5c953d1971a15c46a553c18de24e4e3288744a71f1a14941c22b04f5490e02a84fa88cb0fec2488464a47b1bcc9e851df8e1a1c3c6ba51aba356159c2b18d4aa35735542b68d688c1b1bc4941860ca23b1c7437985170e911d3e37993da8e9b1d34369874ea1973e2c846818723113e6e1f383ed07093d5e29693a2948b05cc0c38f3c9363051c0a2874892f71aac1ff848892d71bcc36f4927924e062c0c78f1a924f42840c38f9a919f3d1c82281952311232e7ff924308b248f241ec05100a60bf2415cfc31dee05ec7d0481f9f9e3eac0bd8f048c3f1bcc29487448c0b00fc02188ca884f23dc453406b884e010c9f4803f00d6006c020861f0c0a1bd418d88ad23b20b2414586db04a60cfc3a393f70c6a207c410883d105622e44c68363135122e61b3835f13d120f64b4896106be25aa40fc751007e010c40f8689105609b4192883d108623e446b88e91172249c467899c924f249c4ee8a59105f17bc41749278ea200fc02188cf8dd21d74465c545099120be34f8715219520ae3448751007a010c4fc899113a227ec2f686e904d6091434f87150c3a22cc45a88f911da229c47488cb23be180240fc97b12d225844b585ef0d3e1c54122826f27811816213861f0ea2010c9f48017003620bc4108605131227044d889cd0bda1a0413783670d464f7c13a881f11e223a446b88f9119e20f4333832507f20a2c415926b135a1c7c8e8482b80d6006c9a0938f04a9207e02193e913821ba434087511055181641084270c3e20bc3a8804327d21bac40f86890c0a26744fc8a6506ce44343c0883d124e2902302c4270c3e20bc40f882100d6006c115860505aa094c522899113520d8c8d54a45a23a09ac9fb822b0d121bac3a88041235e091453789fb0f0249ac7ab8a448c0b109c30f882f103e08ac2f686890dd620843a88605132226a4147826d23561db413d881b102a212c47c88f511a620f43ae8667065615141fc91b182ae1502302c22b084e1a24410882f04d646c4302836713d209ec2f686eb102e238c45586030c6a500a302c26b045617b434486eb0ea200f40218a070d4609ec40b881b11c6212c45588f511a618148efc75d0cce15141fc841508a227b28d8c22b084e20bc8d5c04106ba46ea88ec35f06da281a40fc9611042187c40f896b06ce261240fc8210c3e207a865c2450c393d5e41e892791f223a4415c82b0eb920be9c989b1069e25aa415c545007e010c9fe479f8f3e20f240fc6eb0ea2010c9f4803f12c225ac4bb910d0d0220f447c88e9105d187e30f86f5053222b230fc06b0036501412993f7008200f402193e91042501c30f881f069e26244e689c306da09148d782771ec9207e01f804112c226144b2897b06da09148d782b320c1187e035801b04a60104021861f1eae1c4441589891382270c351826b06da17b412291df235e17fc30e881f050920ae035801b04a600fc020882b133a29641b68245235e476c83082b106e6473a415c68900d6006c1298071003208ac493812110560dbc1b6893890570a343758041235e433c16d882b0569249e14686eb00d6006c129807100320104493836d10560ad416b82d921961dbc3c08125236216144cc482b8ea200fc021882b109623d43ae85450de61322493c041235e1e04493824513324f9c4864927948a4f9c4934f57807e00f402089a9139a2994537822b048a46bc8d690531eae0dac4ae893302f6061c88e914f03a60dd486582d92355187e3a8803f007a01044b0898512ca25dc4bd86a306da1c443758681048a46bc7b290610c3e1d740ca890aa80f27744d689e9131a25a4340822b0d4609ac1a7827b069e08ac37486810bda1d4440b881b11c6212c45588f511a618143ae86670f02151420a89d927f627529f3c20f27cd418e2f688a7104a180c15a863505fe1d1a417c75d27c2) (q (ReplayFast.packedGroup 6 0x11cc8c0918b1fae12bc1c091d1038a185ca7d83a30bfa18f43dd80bd00f201ec0558f468c7b037403280670f8e1f4c42e80f702160c0c31e54fba08a01940308411087a3d1c467807b01ea1ecc05254f98a3253e48c294fb23020f6ca7fc6bf231953f607994cf021953ee28c94f9230a0f34a2786bf25a953e61e683d107ae460ca279180a9ef01ec05f54f581c2057c08687d30fbd53ce04180c6a9e31b7436c82f8a9df10242ca8542a9db1c7c17a54eb8f761f4c086539180864e42008d38300d21f54431810f00220eaaa74c3dd0b8a036499054e7a7aa1802a72c0e10215538e04080bca9c30f7477354df9db23a1c30c8eeca9bb1e8c4328644a9b7363c31b8d84a3a30f8c8e8422d842e08b2a6cce0f056639da470c24511c14a3e14f928ea9af21d44348796a9ab1c7c4b554d38286049aa68c0f3299f1f143e854cd86e2532e3518770a99306dc7eb54c781723f5a46bc4910f2e235c4398866a98b09949c154bf853e52fc95c54a7866e0ce436d86750eed1ece3d987c8a7431c7ca5340a7a742029aa61c0e90245530614682e2a97f19d419e435986b21d82a5ec0a1033d52ee14f86dea94f1bd4a5354b98e021b7a47cc6a311f152de11586ed0c0552d618794b3852e4b6aa58c34511a1526e38f949aa95f0c3c1bd546d8df21d82a35c35728d651b43b054ad8e0e2372a55c6fb06b61d82a54c2a104a9529e1888748a94b0c5488e54a38cba1d72a50c29706220b2aa4fc6ff0dbd527611582b4a9371bcc18a8748a80f0a64a0392eea9330bfc1715497a6d21d72a4ac2450fd5524e203867c8f3b02e41fd82890f3a199a987c7790ef61b6c987547f8dd61a24a3f54918c6a20baa47c083006518c63788630a91b0d541bd548b86360deaa44c71d290551163759444a90f1a8495954858d0e1d72a41c6f506361d22a40c1410241499e93382e0a8ff0d3c3ae547d85320cdaa3dc273067151e6136834926290a1e05c86a5050d51de0d181a721ed51d6094935f01d60cda9c2d38503fd51ce17f911ca50b1bd4942547185220c9aa37c147024d51b6334866f0cfd51ae36986d7261e1ddaa34c24523b5519e0a78212a8cb131426186fd0745518e1ca84c0a20b0a64166500fa20a06ac807546182860482a2fc4c902a20fb42984799a71215540b78798a8bb0234063545b810e02a299ac4032669516647987e70339515e1aa92eea8431924a105455a4ca19b498353518e421ab43be44e1a6a21382a29c84b110151462018695074250c42e98448843b087411946318e3619243a2850309be0e9431586310cd2094c10c860ea89f0e041e1544d8aaa50c4a1083a107ea14c40a684c8a897088412952f1a5e20aec080544981d24bb2a23c7190ef151161a8875ca8870e2442480688def1a4c37b875ea883239c24346558caa18321cec695073a4a4aa1fc08b018950f637985290e9150ee1fd930aa873145c3a2543782960402a10c695284150d69788100a41b1cd4398920ca4c3498490454338ab217aa235c26704be11aaa18c55507421302a17c78d0f7150b637e9292a857022c06354298e321df2a13c5550a7550963408600a8471a5437e942187424a4aa08c49111ad4f9e13793e6a81b1ac43bd53e786961d749448328a7b71be43b153bb8d2e1d829d4c6b1268949863999260a747139c2985367a4ee234299ec6970aba1d7a99ac5510a754c462a7853aa6171d44137834b26794b7e0748120a57f1a043ae52bb84de0cb2931c6b10ef912163398484a3a30e041e3510d82764be2831c6ed20c5119e2b4846685bb17bc16e4e018ea64ea23ccc2a70f31117e352845e948b0134a0848f98ea64c42476c7552575196e3a8865a91cf013ca0648e589564e8a471c04125bd23861b593da8c1b17d430648df81b24cd23cdc7130f3511de02a847691af1a74931442f885e4f9a235c5ef08d523560c58a4491a7062470048d18eaa4432466c0492775231e14f91d08fdf1d543f748c386be4c2a460c14b257d0ca63aa83288c0317b430040f3806e03ca30dc5ef0c3508be01c822e845b00e4116438b80760e2a1c4c03b07110e3601d838c814f00d405340a3806a028a052c0350149043e024810e821b0124086411180920442085c049021503de01b80f68177011c05d40bf808e02fa05ec0470179030602380c08493012c124424b8096092a123c04b048d093e025824e81f300dc07c438f80760e3a126c04b049903d601b80f4875b01341d643af809a0eba1d5c04d07550ece02683b2876301341d8461d8bde1872434c8ed10d122a647688a8916723e4459479191aa1e42429c8d510a5201646a88048f6723543d948a591aa230a3dec8d50f79220e46a888290bf235442f478f91be1e3a42ec8df1181214646f8850901f237c40747d391be1f4a3e3c8df0f8d212e46f885c9037212c40d47f390961fca3f4c84b0fd121be452886e8fe322943f847e7914a1f9a462c8d726cd22ae47188e0904f238c413485791c622aa424c84910ad227642488c6912f212444b488590922212431c84910c5219644e88c4902322744084807913a201a3c6c8e70f19213e473884e8fbb239c3ee478b91ca1e2a405c8e51015199e46986668f57234433347a9919a199a1fec86507f901a63d580688f471ea403447a18f4601a23cac7a100d100563ca80148f23) (ReplayFast.packedGroup 6 0x62c6d695ab1b5157660c78183032a38bcad58df4ab973bc40bc95caabaf195c360538d8db21b541f9938cabab15b45c455d382d2059499655d18ae6350aa95c13504c254aaae7ce4d1c920ac46fa55cd9dba3bac26a8e2aab97391c778818b031e383c6e595c981ca571e042932cab8b1b543af537787d24dda3d3c7a70a11570e42f8892ab83051c276812494bf1cdc2ff8a5eab7f214c44955bd88121222addc4f70dbd56e63fc8206ab6f086411955b58df24cf2ad9c29f0e520bdaad8c2a504e20cd2ad7ce371b6e05ec0ba8dfd1c9e56b60a48100a23f094c319401d803a4e2282bd11f1eb605ec82b401d8aaa00723ccc16f28f5007600e82990dae1e641ca84c92b57053496543918d22129c1c8844cab533f7c86381c32315569e35e86b70cf95676028804f03e156660b5933326e705ac9b9435986b24d6c5609599156e55ccace8ab9157d56761ac8525121a243c83184ab256a565635f874ca0c717a410880770cae2ab61bc874c8d27147438e869309564ad43a6864b070613e2349c6730cda17a4360821129311836393940686b35654560860d0d262af45569063157e1a3c1ac5063ab2a2b043498ab98efe2af2556c6fb0efe2afa349c693156a183428b94888c1b56545608693156a157c486890f155a566455b95730b02161455f8ab314fe1dfc55e959d0e3a183455c95a7155e0a34a4388f7152e08ac1a786f320c5569e3498ab52b2a2b04acc8ab72ae62afc3bf94a515795696353864b0d81183638e868d0ca24f04306852100ed568e26384430989566e3de87e0ab2b1a4c55a93b58e46197a349c69314fe4ed42cb8ac0a76b4ed4349857f14fd526632b8076a76b566455b4693ab2a566caca9573157e157c349890d121e15f42bd8ac115661dfc55e959d29322ae49da95a10c6a192c55d879b116a4c6445488fd0c064acc557829f0e3e231c9a086df152e1bd41158aacab433d5c3a653b58e1e0bfc18a831b155e2ab4084948706de0a349da54998e1e157c486890f0ca21bc49f58aaf0212521c1b788fd27660334a4c85d30956567e95a874ca9331bc432893eb155e1a34486890f10de2aec1d48f5709ca1d343679498ab3b55cc55f8689152d566e2be857b15821a84559479b8bde1e6aacacab72b2a2b04accc7830f022af455f83572b2f1bbc9ac5595956e51ac55f88210f0a2af2ac9c143024556460a28126916722cc47453338a86103c999558f87821c9c27c53bf8f4a4efaa5dc71f297556361fd8462ab174c7c0b5867b067956262ae8764ab0f05ac19b558586ae4d5aac1c64b27d55606201932aa4f71bf493d557f8af214f2abec25505e955ee2048482aaf3042487455778af24cd2abacabf2ae71a3c98148af903209ea437c6470d4e1b02106c20d0a3e17a2212c601084a21bc45755678afa1df2349c6e12ace2adc3498ab90dd21bb455f8aad0ab655c61ad8762aadb0fbc1d14693aada2afc349956726062adaab7c68d0ca2183c162874caadb559c55b86e3157a14943758aad2aaf1944aab5567aada2afc3748ab92ace2b043718abd0e321bac55686e1063619443a3556daace2b0498386690d262ae43729415157955ae3929569852e1b7aab3d56915721bb45568781157e1a3cab355698f022afc3499306aacf1e04a558abeaacb09b4192556387424fa2ab0c7290dbd557e10c8252aabb100caadc40d0745072e1b781caaab31b6c165555786361d32213c4270c01555638f831125d5554e0b59388aaa30e84264554f80d601daaa6c73f0e761b7aaa5c283048d552607481250e520a8412882f4aa8f0494aa2c0eb0dbd550e04180a8aa830eaca9fc8630f8154f601481d5018954ee0a384ed0245114e06e80f68897114c336844a886f111c21b867c8fff03643ff8492aa730a94138833aaa6f03cca9ac3052a6720ec3e555318c320922a97c0d90ff22204100849303421154a79552d83420312303c03501ae1e5221dc60708760e8aa95c0d5006a012406e87a10f8a54a235cc66f0cf6113a359c6b90d6619f2a94c18701e9549e06f817301e91bfe37f8614aa4b218c3ec448b81e2131a242c4850915548e1f483c8a84f100ca1355218da61312a8fc8490f9954760a885308f6f02043db551b87aa1e92a8cc29729d9545e3928778aa271bec3b344418862110433e42fb84c600e4024813127050bce17d86db05e5541609c80dd09aa043a96ac5310de61c6c36f46238c4646041ed83d72a0a4632311c62300864b548c283d107be460c961918ca5ab1afca8992d4aa2b11cc0645513879a010c311805500ed5446151829d063d543ea2785130959543607686deaa17037407a550981ea533c46640a381e6002c051550785da0b9c36f55058d7e4612a81c0df02f603d244dc7bd113553fe23784f3078518f6158863c8c47188c8c383dd230a0f84a7f54f9810a02aa31ec06500ce08bc07c88070f95188e0a99169028e42fc28c863d230a0f5c8c083d1230647441ef918d0c4e457c16d94f90d5e185c1e683bf096a188c0a6904501ba01b4038806500ce394c32383a3095e0ffc34886df2312113c33e8223010e00cc076829d222608e40bf915501ea085c3e1880b0495540616d8217049553ee03d80bd014a4e7c3dc463da9f2115428c8147217e053482280dd02a645a403083cd0d7e463496a83db08de)))) (q (q (ReplayFast.packedGroup 6 0x12fc36f55c3ab861422008c4d108ae0eaa001c011000600043ea810eaeb7012409987a4aeb31bc4307408f8192599404757578b3613eabaac4752ea7078ca1557518c1608e2ba7c17f01e95d36133813f0f495d2e09f87370a21002601d88510f4a00241c45749856203e23d7c7af04115d1e21f94f8acbb0694b2e47fd900e1ff2ba2c15127215d0e38e8500ae83024c048867cae7f1bf4b7e44718c4211c41e2573d959a1dfc567573b853600cab9cc03104695cde35583ff0d2219f2b9ac5432e6705b40195731828601da9b8c29105ca4dc4192572f87ae106cadfd5bf07115cb634888e712f55cae2fc85f70db213e4b94c3e507895c9e06895b8ae4b130c260870125954a46b4580e125215c8e9d787cf017a002c085572186e202e47d347f38fe6072ab8fc29906aa4a123f9c7f312064acab8ec64b0e995c6e1a48ae2ae334cb437983810dbe0a94019570d853e5c320e6d71503995c5e2c7853aae2b1fc44805713861e4baab88c02b005e5c3e0b88540ae1b0c5417b570ba3563642b84c0a908955c1e353862aae0b15040eb853aae07164429d564581ba5912b56c3d706fa115cb565701825a542a278c4f1289d5bfe9c188930a1d5bf6346860eadf71cdc1588c80adf31f5c08556f780f65bda93dc69524f55b9e14196e6adef033c05256f587e201dab79c3e700ed5a36040968cade306f4b4656ef8e621442b76c1db04255bae23f81dd29e55ba639b850cadcf186412656c588b602f2273c3e702a2139c2ea92d5078d424e0bd807d01ae424cb6256e585620c32b71c49d07455b8608796dfaa4a0ebab6ec7290cb14a46948810a90a70df4a82885307195b6e0a89682adb30a7496d5561805a094c12a82a32ac15b5e01380a8ab7f56fc28456d582a61d0c18f56d3875e5b46b40838cad9f189c12d56cd82f65b0ab65c3e9078d5b2622180aa8c131c04304549f852e527ab63c43d09595b1606b841d01495b0e03e80a4ad8304d40d796b2ad7f2e7c5ce877f17355af609781a327560432b34c13104ce042c18587d790761f5ab22c12d2cd25912a61c1d329855aee03d96b9819e02f2b5bc15325995ad61f383c2ad670374b3156b1810602aab57c43d01555ab626e83aa92bb257c4ae8076ad570fc42ef8530ad530134a8d56a78dea0a6497156a58032008403b56a3802e007c03b568583c25a12051d39f01455a861f884acad3f0fc423784e707855a7600580a4ad3701341be9442ad331abc3164a4584c600e409d80d914895a5e1619436aa4f04d4a93569585864b1a043c087011219f2b42c4eb2d094dee288937b06195a4e30583a2ad23116c0d980bcad1f0a0c05d568d88b202f2b45c1b729c5590601b9640ad130df430c83acad0f156c9ed5685828e530ab41c03d00ed029e1eb80d3083a01ec0538494ad03213c42d53a98b324ea2b3fc1e12985197626a810c886310c404480aa8503037c15880f284f309e432e8280a75b08049d68508acfb174410946098c1208dab3dc14709d6048ab3cc7a310760c12b3bc811049559d601c813300920f84a62567381d24bd2b38c3cb00560322b37c47f285559b628b966b8de6131aa84c12d01ba06ec0bf9508acd3533c07a400390be4e0c00183aaaccf12b43488450accb0234064566383164bde10092f701e959861f1847f289d597e01d83d92705597604080ba91a7234c78381771e1d58eeb1d818d02ee36b2b2dc4d51c59596609d8306acaf3bb42d78ef2acab022c99655c7ac4e571ab29c05100a653c29cecec91b763a4473f8e1f04ce00d406a813b2739594676385af1d89593eb1b8e651d1e0acc6fd564d81a2379ab25c6d5070e131ab24c2af026e03cab23c12d2c8b037408556338db21b7417e883d0236500ab17d62f1daa0f5c7735095ac66425473b5643856608b2b20d3832c7f1f2407a563d81060312b1dce3902ea36e2b1cc55d074558deb1b8dff055a37dab1bc2af056239a2b1ac43f015558ce13282611cc558c601d80391cd958be1ef83db1d9958b6b16818902ee37cab16cdff02e638e2b15c0d501b23702b07d60f1631028e3e280a2ac532bcc31b8af0ac4358846dc81871bfd58860c49620ac4f007c0555625858a57e2b11c083019158860c68da8abe30f9caf8561fac3e396c72f85ab1cb1587eb0f8ee10b5e3b92b0fc5c50b663baab0ece5502e638eab0dc8c510860caab0cc12f026a389cb088e08ac2f04349e68508ac2b224c2885613a59601b4ae456118282038c080560f8bea17dc58b86371629583674d87371dd1582e01380aaac1317fc72a5607825e0432429c8530fa9581602680491c45580e2e38e60ac030514affc6d90bee17e427f84fd08de0f12afdd5fb2bfb1cc43998e98abf73a7c39a8eecabe757cc2e285bf1dd157ce77185bb1dc157beaf795f2abf317d42fd8238abef57d472a52d7ab6a4b5aafac5c91d9957ce72c85c31cb557c62fb85f909ce0f1aaf7c5c70b923b82488c911122a01da486c90d121e01daaf6c4392bd70fac1d155e985b6384aae4c03f2b91579e36c86dd05ed579673b8e0f05623a7a1c7c06910920e3aaf1c43d0981578647d9277064d577e7788e6102f2062cae58e471c1e01b496555ddabba37140c38e0aabbb062c0c78da8abb739942ff8e92abb3576472e8dc5030e05d470595ab1c855766aec8daf02f2) (q (ReplayFast.packedGroup 6 0x61763508c3e8a371a9c317420daed61614106851b0bd1616e32687270d4e0eec3155859978a0d0c554585786c660c4ab28acca63f05ac98f867b067161560a08124b0a702e42b98ffea9830c0ca6057ffaffe4d12c28d83104da210cc27c8192f4961361379842b097191c31558498d565cb2c23c59324d9610ec218324b08b0d24a3c9843a5121d72c20ca570efe294ac1fc157118560f641382b48f3b0dac2f7879cb0770784a3a583989f61cb2c1bc31900ed60d605c8ff4b067014402781e6b0630d1cbb1582f8da6197ac16c24510824ecc170558f805a05c2102c58d2b1e49f2101c20300ba0812bc5c49d26e9222ebc5888a916722cc4175823b046340ac15c70b048a20bc39982e0a94749dc9b494a3064960a63bf8d0291c309ac4705827a9e65d54227582587e612b23cec2450f39608e3bf8d04b0431d5413697a187f65e82ac7c7270782563cb398500a66705ac2c893332b15607e2cb95988b3f1ac42cf877ab03b19cc3bd53eda7da4e3a357c7290d5d4fc611594b727e20ae2c0dc6a102b60da42b99819abc21dc2bc4c5952f11605eba08170b02b1a14c0a5769aed20caac0ac28f068255941159768b0274b741795811a546229a3c7c6a507f623221fec78f07f94a4e3469292aefb5de4bbe853aaf6f17bcbdb580f8c6e52dac06d5b104a9602e137832aae2f100cb8b58098e56047c2c884fcaf630a84bd8533b87f61a9499d57ff8ce65ffac03c0ab29f202242a058058e461b7ac01c68f0ebd60062b98d54afff163c2a157fd808200fc16857fb84ea19f2bc0c1412f015fe611382caa9b7536c6c555d58e5221b2ae8d5d10ae25752ae8d5d1171d5fd635197f4afef07bc0f5808b01915fd63508c3ca4c7164c931533d8df64cf2bf9c8d118994d162c79344afe30cc433e5789893a5e22bd4c691093a5ea2bf7cffd21f206ac8c457ed893a0ffc22657eb8d0e34a2a68c0dd025a5342bf4c1931e594e1e3c6812d270d5f9e2cf9350afcb010c0208614afc712a434885512fc3100c227411d823a03babefc72905e952b62f794acafbb4a34307539b8e564e6abedc6371a755f6644c8576afaf1b6414f932f02ce20f40b1932cafab02847c557d38cee1b7a357c6af0c555f46b9d86deaf9f0ea491046638cc61b3419257cd881214fa37ac71f0dea0c443a557cb82f63d42be4c16b06715f1e0b5932eaf8b1c6c315543b8d0e1a94a1d57c380a6015431947fd8ffa08babe0c26b2f495efe10c8254af7b02f49d8d3b104015346a68810a91bb17bc46e42a9805e00c415454a18dea5282bddc6850c015ee62f7869d11895ede34e88c8af6b1c9c1c157b380620e5cbc657b1854600cabd7d7110afe5de246ec71311b95eb635687210c5954be3d2952e888b0ffc22257ab805600bc0b8449b89365ea61ff844ea58b1a4496257a78fce067abd2c0a10d1609f2bd1d0811efe061c8bd57a18d162312bcfd0c3038a3f6abcec193032a45ea7f8cfdd218a07148d34fb39f6645c485d81c51fa53ece7f890e703663eca80ad015209e07147d044458936122221ac435088a19f2bcdd13122de05d47ba5799810e02aabcbcff722f606ac87750cb810e02a2467d0cb119e062c0c78f10af2b19d433c867b28815e4e028804f03dd5e461978540af1f4dbc999833caf1b08cc30a578b99224d2abc4c3ff0d2225ecaa1844eaf0f09bc14882452f0b0b841429783a5fa20c2aacc6d32ab15e060718122aeff1a043748602aefb103c019577b84a20892bbcc40d0a755dde355857b09115dd6347865f0da61d82b0dc7552c355dce34185ed045609ac1a688c9102a49d2933c24524ce5dc631b882e839b1a8c2b980b9039a1dc2ba6c3412e995dbe050834d1eb55db640d88f4aed712ac03b5565851e0d04ab257698dda210c42093e3104e180c39982b4ae9b0a3c1368325108620649c7479d8d4a1e729bdc13f26f5553e32b954ea5ab17dc96a40038092000a700c5ef1c0156fe1ec95beae4f06c4b9352f7826a4bdab59c12f2d6513c61f184f089cf57c4273569b879e5a6ab31c1352cc554de09b9536a9d304f4a74540b80aa502ab78c3e12e994a460db9290ad7b0384b5e56e784c25b9ab60c0d32de155869a0956090a70f4c429556f8b525b023f9c5710fe5543e37a956e839715c40e5545187d6543aa26c55928a1498637e944ca41b4834930576385225d8a008c3d300215d2e1f0974aae9304dcba4573180a25cc2140c13705015a36069968cad23034cb48568987b65a22a4fc5f5293d1976099865cae231034b88576783ae59f2b21c25d2c85586609e9618ab8f00f4ae35529826a54a2a7dc0cf29f554c61309530841b1614106443b87e610ea238c3e908e15aae0a896aaad270fbcb49529f8bbe5a82200c409253d08b612e822c872310041c8566f83c659baa8cc3112a311e6e34e879a90df1a3443754ff87ca53faa7bc0cf29ed11ae386846aa8431bc4a1054878ae6521aa18c6fd2861233609688cc8eeb1c8c3ba48c78e3e231a461c7551185230601f88c0aecb1c9432f4ab186b22ac2ac4c6972b11513e1f1944e87070f941c142d387c60b4a96ec04125b95d8e136836306493fc60d581af1fe15cee14e973aa5f74bec14357618ca21bc49f5572f8e5218ca285c5b72e5d141e28380650a155d7e4528892aebb0f9423783c8897f) (ReplayFast.packedGroup 6 0x183e37e860ea7271bf438e85172725622e3c08d0eb113087c129588790f211a2c42c07b0175620e09381210e3a5512c40c68f30f71bbc3af587787da010c027930cb0eb052496558719e860654820586fa84e17d43f992e328613db631b82451ed91ea634f87a8b07b51fc1a7822b307a23bac36c38701e21322beec68d0c8e5f72c07c0dd2c815ece342980eaf3b061cbce57778d2a5ecab60c4a32eed498604096c0803b009400e47f3a4c21bf43f9586b8e1e61babf6c6912fd95f5e33c97d6aef70a84bbd54b78d0a52dac34c68f2955619e9618077009e1212b8cc0552e314fce34294b704564fcac2fc647284561766228c55075230fa493c927234e413c0ca8f52b05b0a44c1693f896ab0d845aa58598b2e4d6ac2bc36106be2d52c28c49d090561163449844a66b15f499a55718682304237dc6fb2ae1606605c85691fbd18463238610aa270d6ca8957f986be30729bec3fb26f94fe614893f8af6b160c9a654fd81ba53f2bd7c26f06490f0639383c0a4cb49943b2c66d0ec95d461c083a2ac2f1f1cb80558d8d56121aa49c4912b192bc6343868115e151363559492a6f304ccb0b41cb8e021304262839b03954d9e26284c90a460e8a6e4c2192ea11fcea2694268cc31b941488303045655941a08625b07a2102196c32d033206447a3432da31206347c5432787da13220e5c0ff00ed024e3c198510efe0c9c58d83630e16024ca13855f30d61dc447d92770395024e3c198510efe0c9c58d8093039760c45fd40938f0661443bf832701261c2c420884527661f9c3f8832d1aaa34bc58d836317f60d1c0508625173a056c5ce834708120d8c14882d50cc24aac34d8d89040a35a49b381ca8cc30a442af853b0a8a06740f981af1b91189658d8d2f17f60284a7794f91ef10cb6421878330a21dfc1938d2f1636024c3508bfb068e608405080af1b6d0c9e19398510efe0d8c385854f255a4de447d9277065a4e240ab88c3157d0cb6385836330a21dfc19380930a9e4ab49bc88fb24ee23fc5828af715521a84498892f06c60a44136985730420cb42f685ef02ae2c84593853d10de175cbb5831906f50c9e9568327068e61443bf809306c61c2c16a862511fa23ec9d992770cc215fc2bc836305222fa45a08bf30d42056c3f99367821207cc6e4c2e305fe0dea330c54f0a7a055c4618bba8c4b4ab4c3d92ad0a9e61645f4987130de2fca193d8510efe1c2c193836330310c9ec28877f06c61c2c14892ad0c4a55dc9c4942702ae15fc193927930d118962a798510efe0d8c38582910c4a198447d927728e2055c0ad853d0afe2d02330d2ad1b911896bb18847120621049d992ad30a21dfc1b1870b0522189417197b50e16153c956936730a21dfc16a98712ec6211c481836330be61b2312d763108e240c136870b0a9e198440a83212f5e4ab49b398510efe024c1b1875505fe1cccc3d92ad0a9e1c0416a853b0a7a61c433d8677081e53e43128d1b145a28bc93a973b2ff14d9ec28877f26ce0d8c38598198a9e4ab49bc88fb24ee5d8c55453d1842201da9b3d3d10a9e4d9a9e8d8510efe0d8c3858291255a4e24a13985d02ae157cc0c53678e161dfcc28986706c60a449e893668cc30d8c47b92a328e249ac0ab86610a7a157c3b85367a55a372447d936717754f4638580930efe6144c3392ad0dce0c0c1b182912ec661d44208847104e4ecc48182b705c61dc407881030abe61e429e93d129f2083cbd1818b032a3d12c33c3630522153c956986730ee15fc47d853d183660fe93b983eb0a34d94049c78330e61dfc049833f17f65d8c423890306c61c2cc28855f0ee261ae3518c4cb0a32fec58d942730a234ba049d86b255a024ac3fd1430e6a44aac3ec0a11f121cd47b8529b81421a2c94d58718a261c042f284c50982083c10880fd024213ecc32c4fd0e4e0b4a049c77f30e60cfc1b1870b0522153c04994712ec6055c29e857f067e61945544093908e240c2a7877f30e60cfc1b1870b05224de40498dc98a9e61945f4820f0afe61bc2f2851317e5024e423890310824ecc3bf987306c61c2c1488dc905c60b8411e80932f6b157c2bf85790ee21a846a581091719024e081870b06c661cc2a7884712064de419097af284e14f429d80930cf661c428984fb09fa5ed42f0587184da210c40c9873067e61f45168a2f1a96346cb9d810924ea2e341139870b0fb211c481987306c61c2cc2fd86f30bd3726385836330e61dfc2a7884712064de43998dc8a6f32c14350948730de1dc45498b110abe083c9bc4dc9908e240cc3983630e163724c3dc57f0af261a26e4c54f06425ebc38094270a7a14ec04994f90cf619dc6e485130bca131410780fd02e13726136870130e60cfc1b1875530da18964238903108620643b4870b0e5e0b54350948730de2e4c51d8a3d1a4a4a94b9d927501425e8436f82271b921cb43128224b0f3144c27d84fd0da61c9c16984c6b0ef153c63d8acd30de619c641820f0afe4de2c3ac77f30b961aec3598738d1e4c1ac38c22525490f061e08500af171aacbc5586f8d4215b43b8586d97d2614468d586b86420d72c34d3d130ba1dc2c33cb5f303631eac32cb4130362fa2c2ec6a330b9618e7b7916702ea44a2c30c3431835617e1368b1130be34921ddc727077613e2c2fc68b014260c41a3879f04f9))) (q (ReplayFast.packedGroup 6 0x15c405088cf0a6a3e32215d5b719160e5c0f98301053e62d46c78b1902d62e6c7948bf905ea0bcc381872b0e5258446b38d870ae21a6c119941f0ee2086c46788fb2b0a15149b4947f1b190e5e180829f02da05ac215839706aa0dd47f195b705ea0bcc0a192ec9fc73f8c1cb8331269e0c04c5a8d8f1496293c0b6816f265a05ac5cd81571e525dec6258d870e1a0734bea4fe3872e0d54645842b06ea05ac198934f26c20c0414f8a4b149e05b40b7932d17363ca45fc803304664cf46c0822b2e6e354ca158c4b01723f8a99ed7770da65cc417b439797f22c649a7933d283e05ac180816d02de3ca45278a4b2b6200ccc1a9459191608cc8dd822b1b020e5cbf65459853e1c04187986f046a0b2a9a7cb1902ae2fe469680a10c1a0cfc1ab83551b1a322c2a694588c1b2fe458c8d2d014253e41808f2926ae3de4337835328da3632215cb191e522fe42158b191e522fe43069175267b0d4c1a68d8d267a322a306c3311496293c0b6816f265a05ac5cd8f292e6e50ac6a994c7189510ae69694f901423d1a180ccc7316a363c58c816b173605b47948bf9149a2924c5e84cb31863634c2898c10d1234b4a7c860d317e15340508355024259cc9a78c8b0256050c0a28f890a6a62cc7a38f710a0e3e3447881f70602224c2b9932929d2597c21558c386ae5624306d5b1317a331c58c8f2917f234b4a7c80a11ef20d34645860d1896361c12d9372b1832c640b58b9b02ae3ca45fc8d8d06a6614469694f90a9a02849a78f790a6a0d547c68c8b035e5166a2c98b2b0a32c645fc8d8d06a662d46c798c1149e292c0b6816f2b6200cc201816b1e5260d42c683bd0d566142c1acc4b1736354ca159834b1832fe45258a4f02da05bc996816b17360cc496297370d4e354c62588e11b0d62fe58c8f2917f234b4a7c80a11e4962f666398b51b1e05ac5cd8f291ace4d7c2b8810921f6168429a8f2921f22c645fc86ab317a43a49ed83531b1962f658c8a4b149e05b40b7932d06ae0cc46c692c53177153469658b59632292c527816d02de4cb40b58b9b1e522fe435493451ace5d94663935f021251ac9ad8d8d0a6a0d4c87c90e90a9a0cc49628d2cb03f3fd48ba81ab21d15f56b9b8d52a6e709147b2534f96323ca45fc8d2d29f25f52735c22b1cd523ae34e88ea9e533ca46458299269e341c5cd534f9e52322c62594570cea0dc41b5981f1b1d3ca69b98b9b1e52363c1b88c4a9e534dcc5cd934f1b1a2fe4c5a865f0d524d6cbb286db0db21c8c6638b19067a359c9af853502124b1469694f90a9a3ca2c5ad373173619d4625836b303f4ae46635373a6e6363c5278a4b303d4dce9b9829f316a331ac5cc40d07094dce9a78d8d17f20d3c3448751149e292c58c981f02d64dcc6c7833d2712312c2ca82691a5a1a8c6a998b307f65dcc47888e92f6e360440c8d870dfa5f72c5bd27b1b0162d61b68c4aa69f0d5ca358d8f18960db41b88cc7269e2e6ac59c54d0d0e51123bdc6b10b261deac58c6db0cbd62be0428032b15b09bc1a59370b15709b4ab2832519160cfc1a4870126b23632c54c3651895629e0f5808b03dd62963808041007e0b3a306c7010c19328e14b8ca2b1474a2419558a19fb6070c86153758d524dd2c4fc34b0a96610ac4ec6370f354df62f6868326fa1192c4dc6a7223d62661f483c4b12f1a7c30d589588061a44a2d844cb127086c13a5891895a1b02c47c1d5285562360ef848caabb5574213588b86ce2d4ab60c6ab090556860fe819aaabb024c66a53d7827a03649eb543b8c6e34e2a12c4092d8149ae1b283289a1f34041a58b189a1b150c2e885409a1730941b18c2c9117222c27246d18ea60a44368926a9a0f0d54ac348ed821223b267fc54d287533de35d867c99db0d5419b4ce18d52559a651c30f263931ae098967897af1494379874896eb120c4fdc3e7078d109e2138cff30e627ea573c387098119563468651278219544fed30d0e8d27ee68687810f0a55746874427b11655cc6868ce116ea27ec4fe8ae717ae109c63586eb311a343c3bf8d0b0a4a1bcca4d8ca306de0a342bc92ad0a9e33dc67684c1098a61ac1c380f111fe23f49f18827056e0bfcad086350ca2509468344278e0255cc6868ce116ea6234687877f1a16149418d874d293618d43288ca31a0e1ba434092ad0a9e33b42609487070e109ac46c57d31152f5eab98bd71a19622ec45935b1a1d622e2a795731a1a27ec4fe877f1a1614942f285e104225daa670cce1260e1a3c67052a788124a9aacfc597284d33866868ce119fe622c6868ce119fe1e14aaec8211a1533866708d0f2a7b1aa498253f3862a1c7c3a45269822a0c4c17b4ce1a4d233842a7877f1a16083c2549418a4d3623c2a7959f27e633dc4fd89fd0de61494956857f0a7614f4bbc84c119da2b9c934955d254a15b42a6925307d6497492d85e309aa1164a9e81d31f7d2f5e1a98bd6ab3f27ec4fe877f1a1614949f48651073e567a9f9c7751a1e4fcc686988d0de6623e3bf8d0ab11b62349f9d3f32ae633fac46cd0d0eea343c3bf988d0e3a342ac46d3f319fe34343ba8d0f0b0a27ec4fe877f1a16083c28e87490bd20c74bb553f3b11a34343ba8d0f0f06342c377935930d20cfc5eb8c6b2726341c376871d0a2e4474a52874505fe328c31a828d27e562363c087751a1d) (q (ReplayFast.packedGroup 6 0x18dc64c528d965a2c8c31b8b28a5071c04a03527b87ca01da935c29f2b15496e497834d139124461a783531221494ea0888b70f3527ce0b880292ef927be4f989ef2ae627da7aed25b2022116492949f3940a27bc4fb8f5d13e649ac50049f38efe27cc504526b93de14944fb49f3809e015493989f100a601443bc86ad269a1aa4392842713e6274c9828993128e09142b7810921b527be0278f5d00aa27bc88fc6ab081212324f7c5a31eba007c03789f124d6447c5048781140a25b448d80a92b6a27bc2568491255149ae2b38a09223f168c7ae911e88bb102422e511f80da01bca2385310e46354a7f1c6ab00aa013c1ff93949ebb3d744fb9873140a3f8c3c28a009fc761cc50288211eba27dc3c08a089ebb15f4504852514021dfcab98a048d5b1ab439097c29e531a9cb97446d8d5619b423686c09b1f0f9c1f884829b1b5de4952853c9b0f192cbe24d8180824b0a6b3c0f7001e08ba683c2991a0d354e02880550a0134b62a7853c9a0350bc05e44238846106446241cd86e20732676c18700f65ef2663c0e32901322e02a96f29897312c1b7836d16a1312e612837116d52fe614c8cec97371facbc1828891db0a444764b19828a59fa461c8ff10321a14136834125051fbe34f8a4a8f571a241a9875c8dc302847c046cd992223aa364c1871ef1196e0d28ffe88bb1ac424643018f0201fa149cf890b5a3e32102c35f18b501fe03f98731b1906761f283c680ff0674c2c8b19060234041a58d8f189609bc1b38bf90d120a4c102845d19161b1437483251b02210c03f88190cb50a4e5fc83011a02363c6258367033a2c642a2854d052634b46b397892712354c0ab986b24f21fba22ecbf90d12363c62586a3060234041b3826f16320d2c22e875d27ce4c2cc2188e902ae0fe436488f726a61dc2102c28f0dd6610a0cecbf918961b846c783011a022c645cd815b0d9a1fbc42389030d46067466382051ace0a5638785710ee108161808d011632056c36687ef108e23d442192fd0d1209b439582050a8a4a041438d52840b2c641808d0106961d74a2286e91916527c6c0419d8dc2363c35183011a022c645cd815b0d9a1fbc423890306961eac3f382d5290e1c4495982951aa615c42a285551ace34b410280a11b0e067412281af31591b861808d0116322e6c0ad86cd0fde211c47a88412766210c40c868904da0d2c4618d2d0a9a62cc3ae8c8b0dc21b143748d810bea55ac6638c4b276a5f746b394951b0d230e2aa8c4b0602340458c815b11865d946634d0f82124dc2475c71311d529363808677081e5f42524d7d30a85230e1808d0104de1b343d587f11186210c42392fd12060a546c7927f1aa602e43528289048a361c9a8855f0b1e07440848d66852b1a8ca43829525651d6638687708d9b0c04c548d008d8f1c54c1646c3aaca49e4c35465baf4a34b222ec6cb0d861b1c366865a87fb09bc935437f8bee17d432c42958ae2354c9408d66852716442a2853b080662ec58c407f9b1e0c046808293052a0dfc1fe807f0d8a1d64192884324f620649468bf887fb0c04680836718950dfe1808d0e852b0c04680826f18950a4e3518c4a80ff1c042088bf90d1249ec1d09423044e18d43238d8700fe1d742a2986f0582132203fcd8f0e1a17bc34483011a021d545268a4911e223a440c8c91118a23dc951827f0c361dc4192807f06fe117414a829307f9377e47893e3296d211694382548f5721141808d0118961eac663829106be62ac5fc47ab86023404bb28d8f06ce1a8c1378901108a23cc3aa8bf92aca62ac64586c50d9a1b24c3487711b1a157c34483490fde1eac3ae815707f2151429f4a4f8d1a5e32525c35f27f2091495882848e07055cc054625851e52c41a286eb0c490c06180870328fa292c64583010e06312c9a48cc71b0e0914a9c825b1e522fe452791da9497292c6c083010e0654e47948bf9066e0a6411c8c8b045646ec527c34d1631292e18087032692293c5258337053254e419b83390dae1b6c153866f0cea09ccbc6911f070200ca381cddf11d223dc47892fd06023ca45fc8c4b04d61c0c6c794bf250e331c6c382450d3e0a126efc35519160d5c6c68b19060262cc7f14703949e292c7ae8cc706024cbc62586a30e06359c13983571b1a2fe413586890ea20d546458b191e524ccc93e93811736031c6a98545017251146ef88f12f423f8e9c48d2c8e070c047948a4f14961c3c3814f5d8602312c3518f29149e292c38887038ee2157cbc7460d854a09c419e442b9ee205d48b443978dae4d62180c30108561c0c30692c719160e5c58c8f2917f23d7493d85551b0208ac8e3818b20b13d76180842b0e0618349638c8b072e07ccc5a8d8f1632292c527816d02de4cb40b58b9b1e522fe469694f90142233c7ae853504563e346c085710dfa4a3c6b3460d96322fe4180842b0e06322c1a681571e5218341ab8d8d1fc634b4a7c80a10a9a62cc7b88f5d11e60ac4bd34fe3860210ac3818c8b17f22c641cb8f2924f615546c0822b238e063ca0f8f5c8c1b2c645fc830108561c0c645834d1e5218348dd822b316d1c0e14f8701061e0d54165442b860210aca2b835504e25164306442b872e07cc180829f316a363c58c8a4b149e05b40b7932d02d62e6c7948bf908564b1c11d86fd251e61bc6b38d2d29f2) (ReplayFast.packedGroup 6 0x1b544d589a91d2239fc3a382db0cae01dc4d88e1e9b3b367472655e99c2606dc6e95571807e17ec2fc808b01ca00caa40c29128db09b4c21542f98a608ac5de53c7a78e0d441a18d14a78f2cbc1a28aeca51f4f1c68a9571193d39ae70b8e2d0c32388a6ced5e91c95292e525942f048a3672525ca4b0bee17ec999825b1a6a39fa6cec5f70bea365433c85fb28ae326460582391cd5292e94782910bee17ec999825b1b3a292c19f97af10863244417946d1b3e520473f546d8cd652aca3654818bee17d46ca82430db21b543a4826f052219dc37486813086151429d88232d0a387c16d8e9094971b54335876104864a3c13783210bee17ec999825b0dba17d49ca82cb28da1a7c1228a4b2902398aa36c5f50bee365460597d1193136769478243266617dca178d9d1d8b3a44764873506fe0fd47624e8f9d1e3af439a837f07ea3ac2a17c5f70bf64ccc12d8e7ea51f17dc2fd933304b639fc36c86d5048618d43a3866b0ce251b49ca86c126661b742fa85f714ce09146ce8d9514de57f433083f1251e01dc07f82cea51b0d7c69ac427048a30c2121c37304864a3475e8d3506f23984a1786dd0cf20cd436a866b0ec2578e6ee8aaaa51b4a34af156038e2a1a7c1af9786abc734d40a99333063e1b741b98679066a1b54335876104860bfc33885f50d8201ac1f88077263629f44c397c52f794a361b98d3502a6090c33886dd0bea19ac2fb86d506365ff436083f100ee595498d4d9d9b3a336c1228c5a9d5b171c7674d358dba090c1b986790cd619c419a86c106f21b549ac86d90e8a0bfc99985f50bee60b426395e31d5a12ac25387072c0651b49468d35014237746dc5603ac063bb2756d3332c164b8402a8eacb05b090c33586710d824cccb0585f50bee17e436a83eb2bda0e8c262978b25c20f1475657d5afaa3b5abc2d7851cad604622a82d2aff31b5497084c4a9c353841f083df1dc15386a708eecafb70f541e98eecabdb17d42fc95ecafab3b9c30c8e84af0b392c30c8e60af070f6c1f08eceac1717dc2fd825a9cd317dc2fc83c70b1a0f126d1cecb0bfe39ba533c9eb14e209144d54907ab0a39823c3c16302ce4cb2267d4370ab2582a24cc66b26050b76bfc8c70848739a42d184990e861cbc2fb93330bf6096c31a866b0daa1afc121831d06e65e0a121d3330db219c433b85f50bee01440278055120e27ac5338a71090e13fc5188a3f0752368c76b8e831bca3b6471183dd0486034c267975b05ba241437487869d5b4ccc2fb805113d629c44d595ff048a28fc7438e1709aa3a0a734c4990bee4ccc2fd825b063657e475686bf1cd15e0e3b0954e9d5b4ccc2fa85f71b1636146278ccb191e0914731822b17f939f636c86d5279d39a624c874306f257ba24cc5f70bea4ac4999865900ea0dcc18f986907ea0fa41e697830bf6096c33c86dd046a0de4af78335093237746088aab06962f726eed7851a2a0d4c5764499ac6239447588ead1cd239f4754813d01b2012c12e80692642221422c84991bba550cbc4578586920d1c597470780fe2ff46c58d05189e332c383829104da1a7c122835f2f094cce99986d52c024d62be9c81b04fd58061b99600afa352dcc089564af7b273c4148a08ab175a8c0545347a68e53a60c381751be551b62fa85f728da3012a6dc5f50bee536a69ac5f50bee562c69a54d98cd619c436054c79ce236c420e8e6ca78b36f420f8ecca667580499986d90cf21b742fa85f7062a0c3c32c92b12f0657e41f483f52c620dcc9ab93c5278e39a47568eb11d5201349a083791cfa0bf4728825d29d2115422c84571bba3ae40f280caa78b58041878c9f2bf219e42fa9357298d4cceb009333278a5ef4187837329b23af2bded601266619e418783731d7a4d5c9e353c5ac020dcc99986790dba17d475e97bd2bf239dc9e29613067652069e39481193d4f1e9e397c5869e0d2463853c5a66657e473b8ebd0cf2372c13b8c11178e4d5c9e257bd861e5802a6cd5f929b2327abc1c5f50bee5e0abd3d5a307455e266dc8ea5083a3ab2bc1c3ef0cb14d1e9a38df4aefb0fd41bf54c7a98e3452af1c6d5015e10fcaf1577b8db21b543a44e959cf2186474a5777887a0e8ab97cedb0b7e3b5ab79c5f70bf213b41e3565f9cc617fc7405333a666580636c86dd26820bd2ac5d7db1a7d51b6607863718154cce17f958b0c6a1b6433886dd0bea19ac2fb946d061e0c4c1b98379251e1b049999341107a597c5328d952c024c6c602976b07e20d3c6c294df0b8e3942b2fd6f30c6e109cb2f8c0aade7303c689965f869e20a2b00c5f514ce299436c86dd0bee1b541f2931b261a5804a05565594e218dc53c56098ab20e8aa36c63528d9562e31a86d90ce217d433585f70daa366453e8a7b1b3e18dc6d086c10e8e4e3418b5585ac123922a63d48118220d0473454bfab9612ccafd549f81c6020c99654819b3208ac608546d8daa4faaa2cc0c3091150be0c481911c1e12cc7784ae78a8a2b9aa03c28f068a0ad29f3c5f70bf262629cac5f50bf608d29a9d5a32d6120a614786ed04da08ac9c7882905694d3e1f684c4a69b1154065533d81d259528e0c2af0562470252aca7714f61e1452a53338cf20dcc9ab52b187e60dfa954c5552712100c348941f08a1495695485c90b8e4952954d1a30b864672947cc9d1926))))) (q (q (q (ReplayFast.packedGroup 6 0x93440b8de329e208141b6837106ce0dcc19a876f16c6079476954f18db2275e3388776849b1b64338824d0eee0812126ce81101a1fdc33c86dd0bee17e43b78ed306f20dcc72a8ea5066a04d40c495f713ae1afca7f824d1da9275e76680d913ad09367658619049a0d8c21340179d021b6433894f11d7e005c62b554b83be50fa3afc0d90401139e7698ebf0db219c462940179d7e0b5440686dd0bea17dc2fc8017026a04e472a8ecf09ce076cb3d8ecb004e1d7c76a874307ea19623afd6e7018a378a00bcebf05aa203401b85f50bf657dc00b8ed52d22552c1258de30c320794065847f1d95005e75f814505aa012c40693951cda085caa58de303ca031400b80832d4636f41e6875f0f4157de2fa85fb04ba5952a78c6d90dba0bf2999c4cb0bee17e426984dd1d9e27ec7655321809609843d0527b8096012474082e91c4139961bc8e549cc7076c09349d783e657dc10442479c060b54b058e810dba17dc36a82ff048e4e541228e6d059e0ac45644607a666398c17f823d0db21b7436a93950c0e275c3a38e6505ea3b54338866b0bee278c66986191d9649ec36049d79cda0bfc36c86dd0daa05440a481430e96380c16794f10562318a303c6d90daa181c03a807100da4f3c1bf460785fe19c433b8607251a1afc02780552ca63b346f1848713ae3b2a303c2ff2f064e5473682172c62097c338867700e60fcc1f483f51d9a3b2c76785c30c0e36f499080d31bc6020c06280c903ba120a990c04b0f465bfc99088112f0d181e02586070ebe202cb7f93212f0f0ea4125528d8cd61b54946837eaf071b6433586d5079a0dfc3a486bf02a23b341e88ecb00aa4a36aa783770ec11d7e06b80cf1d9a378c02788d8848f08f494693330ebe398c12f85f50bf60c2c419880b048e5a4610b9655846a39b23afce63007e0bfc36c86dd0cd61b5409d813f026239547678e2100a212cc768875f06ee3a9417a875b1d8a3362af4c0d701a636f4aa18de2a51b4e54999928ca9b7398c18654bf8c6e3b52a17c3cd2f060f549c7d6f31d954cce16b8ebea51b380c09b825f1cda085c158824710163af641983049d5b398c1844e7f86ee3a92731ce631cef1cbc1bf83f50e6a3b3a732c5f700de0154b2989e106fe3b2c30c8ed49cc71ccc76a4d3589663ab2684c07b0bee17e4b4896b91d9a115423097291d95335ea058eca845b09dc1164a4b9bc63afc40b807b019e068452587bb101e003c2fb85fb04b63a0466b8e2101c2037416f8e3b1c06091c12f825d1d2623047364cd781b6025c0288cd71c76500c06f803f1c05335e75f86d90ce2078462bced318a71df43b78204902f17dc2fd8283102d292e2fb85fb2d1e205e12d8e808e0f3a7c73b82ad1d790b760d58dd0848757a4106c1a3034a373a102c5fb040a17d411c881714964ccc2fb825b041a398c629832106be50bc16e420d8bf608142fa8239102e292c12182d71cca1c1c2fb933314ce083440b8a4b0cf21b749468245067a29bc3c34c538bee17ec999825b040a17d411c820d102e292c12186790dba39e473182d91c2e0144629833d2c221e1c6fc82b11399314e16e8c5304562f72629cd0906be314a383d42f183908365258817041a0dac1028c1d1496205c106836b0bf608142fa823904864ccca178cd6841b17ec10285f5149608e440b824326662d845d2938f168508169ca86791496515c2fb85fb2666096c12186dd102e1b5416782051cf24a3416f8e1901c60504092820d223a316a106c5f7266617ec12d8243040a39e453386dd314a1b541678a4b102e0b7c70c80e302820494165867928ae34d4c2b8c570e5e1afc1bb8077041a1454af78706840b4ccc1218a4b102e315c36a86dd059e19e4a2b85f70bf6096c16c82d71c2e038c0a08125223a081439a977d1d0d08161028d1298af1b5412186dd059e19e4a2b94bf0486292c40b85f70bf64ccc12d8e7f0db217d436a8e79251a0b7c62b8c531c323a5431b80e302820494276874b18b552fe36a82430dba0b2c16785f70bf64ccc12d881714960b6416b8e1700a2331c0718141024a090c52588170bee17ec999825b1cfe1b74c5286d90daa0ddc03b820d0e8e392c28a94db0b8e3a1a9c7c22b19ad3a3e16f8e189cff3a7c16b8e8a99af399416b960b1cc5205e99985f519a2205c5e986852caa19ac36a876129560cfc1ab8e8f18ce32a4a5b826d27dd205e99989e913d6090c36e86d51cfe4e5440b8c67059e3b141aa8cd719513b1636c86d50e8e1d240a6949899af4ccc5258c2906ca2dbcb2a8e7f102e319c56e939504861b7436a82cf06ee27a44f58cdb19ae1afc1bf83f52bde332c2bf85e899af52fc7304817a66630a466e8bd304d639fc19f85f719ae17d466882430db21b54115938f102e215cbbf97b30c6a3b12b2ad3330bee335c2fa8cd104861b6436a86350c6e3b163a38cda9d1f4ccc2fa8cd106b62f4c1158c669497292c12193331d1e3b1466d4e8f949639fc1bb8e53266627a44f582430db21b543a387490d7e3b0c7ab85c9199539fe99989e913d6090c36c86dd0bea17ec36a8e7f0e8e1d2432b8077046a0534165964f18cd39fe99986d50cd61d8466e85f719ae17d466882430dba17ec66d86371d1e2f4c11a834f0596319a525c243149639fc62d8ec59d221ccc7624e7fa666582c52582430db2) (q (ReplayFast.packedGroup 6 0x15040c795c91b791f8626587bd1caa034400b86d509d63b3c260813d07a6142429a88911c761fe40d282068f7b001c70181490426005c2fb85f9034216540ee81d703b616441e58de31c763afc7108ecb010203841bb8ea5064605843ef87e10fa61ef432e968d1d9e5aac76653338292084a958c0071c06068c0d58e3b106e378a564c5c115923b42756c25d1d0139fe0038e0309663b3c39a83731d2539de071932c9ccb1e0c3bf8b1a9a6b17d42fb962899af16fc0c78aee98af10fc0574ac9800e34d47014a4b8cd6571200bc677002e14ea489d6f30981226e2d4818f025e08022bac6d50981005e0038e030966005c76985ad1d9d005e7698017021e3b3c30380071c061b6436e86d514925d1c6de88370aea378a41bc04f2ae1181e26584d1048e3b2a2baced30bee17e42ba972b1a860f2c2308eca8aeb02c476980071c0600fc338867708aa12341f282472bfe5cc472a81b31a12226c2ba42478bee17e40ce410f800e12cc7014017802e3b3476980071c0616ac1404017800e380c00b8e550292043c0d08212821f001c70180171caa052476686d9048e38ec07284b325963b3c1ee810f0c0e388427e937914662e3ca9895712e26292c6de46079d9a3b4c0038e03007e19c433b8051267a074c6f1848908b62e22123c0071c063b34769803f02ae12cc7678607048e22349d787cf1226388402880e3106e4cb404180791bc6034cb62491381c24ccc0864837829200fc02880e3280607641094607827e0de47494017800e380c00b8309827a0a0200bced31d9a005c71d81a901b2001c70182070ff22244123828189663b3a123cecd1da6001c70183dd0a124ccc08780e31c41043e76980071c0600fc33886770bee17e4265933309a2388476580512f020f2ca2c932c802f03640038e030bea12cc767813d07ba02cc10387f9106e224408782ab002e3a4c93d96251cda58c43d285110a120974132872f09a23a0476a93771d95043e0038e032c22388499985088167001c701803f035e06cc7108de300a24cf200bc13d0bee17eca6d826704be3b54740825b1cee0b54b2c401382a2131a003c0b3000e004c6de8187032639fc72a401380263a4c09b86d90ce217dc2fd82470c0e3a0412d810f1d7e579ca8281431d9a005cb768c56848f02cc003941f2c39043e08780131d264e5473682b1016604dc01b85f70bf6096c16a95e7048e4e0c41c8eac848f50bc9c78ed50d7e3b32087c04b122502ce0098e9304c64ac2003ccd700263a4c09b80071c42037473280f3016603740248ecd00263a4c09b80370bee17e43e187c90f9e4e0c1e683d11d960f1c265810f05aa0b6ca7f400799ae3b340098e93026e03c401b86dd0bee1b549c7800710721f24a8282811bc6011c3d08803272a39b416782b101e6003c1178ac9048e0c2473b94beaa6317ec2fc803d315d0a0600387c900263a4c9ca8e6d0502552c71d550581a6035c06c8de31b7a395404181d90189001e66b80b3000d244e9a08e80800f00dc66b8ecd271e004c74981372706012c740800700263a4c2fa9505046e39b41588912aa0b03c436e85f70daa0aac167953705aa4af29c7c3cd07ba0f449c78ece99af004c66b8e3b01be3a4c09b8e6501e61f2c41d950529b539960098e651d25335e0098e9319ae399615892b099af004c07886dd0daa39946de93951cda0b3c66b8ea504ee2a6266bccd706ee39529a6c1d5287d399607886d52699335e66b80d50145335e0098e93026e39940ff8cd71d7d54161339504a69b5d1c2644e6580263a4c73292b1a72a39b2732c7f70f8a5d2266bc1b503623b4cbaa8de2802f1b6433885d718ad004e0098e65269a005c0c3818b1b7a5d1c7684013a69a004c051d41f1b79004ea9892b100264e5473683791caa04d4051827719ad54c606a8e64a69b0de49a655058d7e3b5293dc04b24f653feb058e80a69b38ec06f80130f8a3954b0e813501e64ac615595f91cda0acc66b4017802e3992126c5d109cd005e1268de3256236f403d801326823a04059804b002e3b349cf8037026a4e540c38e6d2dee09743d287f90f764d340d88ebea69b02f42488200a5630dcc2fd85f5046a39b400987c51d4a0acc05480851c76037c0be80f3026a3992126d54326823a040098803272a39b46de824d19af0dcc752424d84ee590a059d5e91d99005e1e6824c80274d043e880371d02012c00b8e21025a57dc66b87a1002653fc766401380263a0400b8e21025a57dc01b804b0fa2335c3d080dd25621f4442d83f107ca0fcc7678ecb1daa197426a8619034202cc1d8934d1bc5004e74080171c4204b4afb803700961f4466b87a129fe004c76654ff81b23992009c7d1002e335c7108e81101a216c95883f107ca0fcc7678ecb1daa1354a98861900260eba958ce81002e38843e886d90dba17dc36a92b11d9e57fca058ecb29fe5412958ce81002e3884afb87d119ae22fc36c86dd0bee1b540a992b11daa58bc265933328163b4c76585d30c3214c43978642ac5f0374096810f29ff0b7c75f4cd79c4217dc2fc83cd049a335c9588ed507aa3b2c1e283c708de11cc2658ed31bc6071446652b18e864ac266bc3cd0db21b742fb86d51d9e0f4caff8cd6849b17d42fb824d1d99005e00b8ebe902f196476a424d87ba58bc76787430cb1005e00b86790dba) (ReplayFast.packedGroup 6 0x13fc70984d51a8a351c3f08e612f0a18e400182d52c151f862fa85f90daa0fbcbd342419cb217dc00082d31cae11640518df50bea17e46d78193032a3974303963907461564af794d91a9e355431a86810dd2539c3ae40a38002028c12087e0902f396472d80b10ce219dc02880550502384c24393cb1cad1f8625d86770bea19ac2fc860709cf139c1d1460787de5362273d41f089d090625d84b70bea17dc2fc83eb074610f412082d309ce3bbc6e38e5f03320ddc75c44e7808e1b64254824d0c0e396c6d78e5d1cae132c27f8035019e06641e996111ca20b1cb4a8e491c9a098c09f8069112e139a303c5f50bf6093472d8daf1cba395c067819907a63944b4a8e4d027e181c0a080ff0472384c724977b09aa0bec1bf88932dd23982303c24d2d2a393409f83d3259659fc1638e131c92135417d889309cf143439b84258d7e3982126c14903ae084a120c5f50bf20facb7140a381460002059c6770a75028e2af8677097614ea00bc1d30425001e22d84611dad000633b80010a76001c70184251c7603941208de30166000476880170cee19ac2ea85d32d0a39542248e21014606acae3824c884b0004184c677236109366de82411bc602cc0008ed1002e174caf88ecd278a3b2c22c94fa8483000402780071c0655c441140bb89aa5af2059c5750003005c000824d1ca9000600b80071c0617dc2fc84b31d9e00041e683dd07a63b3476584a3078900060038e0309ce38ec2598ecf106e378c18480170b46000476685cf2e8e3b4c6de80b30c0e34243dd88910a1100060038e0309ce38ec2598309091e001c70188371bc6034476781f3002e19c433585e90482388495880010fc21b02000c0071c0620dc6f18425111a02ec3e780010219109676780170b46142205dc0470bee17ec4468893275e1f3c9c18111021a0b54005825b017608fc7404241800e380c41b8de3008e005c2d185f70bf601440a0967f2b92132c2798dbd084a3b2c01a888d08b21e9c42c93af076253dc12082551d01139e18480170b46001c70184e70b9e17347668ecf07ba036440b8a451d2649ec0a596251cda58c45468e2101c6584416185091d4a132c0bb8125277e0ba47564a8d902e005c2d185110a121cc43f08ed4948b3b3c76683dd002e168c39a8510902f005c2d180071c0600fc44887f9041205d41038dbd256206947108de300a2527a3efc8912b71109600b85a30bea17dc28385090e5e1cc41e688168613001c1848e0285031b640b0c05100aa13fa087c04f291d005e00b80071c0617dc2fc8ac9252214d471d810f1caa058421281a10b2a07740ed83cb1bc63884765808101c2057c14087de884b001c701810f266639520b0c0071c06043c72a8149002e1644109410f802e4a4429a8e3b0a8a2b240b080071c0617d40878ecf148a38840a080e32c22155c2aa8a8d084a069c75f4a8d800e380c5228e212c22043c7348160884b16442c68a8b151a2a1c0908a93150a171437a8af10dd20fec31a84249cd3038c0a093a1024929160878ecf027a005c94885351c762b249589377148a39a476584d5161253d42e2807900fa3b34b1a8dbca6ef132c9bb94f50102378a522c161271a0f34958810f1d9e005c94885351c762b242fb85f91d9a17145458a450b2a0f2c1fb410f821e4a429bbc4cb0b221634a7a94f300fa36f2948ced1252239542e092911caa001c70186770a8220dc6f180e51592005c01f85fb0bf21b5449192a5151606ac710967b09814a460038e030cee4a42564c0071c0619dc5648ed10a82028c72a9291829239feb8282128147063c0514ac982c2005c0038e030db21b5429a8e3b159212cc73f8e5502ee3a94b4b87489cff12cc36c94832b592b2600b85351c762b240b080071c0600fc01080272c6a36f40ba81811caa3a941ba8ec49593005c0038e030bee17e47668ac91caa052473f85351c76084cb7681a10b2a07742c88e210796378c0708ecb2d1a1eec140c7d30cba0a0273fc0071c062b2472a81491d9a005c33886770cd61b5476885410892130407288372596571caf88de3090e544c9e28ecb08b234642a58d1a9593001c70186770cd62b2476885410892063c07295c71b792b267668017000e380c29a8e3b02ee3a94afa828102c2001c70186d90daa140c1ee874927be0b0c52296111c41291609e92b101c21f8428493cd2c0d1f862fb85f909961354b658eca8f7b59d4b0a41618f7a39540b08ac900fd05863de8e5529e2081400b80071c0605842c887e10aea14d471d85571cca39fc94847e1807e19dc0a6853100de12ccae9854082c31f8476580071c0605840279571104612cc3f08ecb02c2013c0038e032ae2208c71d87bd1caa53c41028017148a11d4a798dbd02ea155c7324a459d9e1ef472a8ecd0b8a1cd474987e11d9605843de8e5529e2081436a8373148a4d647324a459d9a013c0038e032ae238ec0bb81751d4a36f41b9939529e63a4c736845514894a460bb8ea48fc3005c338866b1cd20fa41f286c082c31ef472a8de301a253c41028017000e380c33886770daa0e943f084550b1a121cbc08e21035604bc0b08e3b0a6a13043eec14d07e214c20b0c0e101025a2c94887b901261f740b047e1a9e208143c194f1002e16841d287bd1caa001c70186d90cee1f8471084ff03562a2c4a784b31da2))) (q (ReplayFast.packedGroup 6 0xdfc73044259b5e033c01a80b100a2038ca0181e10f6a109205fc6770daa37d426297011c265a142a040bd8006000405e80bf1cae1eb42fa85f907c60e8c20885f723a20b4c02a80b10ce219dc36a8e59091257c42798e5b1c260f743e984432b463974ae485b70f6e38ba3e9c4110cee19ac6d7844f2dee12ec3d896171be91eb62fa85f91cae0f8c1d184110bee0b4c051846f1b5e397ca7d81c91ca502fe00085f50bf202fc1f595ed01460e8c20887ad1b7e53ec0d08eac8f5b17d42fc83eb0746126e2fb8241893a0b4a05fc001008617d42fb94d907de090402a80be848319dc33880b1090e17d400094d907de010c2fb891f017f39f432c40bd80060004338866b048202fc73486c10bea17e436a83eb2bda0e8c20880bd29f606843d684b7017a17d42fc83eb07461044a7d81a1074a010cb98849a8f5b13142ef87ac89370facaff85f50bf20e8c05195ed0cd61eb424d85d71d011efe096980e818320443df40bd81460fac05880431d2636b40408eb90182017405e87bb0f8e1f4c7528dab00a2500c46d80e31b6a04dc6d440c1814603049a08db3050636ea75fc4dd29e93a4e05183a50db219c433b8e9303a6075c6d58501091a371c26e8afa8183028c05880431b5a3ae404080c10f761f1c3e98ea51b560144a0180db01c603d46d44eb9837a36ea749c5f50bf20fac1d180a32bda19ac75c849b0bae177c7494eb9abda1eb2734c5f50bf20fbc1d18411074a02c4338867709ce0684a7d8eb9090e37042218e69123e5a0a75cc6772bda5c12752d70101c236a432e8ea49d5b12a43d64ea5896e370a3d6ce69042502fe2fa85f91cb20facaf680a3074636bc208803500f6033c05294fb0f621eb40d093af017e1afc3e380471cc20f543da8e5b096e37d4b808e131d4a393409b82670f493a967108e4b0506394a3dac3d5101e011c36a85032de2131472696251c920994bad8e13198e0b541748e532dce392a120c003091e19dc1d286710162121c12087b50002397425783a50bea17e47568ea507de0e8c2ac95ef15f93ab672d83a50db2384c27f84d515f53a962fb8b010bea2bfc36c86d51cc25e1431b8b030e963886174960a8f6b123c00087b51c4219dcb8286710cd6139c36045838b0616741094e21895e12ec3f0848f29b11ed60008003048219dc1d286710162123c2438e210f6a12bc29a8e938db213e46a78e819a122bea3dac5f50ce219dc33585f90f69388633b83a50ce202c424784870002247c021866b28063884740844f10f93a0600083a50cee19c4058848f090e247c02194031c421b6436a86dd2812292471dc1431d0138861d286d9096e038c27f8afb0976126677484d51c510c261a4875c84830e941e8800300020c2424c824090fb17d42fc86d5269e0e8a24cc5450cee19c424780010bea19ac2fc84990f6b113c1d183ef0d81126600085450cee0e9433880b1091e121c0578e69123e0e6cb4142418cee19c4058848f090e034c2fa85f91c5e12645468e13123e57246fa87b507da0e8c208970104821f223dac5451c7512662a280d3091e19dc2fa866b0bf2113c6d783a300f6107c05283ed0f6a396c44285b709250c262a283088007000433b80030932388474985408f6f034c05886710cee17dc16991d108aa122424984f310fa090c3db4e93814612bc25d8e6d8fc25362710ce2f1b5e4d1c0c184bb1cb9126600180011c42208c25d80010162208c736849906ee37fe6ff817d02f636e26ffcda9030237fa736d5ed008619c433b86dd0bee015416991d12806122425d84f301dd126600088232bda38fc05885f50bf238f422c84bb09324e241d144999c7a19dc00095ed0ce2121c71f84af1c82010c36c86dd0daa01bc03a94091cda3a0427c8e4509a21262740c5d12dd939b62d185ab2dda3912734c0430bea17e403a806d02a239a41d14e218006000471088229cd3072c73444e780860fbc2734e698daa0e6c26281492d4a040272ac6d90dba1b545244e3b8daa1312710c443015d33a63a4837e814717d42fc83eb2eed000e0018ce90145380e1b3820499d319dc29d80b1000219c433b85f72bda12241698ce91bc7001c6decee508b23b72674c001095e17dc16986d909f2353c68495ed0086126451386d90ce219ac3be82050f063524aeb8e7c89330004af685451a8612646744d099b7a5732674c6790dba352c684834b067e0cd46744dbd9b7a13442698e229b7b3b6426e8e269a9f050ca614d098ce217d43358d451a961a04374875d11e24f8c9c586008147000c05180b100021b6433886770bee397c6fa8a4509123964169845b1cae02cc2578e5b2c3e13e426885e91a852bc604296c8951b01440749530948b17d42fc83eb2bda0e8c72e843d1519000e05180010bea17e436a800307d657b41d184c5087a2914564cdf51cba2a360ca8dae948b174c0eb85988007028c001881783ae1b5440b85350989205e2ea859982a2084a273c6d90daa0dfc9e7806d04260de45eb4003800219dc2fa866b0bf2000c1f684af09cd090644184948007396406980a31bea02c400086710cee17d42fb85f90daa396c09c800308aa121c1f191d10746132c27985992b46384c1028daf01ba01ec72993d9038653aa001ce591cb60f740518df50272205c06980010db217d42fb82d31cae1164120953101d2) (q (ReplayFast.packedGroup 6 0x5d40c6804d1c863ad49c1969504ce3a6a495c0d904111ffe00180d9000217d42fc866b0cee113c1d183ef00de010cae582088deb000c09e80bb000217d42fc866b017a19dc22783a307c60fbc1e6807500de21f4af980430bee132c37a95cb1de23b7c5228ea52f022bcc0d083a90ffd1bd63358677089e1b6436a86f504ce09943d3892b0e963a6c0c7841f1a6a2bd2495c5f70bf6589484a8e6f04b613541748e148f4f36c4b128db48deb19ac33b844f09961bd4af985f50bf638d401a8e8f2c4a08e46da82ab0e6e4dea37ac04d2c0a3b6c6df87a72c22038c092818f0dea24aa71ac13d01b257cc9c188932ddd1e9e76d8dbf031e107c69a40bb800217d42fc866b017a19dc22783a307c60fbc1e6807500de21f400195f300863b8c7708dc11dce3b5c09e8035031e035402680bb1ce21e9c26584d509a238d47128ee52cfe500a738c26704ca3a5cb128e709c6b132c26a84d11c4a3b940f297808177039407180bb1c7d02f60018001014602f4734804f0086020cb6b932c817b1b5405e84c49c67069471a4e319c62390c0b98e0a9c6305e40c58df2817b507c05e47bd89aa142205ec7bd017a4c9a3f0c5f71c8238c4708803904ca01243d384cb09aa474471e40bd817a000c16187e10ff74b5c0bc81771d691f8605e96250002028c3f094e1000657cc0218e330ff63b2c02881cb015d1fee00080a32c4a000c3fd9341212a39d402796b107364b8273acdd51cea375a719ce471c8238c409e82651cea4d047194e758072012c9df48df80a239da05ec00101461f8400195f311be000c7498001014653842fa85fb046a02a404180af082202f473a92b091bf1f8400080a30006010c054801f015e572c2088ed9017a05e477188df1dd14c9eb6b8100a5af390c0c88e388f7b000405187e129c2000caf980430bea17ec2fc86d500ea01b409583a30396131407d84112c2250dcb0982390066020c3de8e751c8e4ac63fd8dee9ceb538400180bd0ff6379c6f48dd90e6e237a05ece411c7e02f446f47bd800607cc00080432bbe3b6473a81791c8238c43de8e109ceb3ba473a87bd1c513b6605e81792c191f8600086d907de1f8476c814b247a0dfa8d8c6ed27e13b6600087e10bee3b6402a82d323a2572493e4ed980063b642fa85f900020fbc1d18411014646c49488ed6a3633b642fa85f900020fbc1d184110fc2000c05195f303e61b648d892911c7e2a34ae484ff1c4a13542f58a32a3633b6400185f50bf200041f783a30822028caf991b102f23b8c948c37f0e5e237a8d8c157000617d42fc800107de0e8c20880a306fe1cbc8d8805127213b662fa85f900020fbc1d187e10006028caf981f30cee3b64ae48540a4f70694b464ed99dc2013c02a8fe31bd23b6422c85eb145146c646f8e3f1dae02ee05d8e249dab3a3c6e58dc31b8a36c409e85bb1da93b4e00180d10bee00041f595ff23a23b34765960501463a3c7698dcb1b8637146d58dbf1b6216ec26a8ed584ca1e9a769c00101463a3c00180d10bea17e41f583a308225bdc3d88e810f4902ce0d180b29da317dc00083eb2bfe474436a84c50146000cb128ec1009e4b82767cdc30b763712766d7db1db20f8476f4ecb827a04bc7134ec19d1e58146f78de91bd637546d38dcf1bca0f8409e85bb04ca035426a87a69d5b01340258e829d4b3b9c20f8dca8933126476d4e93827a3a4609d8e989d1f00e401a8db08ff7011c00180010bee069410087f50ff64ebca71845505a63a049c180391ce25a347374e81a6824252736c1a527625972734c0d92c9938d622c87fe9b7b00dc01c8df6948b3bb4b2d8ede922b39e47478e908c0f38b41ea8e22817b390472387371c6902ce070937881631b74a0f80ee8007000c00080b11ba64e5405986bf1cc21b6436e86d5017a12dc6fa8a4530ee39343a395cf059e1ccc56540bd81661afc73085f50bf20fac1d195ed1cba396c9ef860681675364027866b07de0dfc96b80b30a56553a059c5f50bf20fbc1d1841106fe1cbc96b8e59009e1b6433586d51cb657bc3a483dd2ff2553c221812b1b5e144406b93268163000436c86d5017a02cc058483d8bea17e41f79608902f0dfc36047d388e60b4a3d6c5c300fd1d9e0a182128c0f1cc42dc84e7895201fa05fc04f00ed02f625784b710fa1d9ca1340b18c0e53641bf800786f21d22001c001000602f405f80010cee02cc0038149097639fc33586710d82083c27340078bee115416980071b7a1b543d684c50ba217d42fc80b126c215541d140b18bee115416980071b7a02c402186d90dba1b540ed81d70fa6205c0369408902f19e436e85f708aa0b4c0038dbd03ae0cf43d686d903b613fc05880430daa1f4ca04806f1252246c41e8921121a245c1d4835f1d811f4e73687ad8bee115416980071b7a1d9e2578677102e1502166c92d0126245a059c001016657b41f587ad0daa13142ef86d90cbe08141bc83770dba17d433585fb0daa1d9c16682392c9e272c3c089be8f6b593c48a47ad8daa13140a8804300ed18ee6df84611b8d02ce00095ed016657b433b8541049b175c1264425846a425205fc5f708aa0b4c02186d90bea17e472b845908c2396472f83eb2bda028c1d18daf082200d406796f70f621f1c44880bf096e396c1e984251c2613fc26a975b02662c34286863b0e5e) (ReplayFast.packedGroup 6 0x372c6d387d3268261dc6df8db3272a0b3c6da86191b620ac42548c88841b02f41068003026a03bc3d74241800202ec33584af096e21f433b80a30936113a106c66b000202ec25784b710fa19dc051844f0bee1bd424c820d048236fa106c6f509320b4c0018135041a000405d83ed0cd612bc25b887d0cee028c22786bf017a104402182dd2dee029403c8005001659043d0956f0c0e0144b79932d01d238f2303c5f70c0e1f4c6e747a1817600042fb87b30fa61e8471e47b39bca57c46f647a18bee1f4cbaa8edc8deb083400080bb0cd612bc25b887d0cee028c22786bf017a104400180431b960b74b7b8e471bde013cbaa933d1de655bc7164499809a000c09a8037000202ec25784b710fa028c05e841107da010c1ea82d30f7e1e84b2087c5001603e405282ab1b5657e40288db1261a5d246da42d3800202ec33584af096e21f433b80a3089e1afc9ca8e80841b000405d866b095e12dc43e86770146113c35f80bd0822000c7058dc51de20b4c09a80d51db601341ea820d014a002c9a084252c81083600080bb095e12dc05180031b8a0354705813501de02f43d740ef8146000405d84af096e21f4208800301de12646e280d505a63b6c37a820d1c850b4e00080bb095e028c6e2866b096e21f433b844f017a10441f685f705a61f4caf896f308aa37ac7778e29038a53ea37ac003000202ec25780a30932371406a866b096e21f433b844f0d7e3bc40778135006e02f420883d50dea37acb7b87b1273e1f1cb5493212e02099c7448e291c423a6a37ac001017612bc33584b710fa19dc051844f0d7e12647788dc501de000c021804f26824cf4744952b1c5112662e0800285bb0354106d5270f66139a077c001017612bc25b80030b82382a051c001017612bc25b8003014608340778e0b0b7e381a077c20d283e000405180bb095e000c07782dd0b7e16cc6f58e431dde549caf887c32e5e4ebc93d42dd80060004051820d0dea02ea077d41f000202ec1f684b700861b74077420da83e000405180bb096e0fb400180430dba083473480ef809e020c996850d01dd0836a0f8001014602f405d84af096e21f4208800303e608347038df305ba37340d284990f824ebc44287f50402019424987b708b2381224cc003034a000405d84b70bee49eca7198111c090b762fd85f5046a000405d84b7041a37dc0518e07283e36f405e84af10fa10441f6800300861b740278083268261dc9968df91bf603bc025825d02765bcc70283d12a5d083600080bd0006010c106804f01064cb406d952d25ed0836a0f85fb0bea08d400080a3017a02ec1f6800300860b74986820d09321f8470880010176010c1f6850c8fc3037c0d292f68933000c09a800101760fb46ec8dd11bce37546e782632de6379402683d109310836001810304190b76001813500a201543f087ff041b037497b820d05b91ffe00080bb095e12dc43e84110006388c6e78e1107a238ca3f0c0031cd2000405d84af1dc6379c71281ab2d651bd625785c11dc518e6028850d828e01da05ec001017612bc25b80032bba507c00080bb095e12dc71880028177000c00085f50bf202ecaf680bd07de0e8c25d84110886143431c92911c12061c6e1450d800202ecaf680bd07de143400181f32bde0dfc41e804312464ad231ccdc1030e381a286c6d90daa33a2212c5f50bf61092273c1752d8512660b980df2c8102f600080bb2bda536205dc0030daa02f4262863901763b3c0c78175031a390c75a96950ffe18e400180bb03f607f40fc86d5000213142fb8035031e05d47748ef11d36390c1f0873704ce20dc6f5804700f65bc403493830f76225c41c96b90a1a0c3422a82ab05a6584424c40bb8c721b542628003017600d406a818f02ea06347748e431d6a04f441b96951bd63a6c02387ff1de20f8439b8267267102ee31c86d5000202ec1f584c50bea17e41d180bd000637140bc81911b5a36e4b4a86bf1b6a370c36c86d51b961d2c39b84e68c7302ec35f8af30dea02f42fa85f72c16237c0288055050224a449289211cd6291426a86390fc236fa46fcaf32c161bd436a800101760fac26285f50bf20e8c05e800300861b6455287e112564b843a547e195e6582c00186f5027a17d42fc800101760fac1d184110daa131405e85f7006a035446f95ff23a23b3475687a1273e0294b7b939500fa3b0441b8e431c8e16ec3f048df8006035401a813d0002010c071814111be048403c81a1014a4e7c3fb82010b763bc474483e126412bce36a800101760fac26280430db21b7457992e100ee050417b4af38ffe1b5405d84c500a2594c76896251da52a962fa85fb212a072c11c492b9b9637142dd84a92c1d1ffe35f80ba8deb02ec35f86d5000202ec1f584c50bea17e41d18411017a370c00180d512564e7c37a80351dda4d0476694df1d0e1ffc990492b814a5bdc03e8de9106e39023ffcdc30bee586474982c32c4a3ac4739827715491bd62fa85f900020fac1d18411000617dc16987d308de11546f48eeb036653ea05dc0bd000607cc33b866b089e02ec37a8ee91b86107c2f58cd68deb000c05d80d9000217d42fc866b017a19dc22783a307c60fbc1e6807510fa57cc09e86f50a12224c44887f90ffe24ac579818f02f206446df8dad1b72013496582c71da92bce6e28edb006a)))) (q (q (ReplayFast.packedGroup 6 0x33c06b806100020e1c2fb85f90daa091c1e58e251bce3b8423f8ee50932126c71f4003817a36bc0018dbf00260b746e080d30916369a16ec5df05b9122e0018dbf0026122c2d180610bee17e428583e70a260f1a285c001070e371c6d586d51b8612646d6849b906e131a24cc4d301c206ec9bc448b817a36bc00083870daa57c4120c5d10981004e0018dbf017a36bc00982412be207746d380d31b820b7612382d387ca57fa120cdc70db219c46298dba8027000c6df85f70bf2004c6e382d3048e09041e542d3800636fc0098dc72be202f46d785f70bf24d841e295ff048311fc6e080d31b4d004e0018dbf017a36bc36c855f0026166427e40138db21b742fb86d526c2502a001cdab00020df41208da901ba004c26e82d305ba122c6d381c508c2000a245c4dd00020df4a1584550006071c6dd42dd8abe3952169c4dd0abe00041be83a5017a36bc36c86dd0daa0684001863b1b4e0754524424dac960002009c24100020df46d580bd1b5e01746e3824d1b4e07741698dc100260b742d185d10baa37146e1841b09aa56fa009c001070e1b5400942dd817a084c6d742d39b8e02f46d7824d1b4e07742eb84750b320e9436c84ff29e21682126cdc7048200046d580bd1b5e0e1c36a80d31b82093416e82d309910b7635f8dcb1b521b6436e86d500ea053c0a895ff272a36d4167874b1b865bec6d842d3817a36bc6d4805d2ece0ddc6d68db91bfe3ae4a7e82ab056657e46d8424d9b8e02f46d78da901ba00041c386d509aa370c0a884c92ece0ddc6d68dff1d720204b8087c30fb6057a120cdab017a36bc030805f00020e1c33b803f0482132c26e84d51b8e370c2ea824d1b4e034c6e083f10fba1afc169872f1b9612cc6d986192cce1154b4492ff0c85093605e8daf0cee20dc0ee824d0a810906000837d1b560e1c33b866b048211346e080d31b4e20dc6d680e105ba371c22b81bb00050b760698da7268236cc05e8daf1b56017400081dd049a3714285841b1b8617541bc8db52bce16f416d8cac849b0524b3e4241817a36bc000837d1b56017403082411b4e1afc6e582dd1b8e09346d680e11d7204343ea885f075e18646d9960b06f2579a16ec6bf1b96369c01f83a500021b6433886770bea17dc2af84610a0212346a28a271a8e17fc31b87a71a920bfc7624241817a36bc36c86dd0daa20dc524814903ba175c10940bd80c2000406a80d1017a58ac6d386bf2682372c6d9820d1b7e0df430c82411b56122c6d680e103460b7424c83af2a4a581a24cc20d1b7e00041c3867709ba13546e38dc308ea174c1f884b32ccd0b7605e80d5048236ac030962b01a2369c9a08db30d7e372c1068dbf0c32122c6d681a305ba00041be804f0dba17dc36a8da9075613546e183f1261a4e546da82cf2bce36c415882db18c1122e000820d1b7e0df441b97551b52371c0d784dd07575b7c466424181aa02f4b1586bf1b9603446d393411b6608346df861905ba013c99e824085bb00042fa85f7008229642ff8db0848302f406a80d11b4e4d046d9962b0d7e372c1068dbf0c3200049ca8db10bfe36b436c86710cf21b742fa85f71b760cf40d38427174207943be8e0318a102f605e95431cd102f62fd85f5046a034400086d90daa1afc05e8def1baa17fc1208de505ba0eac6f4849900a6582c16a8de109362a347108dd10e96376424581a70e6e35645d183a9023e35b224dcde11bd237940f980010db217d46e784ff09aa214c0d68dcd172257240f3449981a202f41d58de90482379400086bf1bde17ec2fa82351baa17fc36c85f70daa375c30c84990e8a364a24cc6bf0e6237ba245cde91bde1b642fa85f70daa1d2c6ec84458e6e364a1d5c0d1017a09046f280010d7e37bc2fd85f5046a37542ff803d0bee0fc41d58dcf05a6375c30c8a5b261a579c6ec82db19990eae1f8803d0c710b7606880bd048217ec2fa82351baa00f416e805107560fc428643ab807a02f42fd85f5046a03446ea824105ba014400083870daa128403b81410916373216ec45501a2379400086bf1bde17fc36c85f51b9e0b741f8849f1bd213fc26a8d6303fa2c2a16ec0d11b9e00041be86bf1bde17fc03082dd1bd21354b6883aa85bb03446e780010bfe017c2fa85f705a6375cb44861910c2296c408930d2a023762169c0532c164c34af3400380ba0184001424181a202f400086bf1bde17ec2fa82351baa17fc12383e501de11bc62b8ded00aa00041c386d51bd616a44898ded007a07cc36c86710bea373c27e81af261a579c6ec960b1bae0b6c5b48cc303d21114a7c420d88e603ba05ec0bd0daa5d1c0008387009e5724264420380020e1c6d186192cbd02f604180bd019103be2fb85f92e5102f623a8e548007000c08640bb8b52080a051c37d0755000e3ea885f0755000600080bb095e12dc43e83ed008619dc33580a3089e1afc1068e0f04823814001826704c237ecb5b8df88007000c1068001017612dc1698dfb0276028c6d480d5006a19ac257887d0cee113c35f8e0f01de02f402683d5277d0b4e00180a3000202ec25b820d1b52035401a83ed0cd612bc43e8677089e1afc70780bd0822010cc3b930d1b9a014402280552dee37c470287b1025e546a106c0ef000202ec33584af096e21f433b80a3089e1afc00186dd0bee1b5410680d501a2) (q (ReplayFast.packedGroup 6 0x105e3c0877f007e010c20b897d0e9e25ca20bc6a30f021dfc3a9826b04fe297452084158de61f1a13fc34f0d0e17b4115827f24e21054a3f88f11032105c4624415882a1084be9866684ff0d3c34388a71162215c464881b11de09fc20c947e882f105c13f47bf8d4e361a3d7c7bf0eae1dfc442806b0f5d1efe3df87570efe1e043d7806b115a0c6c34886db17ae283a3dfc7bf00360b5412987570082010c48993f727d201ac3488995136a284c50b836d045609148d749138efe1ebe50d87b70f5d1efe3ab89130efe1efc3d349138eae1e04035869113aa1ffc50746118d1a184246fc03f00821c041aa92948c2301040218610910b1a444b7487d823e0bca34ac31b0e8d185602080430d2a185242fc36306925202429d47f27aa49c241ec9e50f0227623ffc52529351f8638d864b0e891b4638886d08fab1cd4399925e8fa700fc0218513098d1f1e01f80430a9e13223e0c54f0a811efe50d87b78ab24fea3d9c7010df227223d7d5b50f4f1e9c3bf878314a11e9e03f878114e51e8602080430e971bf437ac68d0c2918ee01f80430df218ea303c071007e010c03986d30c0d18ee2ab84c88c73412c7a7817b222d142e28585cd098d181e3918531098d17760df81b7218d16a67ef81bb1f5d15d68a882b322cd143601f80430e021322285c03f00861b4c264449ba226532485f448ba2ae46842ff918e88a34134be59118888b0b64812443f9e1e410c0ba903086031a24a3642dd81423d62169d4b706824fb2124c0a11265090e39582418e0255a210bc297061e6292101c203129a15b44a542038ae215cc513410f87c65d42077c4b90dbd02d60498ada80271e04576400f8da6003c32f8aec801f003c3798ae8801f1be43bf8aea8007003c00180131c4a034caa18dce8027000c62b800f002602f470986770932015e0a88e7e802702f40078e1300020e1c36a801329b2015c1fa852506fd015e05e800f1c26000c00083870db219c433b866b093638940698dcf2d6211242e88e2b0efa08143b78e1e8027177402b400f8006004c057843f0152007c007803d00020e1c36a84c107e24e62058c2db2cd1015e2ef84c0802b043c00040138026003c0018001070e19c433586d5098e054436083f52b15004e007800300265b5c0a486dd0bea17ec36a8101046a0ddc165401386f2003e00180bd002602f40588e2f01c2000cb6b80bd1c5e000c01e8001070e17d42fd800f1ba6090c04082350d7e39244839341002a015412380ef07ca11bc05f81e9261a579c6ce8b68802b000405e8e5706fa398402b805f0076392cbc28217002a1e34431880d2d1202d412440b1800602f400083870bea17dc2fd80b11cb2080ca98805300aa08d435f89072f0a296a101c001017a000c0588e592e8e0394087c3870daa1322058c003017a034c6e9800f106e02c204fc46f01dd004e72c80d32a86374a007c03d0bf617e40874003817a004c00182d52c160de47098e4b05be394a001d3410026000c35f809f017e091c05e805d00c2017c000820306f2396c72597851cae0df426a83af2dc2218400796768407004c05e83791c25004e001809f0026579cb0586d90d7e1b543a580bf048e4e54afd85f50bee333c6698cc104062912009d5e72c161afc05f824705a64e5436c86d50e9617d42fb80131c4e38b4735848b0889004e36c86d50e96090400942d3abce582c48a424180020e1c2fa82db1d063a2cb2f84d50e6e35b205fc6d905a613fa009ce9905b63a1a001c09f0026000c06b80bd1cb238949a08e8506f23a5caf382db1d2e3b8436c866b0daa0ddca7887490ec2081439a830119b1027e04f83e70006035c05f80cf1bce013c05e8e5902a219c4335928d0d81027e00180cf01ae02fc6f3804f017a39640a88379013e0fd4946409f8006035c9a097d50006035c9a08e851c4a00041c386770cd611342fb8e972bce0b6c657809f15ad02fe120815107e2000c06786bf017e01541068dcf1bde0de4af38dd92c16375c16d8077000217d402082dd13b902fe1bc84510d7e579cb058e6b0a1602fc6f78de50c32375a285d60b0dba17d4020803f314a142c1018e9513820ddcb1b450b8dba629401f80411d16579474f82db1359114635f83f10dba17d42fb934106f2579c22880bf008200fc52c98a513be270caf2848b80020e1c2ff965f2bb60b6c70a40bf82a20fc405f4451abce17dc6e78dd71bb20b6c4f089df27310b762ff8dd484830fc400180cf017a00041c385f50bee374c027820d0d7e4d04725978504824c34020890714b109067308e130db217dc36a8e4d2bce1d1c16d873319a5004e00180bd00020e1c33b866b0bee004c28982410bbe091c2ec85d31c26395c72e8e5f0d7e4d0426e84212f0a1144690424181ae02f436c86711cb21754772877d040a1dbc76140138006035c05e8001070e1b6436a801309fe13f42c080ef04823962009c003017a00041c386d500260b74254850d0a16122c709450d800217dc72d85d70bba1afc9a08d091dd2537c2108d208a17168c05e805d00c2000424d8e570d7e4d041be84d52f0a570c1d7449b80020e1c36a848b8bba130216ec0130b46000c06780d7017a19c433b8e591c4a379c770848b09321744772848305b9126600083870ae9122e33b81d51a190b760308499285638fa009c5a30006) (ReplayFast.packedGroup 6 0x33c3ca47b788e6031a3d9c71d27c91ebe30d88b708c51e8600c93d08f3f0bcca5482f68dff1bcc26244e781aa139a333c6671b22152459746678a8e153458e463b8e3a1bcca1c4615868209b41158685115e23c226dc4db2695181e14683030ccd18165cf8b6706c62dca286c03929891066099810c80ef006403b4415803223644fe42178d1a1944bac4073803201449e9407185b2591a021d2411f16107491c4041a0160a0c8f6403f8d221a9c253803d8c9a1b0200dc03b083a0f5ca2140198032006c14598a50e020dccbfe401b8032085c01e80430dd21a0420a803f00e6006c4f4898d04de0104c21836530b22502020c019042e006c01f803d069225a200dc073007e006410b803d00861ba43408415003626a445c826f30860d2c499401b803601cc01f803d00861ba43408041069209b4c2298430f0a0d7c4cc953d12710106039803f007a010c374868100821d7447492a327f22582020c03f007a0d2c485401b80e600fc00c8217003600f402186e90d0226844f1826f06be610c1a4897c807f00fc17f8019042e006c0218607007a1054503899113a227fc385878513ea1aa49829287128a109c1b59266807f006410b801b007a010c37486810c0e105401f804105920cfc0388a07132227444ff80730eba23c46489771250e109a039c50d003101c600c8041007e0b2419f803d00861ba4340841900e20064c5286db082a01cc32f89a880e7006410b98a50db6197c45c40718a1a610a00dc415003620844d4406b905e4e9c9fc401b8082006401f831b05920cfc456828b003609bc8ec803d00861ba43408701104222e430298428037006c00c91d904a600f402186e90d02181c3808415007e0104503899113a21c6418d87470592246431a833f27ee01ac2138691105e27b445a854d292d010e30380190082010c038861513f101c631d803d00320104021879f0dfe25dc10b834913ba4fe4148835f1086210464893b300e201ac52e40718032085c4ee841500e201cc98d982b250e29623cfc79f007a0064380868d14ba1e143e38a408f3f1054a0e868d14c918ee00c80410086267430ac68d0dfd14362a2850c8c0f237c00c403d8c7600f450f89a5082a29ec00c898111be5d9450189e5125e142e13583472f4a1e7c9fc403d8c76105453d80190e021854348806b00e61ebc31d841514f6006438086150d2201ac5398a61134a00f400d8041250e0954535863711be5d9450189e513021e9c1228f6d04ee46ca035c63b00d50b7637583453099092633d844c803318ec20a8071008601cc00c824927d201ac34882dd05aa5d943d98a7b130a4c6c511875104d609fc34f86f32b0629ba16ec2490c7601ac348866900864fa400c841500e2006c039825327ee50544d48a7b130a4c6c51187ef14dd092600c807104920c7c01f804305ba4d6c32f86d30a16181a16ec7a1082a01c401e804100e629dc4f4898512664c6c3db830304560b7451142498492006419f863b082a01c403982d52eca1ecc53d8985126609ac3d0931b04561edc51198b32eda49d23dbc63b082a1eda3d9c41513525d944c647afa50e196200cc071082a2734bb287b3063e27144d6801b04a6262400c87af250e4ed44e18125048a1f4c4e0868d2fc91f4e03985fd0c6e196486e940f11451ece20a87d28493105412487b30fa720844e647b38c7601ac348866900864fa420a883d0f661f4ca0a8a7a8fa710541a787d2907b00f402084152eca26145328a2304565dbc49947b38c7601ac348804327d2006c12993f70f6627944c6896913ba27544ef87ef8ea209ac34f827e8f6718ec0358669082a1ecc3e9d41513091ece31d806b0cd2010c9f4841500e201cc3d9941526351ece00d825327ee1054020822b235a20844d4824514dd0926020863b082a01c400c801b049229dc4e2897d14e65d941a78253063e278c3d08a5d04564ffc09287750241092631d841500e200640398249139a27244c489650d525d944d68785137a5ed49828123137224f4488836b2af109263d982490c0e197a124c2490f8d1ede3db8a548f67105401e8041130a010c49987a114ca08acbb792a9144509263d7982f082a01c403982490f424c6a124c03d008210544c2863b14f60d3c1158f5b14aa1edc1248a228f5f1b4c20a865f13991e9e13787ee8ccf1bb4a4e441984de09b44b04417848a23aa20ac63b082a1e8453084190f4e26043338a0311be272411589a504d62944021803f2cda28ec2b1870f082e287c3518753007a0104497925b01425dcc93a8f6107f6205451688f70b2a53344ac46678c76105420c8a51008600fc3d3966d1476158c38789810f4229844d286a306ce1dc447d88c324ee272410b866713c9106620a863b083228ec3d98980883318ec20a89810c7610549568a2d082e287c3d787a114c210644d286a30ea609acbd088ff30d60db44f28217107a27223d9c4150c76105c50f87af0f4229844d286a30ea61f4c3d9883daee624ba3d7c3fb255a28b2333d831125d184635584a30af655ea20cc5ed0bde29843088a6a882f18ec348806b0f6e1e9a20ac7af082e1c043ab84150f8e1e9a20ac7a10f021a1c3ab876900e201cc8ec841527c220f49bf88df0dd227d4286854510bd105e3c0877f0f5e1e8420b89a1082a266220bc7810efe105c4e284151379))) (q (ReplayFast.packedGroup 6 0xe401a8f5e9b0f361c6828ccb06be313a6c3cd8718560db46504d8786ce0d8c6114ca9995248a42da9176995316c42e4917c983f2dbc654837116c52d266188b4906de307a5aac36316a92dbe1b3835f06ca2dba170c71105c135ee0a381e6970f57442b585670ac62e1a6b6d18d0bfe46026acd0910bfe421a6a4d16922aa0ac48224d479a8e171c2e4923e9a8f461c2e191849a8b47942e3915e9a1b42d40d58fce9a1717fc1ed94dc99d332a41468c70980b14ac03b4c038e3e1e7a600c4a92865148629088c930912cf635595bc92f325e459e4bff8416280a5fbd1bb23de0ac483d4b3d967a30146008bff167a301460087832ae62fda364c6c920f52ffe3bf8c0297df10342078032943f0a6c11a4979967a301450f8c030f0225e45fb4aad84222ab4296807692f325e42928bef155b08445018aac97df14944bc8bcd17cf153c2f54bcd89562ede4579594967b2edc9ad859717fe5d945e68b3d06d64d6c38a93b517de0424674859317cd33a634f80b90752119c2be8bf697ff4a1c5ff4cd784de0d9c19449ff881a27fa666c6df09820e1c0004cc183420b54122810904a64d7c86a4caf852e0c441674ca5877e0e12645c2a702c60cda630d045031a3c42629d07b20d20b5c82f4c51a6e213749a54ba387b20e325d0c7851af50b761af82dc97230e943df4b0b8c8e4a4a193c32709892bce28b851300fd2b5e53782cb0536094a552c0dd2c911ef609983d30f7929ee121961094ef03840db815e94e70d549414a6f852e0b2a535c4eb03b65e02532c0e109a62212530c36729952976388871d0a2e447431d82ff0c6a0b8c0818e008c9f1c6c327861e94b33e3413b91c894ab1c4466a47598d361d62528c23104a9030e93492a101862782526d26900ed290637c84c69477082c03b4a2da7fa48d2511c71f053e25aa50fc5573101283e38c8748810b02140b844e18ae204242708a0e893f083c2c4849f0bd1286e1d4856f200d127e24f88ae931b0db44c64a178a3a1c749e04a138e9a0de42f54a0f8ae24aca0aec0e1037205723c3c0e503c605c2004d643056620143e48008803300643c34a07803239f2501c019293127fe00c8a4c93fb006464549f980325e3a4f9c01913e527d600c8d8c8cab006432a41cb8032072a4f6c01930cd27a600c944c93cb0064acc49e3803260da4f0c0192f61277e00c92a493bb0064beb44a5803212924ecc0192ed5275600c973093a30064b9d49cd80325cd24e4c0192619271600c971893870064831469380321a4a4e0c0192b9526f600c95d293730064b1949b58032502218bc019062d26c600c8f56935b00649cc48db8032236a472c01911c926a600c9336880f006420349a580324b324d0c01925a1267600c92c28067006401949998db61d224c6c24513192656685836d06ce32924c8c6e9257d2636475933130d5262600c96f4821704c408545a588b616940e2849324de5aea476c36111d926161ee93d693030daca4a48a382a2228a13fc75104fd0b7614782dc9137035444d497d883e335a4bbc13b041125ce375983c92df1a148d848d981222362169c26d05a520a61a0882892d31baca0340178286005a184c689061125960a196ec8d8f0d7c3634009825a0022485c1b51215230e06f88c281470f3c05149618e4a5c4a22ec59308b90a8e0679884823b0a8c08e495f8e0244124acc7012ad50b2e38082ca85a31c041684945829605343a6494183c6609a49ec66f2f291d8e1b89852814b00ecb4d401b80320fd49cc400d858e56da004c0dd01e5001620e80090f620294002800d0035139e20e84e68ddf0d4c1a78ace8d2f056c1fe4669a5d203ba32cc5170dfd119632c86ab08c91966027805508ca102424345fd8cd219b4243446588ca17f432c988114f919662328a5714621964512849112be013c2a3900b017226aa32cc5fd08ca28c452b895f0ad2100c2a0869714fa1bbc49986588d2f1a5ca0f97e08ddf295c2a589348bfb119452b8a7930e61e1453e44658bfa1e043c1846530e629d2232c5fd0f021e0c49e856b00aa1bbc51786a10f7e29b438689a70172533447f887908ca288449994268ddf008400f86ef30f61d8c33683572e1d24f64ad988112ad24e60d881c3218124ce49785a092573d448ce841d2321246e0848919875243fa166c2cd1235244611982168bfb28a448885a1123217f4521892f125601fa497c05500a2145c38e84fe92571dfc37b8a528bfb009403785fd074624ac28b807f0efe61cc529492b80aa014426086d309fd246634897e1122b007c0544911929e15cc03686591222084c46f49118ae6013c488900d284e284420f96271e09244e02a80512e85244602a8051035643fc22c91029217013c02881b1035a3f0246fc055009e467c7ef84592331196602a804f1eb90e861f783a10cb1236600c82712e652326bc5849d07fe1aac2fc85f700025b2c1c384872c7a5fb2290c0192f16127435583ff09065cb41f492c30daa1b641bf8521136213f2461c17d2c910b3e38082ce917313aca374121828a541c090812709ea551245bc0011b76107476144818196120447348b18d221efc9fb85f72b4a00fcc4492d92b4d22be00c92b4915b006446c48a3a6c214c2442c1a30219217e0688e6c907b04dc15883048fdf0df41e7838c8fa706cc10047c7806a) (q (ReplayFast.packedGroup 6 0x3fe60dc8ff8a363062c0c8817920610af615e821ca35b43140e18fdca16f42dc8a481a321f9455e8c290c103724452851cf87030e4222124c66f04913cf679e91571efe05d489c4f9d830a06647964f3d82ee064479e4f1d9e3a428c0c38f9c9fa306440c78f7a9f5344ec842817b1f053b0e7618fd09e7305cc0c38f389e073c0c7d451a18cd619dc2244a1f943e4b6a736d5b1191639b250fca1f059146768ce9227031a3e528ccc16913c144660be9118a32b274496d518f81c661528bfd5b100653b160248ec4a2d70a6c16747158e2a09146284f19828e3a9272cc8d5207205d478c48d382a60c7a21fc8d3087e3964bf4902aa2cf3ccc0c3902e9b534d1c6d794e91b5205cc6d65157831e05e479a515381de0afc82f4f3d831a3cf28a8cf5103024462885cac516360d14571510996562ba41a28acaa20b3d340ca919ca20743148c481b9223143fe72e8e51030a38ba85bc1a7035a42da871d5f11c1d426678a818f2131437e0c3818b1f21437600f8170a1af435c86e8f8303223e7286ec18d031e48d286bcf5522fe06648d450cdae1202aa864d0d72192433478481992099435e86b818d0312064478c50d7af46062c0c78f0ea19b065cbce8f50a1933d14bce9042a12b463472b90c8a1275434ba0859702e1421e81482d920f1420e1f383c8a0c705ec7a6505f829a50d278ec18b031e3c72781c18703163c0a82dc1951ea93ebe10d8238890f0bdc4f083951f5d101e2038486a0970a9c019503da1be47bc16f91cc966b2cd41a28b40a04f04d49c25013870a00ca2bac575207a41041569042a01b467c7ec84612329402e15880f89fd3013402580471fd13f86afc821d0dbd3b160268ec49d873b0c80981b5035e43f27e8cfe11fa24322803c3e727453f460e1918c9eb33d64131826723953ee67dc91fb21ea0b6c8f14fb99f72438c16b90d69f730b6416f91d29f630b6416f91d49caf0b6416f915a8937395c24d4faf8dae1322774cee91fb13eb6392879e855317e41544f61837244427adc0491eb539560d98fac8937126c72a8fc3038642927afc2d721713d760d181ad035e451a44dc1af113502c607080b0871f00e42ff83db071d3d6e02580471f613d668dc8265241535b66b691548aeb15d415782b122a53d5e7ab907904ca41527abc26304ce416a7a7c2af056243326d5c5b51b55197632e84fe9e5742c40d691429e030f5c1c64e579caa395c0d881ad1f5930a65aa8c289d7f06ec75f4ef39de63cac780493992723f62795c0d701a63bda780cf4d019e3f62779c0d501b203447804ee9a18207148cf49399272461276ec04f00ed3b6616c94d0997f0fd42984649997e1dc21e2c3ef0702043c32483c49daf10f4b494ed580aa3b4e1f180769da306ac8574ecfa21206b49244ecd826a07fa762c0471f713b0e0d981ab22153b060d981ab204d3ae60d58f2a9d6b06ac0d890fc9d4b03a40924e9b89e604a207cc1372a6a03e274cc8cd299e5c0274ac3e709da3a4e0a385309d1f14044fe84fc9d0b168c1094e8387ae424a73fc66b0cee1132051c4592d1a54fc0514e7d9e9e060488b4e778e020b0436f4e758096011c7e842b3855e0acc8db4e71aa3e1fba737c14713f91f5e13196e48cbb078427c43b189aa1974a9283b080e304b416c80710fae0c12736d47b0065138638784e09cd72a440508b3e91a710fc0c688d29cd33f5488881b7217939660be81811e1110fe9ee843e9caf42b488981ab1f91395672a81bd034e06e47d74e55893606940d18fb68bbb16a42ee81a303523f022d4ce550bba16a272acfc3214a071488d4d519aa233ac61e86c7196d391e26884571a8500161eb800480270a64009986915d5004e14c86db31622bb40098ae30efe2ba418d8bd680270a64c5880128ccb09142b783a90cc938fe08490d49c6b38d414c829715a21b6c32f8da715d938d636d865f1c6938f63c28b2c9c6b38d41b1835f158138d614b8add1c670d9c5574e3186c22b72713ce2706ca0d845574e2794fe0d7c5404bcdb17200ca2c3c58728191956378865491cb23945e64e258e0217dc39495689c47053c45648318a2a131a332c0b90d4a1fac5cd88310cca621a710c04f1311387e09880dd055e03da70ac21b0465384636b84c09c1f19dc33884869c17009c08d80c49acf04dc1588d669c13182cb9c969294f729ecbc04e07887a02ba702c3eb2d8d29ee53d8cc69c0704f49d64df98c164b722eec1a50bb937de016802704e937ce38785712555154e2a9853c9be340cc88981871e6d0886110825a9bdf330c0848d629bd3463c2108f4c9bcf05e40b990a09bcb0a3c1488c669bc301d408083269bb3155c983866d0a8132fe388870d0e1e32fa6ebd14b0b92445a6d1c28f1b4537561af83671969374e0bd81752089374610581549b9f0f742884dcd9b9a45b42e1916a9b9b17242e392049b7b182c11d4dbb89fe166c9f34db585221c44a0094709b63014402982f29b470a346504c61832606348274a59a11e48647c68193211e48648e48a591b451b263648f4722ea064c82246c98d9206246304dab8b92171c92b4da786da2ac2609cf812106061c8be46058c0a0da46094da385662a626cec2770bfe25e26c9c71d2625005e9b081db002e150a609cccb06c234125abcd9318260dc45ab4d9386da0dbc5a24d8d8076) (ReplayFast.packedGroup 6 0x4e2e25092e0a66f051418a8ea49eab3d0499b8f548ecb1d942a05383a712601a9bfcaeb159a0d045545377811e079a9a3c36f06d22b42540ce2715624d1c1b8836d15014d3e387871115a54d1e56e836b15294cf659786ef15553dce9e38c710696327a7b3cf731e4e0b6c7b34c29835a06c47de4b4998522d2299bc6191e954cb618a874ca517469c9459255265a509c24e85a0a65b4a2c92a89a929f2169c2d084a1265a4324970837aa65b4a2c2d392550b424f6c5db925e8447624c13a822305954c9e18c84a6a637520c36d9284a61b0fac1f2838492f31a244bc4bb789422eda189c31300ed2efe1a98bbea5174c34954839b25164f6c1bd88af25c23c2492f50978692425a986d30d234d2b0e1a4834f15854c4e34686fd302e0394262530db00e4f6c35e86b70d7e169c98692b129de4afcc4883eb07ca50b426086d324be18ac8a8854921ae152c69e943b1a654c3635f86b70d7a14e4ba095a704ea00b4c0b8401258662441f59724816b2bac05a8b2aa60f4c1c5bc8371185d4c1e1b4988aa5ff2afcc308c2ea5234a445d552e98e1e1c4465e52a5a42e48960c7917492fb48b47be917912fa489292ac16b135117f6087971102e257ac04585fca34f4a9492a45a78b4e469a96cc6f309814b5e5f0854d15454b463bf807ea59b280c3a244a7894e01da961c07509594afe37984c1256b0fac25651a7a34e16b42da91a29a17099468552b1a07214f2952c5bd0b8216e48cd525d81ca605a2d3c5a72549469e92e85c7234d4a962dc85c123494a862dc85c122f14a563bf8b9ca417482c681529196f2024c5b640198cf21b7400c833ca51b31749d28d14a453451c847817b1f194596355849d2881379e493941f1bcd3c0e7818fdca0cb1e0c9144f699ed241940c39164a507361467e8093198502d605a8b2ea4f7608c3bf920ba4163642914c78524513eb69438faca4e334c40508bfca09f1c9cc4d4f3f9e7e413c7a9817b223540ee58e8ad501262b8a6eacc3b1baa339a79fcf3f207605d478d4f3f830e05cc79f526f99920c0c64652679cca2c7292fd25f0f0a1e0c597525f96561e045964dc18002108420d8dc0902f19c4335881685732104413884327c608ac938986d0571440ebf98c8c8cc334146478bfd199619846c250b3a166440a7dfcfbf035a06ac7fe4fbfa1f206c47df50b3a16606b40d19144a16742cc0d390f8a4b71aac246444b87da112a92bc00107b60f3c76f52299a2a327c62e8cdd1b3e0c0c363520b81263322902cee30b9239728f6d3f70f4e291a8ecc04f00aa12128e9c251006547263c0895ca363441c498429d85360a7413a89e8a3530fecbb9519da4f229828b3c30112f2610a883c781124529569db83672f5e211c481875914aa29824bcc68112f14366014958e92271644489501186ca2e7a7f8cff121b2441c0d59010a2a706fc7eb514da73a394a88ccb5506da2d22882d32b24fa395620780c8964760545914d0d86fa0f3c1d745dd90b20eba2d4c5dd0b5234340d78e54a1c71fd43fb87cf273e5a7408641ff825e07fa442c0e111092a0e5488a951506024c54050499bca03ba3e9c0d10fa5001606b800499db04d467649858b8a26126f2c6d7209117760ab85dc8faf04dc3eb4ce99bca33a25aac35f16a9299609e8a648f0f022c3c34885825e22123e3c0470f8d20f6131883c97370974a804453825a114a244d0e3091110561f884148f5f0dac5cd469d8d3a1eba676c0d519d9437e3e788cca1bb0dc41b48b48a1b306bc0d98fbea14305e40ba8dc4a13352ecc415097954e2a740498a9aa0c7079c27581ec891319dc3388488a0b713a427781eea0a33bdc0ca8fa094ef020453b504b85b20b5c86c475f8b7e1d7a824c6dd22a5410e4d282f2a07316842048540a06b1bf4aa84995932a40d4689835f19b540d64ca8c5a91ab437c46a42cd859a24d25bac5f90bee19dc3388b749bd3463c7129610925737a44954f49ab6e087417a4de99e9237a24f0c9e12fbd3cbe09a80f49e0f3c1c7978f329fa33f4481a9043209a05dc81c5043a362061481550359fa2474c0c491189fa33f4482191b121013f468e9917b02e644e2796c13b025e43926f3cf2d1bce446c0bf904e9bcf379c0c5903a9e5b45348508173234d3c4e8ce8fd123913c26a0f90c897df2fbc2a048d59e26063c84b445188a223547848f2d032a40aa784c18302fe3c227cacf95220a41227cad099030e062c7ca4f3593a20d74306904a9703322c5fc810096e3287c11d4b6582fe3cd25a5d45b067127ce86e89f2966f2cdc5b28b4b17022dc45c283490f4d3c7678e91a920b6414279cd16702ea05cc7864f159e2a40d479c91149e2b418c79c81751e29418e831904888970fc42254f49883e106c7a44bd18ee61b7a5ddcbd11776091460442a5854a00ca332c36b0cc9428e8519184a3ab32dc05c8c22a3a7065c8d8817f22213f2e5af8b3106922d624dac6d50dba26d2797c2b11e5d235646a845102f2063c7834fbb8b92082279ac195032e3cd2768c31b0595396672c8fbb034a3b427ddcfcb03463eea7fccff9215e3f2c0e191409ff3474c7fc8fbaa3a706f40db90f4a3970d0460451c99e9a06648bb51519e7a45448bd42a985520f0a8dcc06f00da14c27ecc70105861d1a741c2631d0539668608fd9036e4452228ce5908a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48dc39991f4919719b433986c088b71e640a881a1228207546a7845b07ea2ffc82180551466276c52b8a2913ee0d8c2b688ca88b761cc0a883772216507c4fe87bf180609646c3921b242647bc90c90e91fea476c7bc83df04ce04c416d80d308b65c8c3e351418f320544ace913b8a5201da68cc55724c908c6b858231276e153468f856d1a31445e38092db0db61d1a4fac16902ca27d42578bcc8f3305440ed87992d560fc44109043134a01dc9fb859521dd43ce899907b02f63de23b2c5570ec93a0e1b38c4c88db11b4ac647998b2a1e62058d13323de43a490d80b123b51e662cb81dd03b6054488b90071d8a54741f68cbf237201fc1bb81d71bb24e240578e832e0e1e7c8429255191656c43cc85332025421688591409d071b4c36d92932b0e442c8a082f3264e56dcab0810124ce363482b8e830e663e0e7b7906902f644a2741d1f7245643cc89d921d1f0642140988e82a2834e8c6c39298a22f076c0a888210a52410c88b852927ea01dc4ce8023313643ba88bc71b21de01da223c0af088e432a88ac33d06b943be5238a3313b6295c514898d1335431ea1e89a4a16b19b433984032f311d0685a8741231542967c09113038e42927e6cfcd208939fe00083871cfd02561398094a09b45bc82682b122b140ae01b80351e1d3ae675c91569ff71e7c12c4fcd9f4206f48154e119c22445c8c381b921853eae7e68fab21ee06dc7fd4fab837206f47de4dab9b56431a782c5c71e0936ae6d58faaa18f36ac8d285b1233543068608c110f0a303a860c7830f023032329c65300ed086e10d8234966b2cd48c38b35222e06f47ed4fcd9f9a450c0e190b09f971af435b88e693e727cc7e550b58e82431a857cfff228e06dc87d503b89860faca3242418e3e09027e7c71f0e921b5c17c4e4787de269260fc36b183d30a610f82748cb730a4c5041b18362069c32d41b1a28e06c47e747419c8e3d7485a81b521591cf63a0873d0dbd3eae2e185ad233d3e060dd81c1217d3cae2e190c09e0b170c88a4ec18a661654b32867c9d733ae40d381a321e93ae68a081ad215d391e0d381a321f529de53b959b2d15042e16c810a9c2351dc7954b35966a450c0d28ffa96f317248a54b35834e06c47e64b198d5650fcade49f3966a0d041a78b7882bf3b047d5411b89324f6c0af89a902be046c0b7816d2ef245fa4bed3ad235a4ec229ecf531d723c121e1cfff21f606ac8c5423192fa2c720afc15f023614f20afc15f04620f0a2fed23322fa063c7c04231823627d4200811b0a7619cc336829b0e023334a1384c12ef217f44f9823105965bf418786470e5927ceab695eb0d8125f6584856d15f90f0e08d853b284e057cc0384012516442cbbc85fd00fe2c641e186fd098a5844bfb43c3b00e10048858e47259601d496183a3078625f42608e110da649a481d89f29c8f601c9594b19a46645f47c0818f24cd27ce9138e472441057e0ab811b251614ec33989f3262614ec204885f284e5de41ac815f00fd27ce38084c501ca27ca42fcb871ad62e7c2b78d5686b319cc33692d92ab657acaeb415fa73a057c6828d9117fa323c6c2842304da0a3c115976882bf4e7494a982906d2486208dd3db25160d6458c89a9221644e4916917b027a046caa191511efe035403e82090fea1f6c89c92b1034207940af80e121dd046e885917b245a04f489c8ff7034a020406882070fea4ebca7184550b424ddc42f92171b0e5a3c08d830f14de477410c8beea6ef44e48bd8ff7034a034409e82070fea1f6c8778a772706454242fd611273a3f448409139245a45ec7fb9217163a2b8c09c836710bd2c6658c92bf83c650fa58cc35925162c6492a92bea5af56ccc0682f2a57f442c90b93c71b0d2c6695f8b1906f54afe2d0845506b24a2c95f8b9d15162e3c59d8353245a45ec87784d5244211bc4c29226a57f0d647df51ada75a0d441a98bc0a2174f2481cd03906a60d2c5ea503997f60d1c6814fbf9f7e46b4bf74f23a2160d2c1a88c689e3f313c3bf8c4c88471a04bf5435986b24a2c21189a9207215049c494ef207617f403f4e1d9e8a060c88845fda5b21034339866d257e1b04328956c88470d6481c928b27064acca5785410ce619b4a77961126ed0d662fe92550bfa4f2cc1d941f0abe168494597a91e3e2c6c58e8b0915462a2c56a8aef06b22a043a8870f02121a8ca66826b11fe38742118f249e3f3c7c96b854d06a6347c6568b7f02124f1485e4f1f97f635a45ce8d2f199202840848f1f03223c8a993c30f302629ba2fed41f25164f2c2fe85390b2a4c9c9d290c9163a2c245518ae315fa2b5456283630d854c9e993903b291601fa81dd03b241615349d153278d22113c993837aa747337c6988093195917f6945941f2796168430297a90d564c4c95980e5302e17f496c84c100fe1c049d153cba5164f1ea0f93c6a7932c6cb8d8aa2a78f0dec18792c7256518163028d0516e60dbc65053c5831e3c8a959d0c90dfe499c03f41d182124accb8a81d0a7831c246b553b78cce34c29d8cac5069e2a8a9d6cbfb16360d3464653a78e3e5c329d2d2c706f54e8e93d8660a73b4e8c9ce834f27914e8e6468c6906922f029cecbfb0682340a9ccc1332731110622080aea73304fc85d4e359c6a4b6a220d45b0881431e88d81b9218d4e3e3c087831af1) (ReplayFast.packedGroup 6 0x60ac6c58449276e521469844498e0200fc2aa84c501fe01da0cfc31700fe1dfc62782a11c4a362c34f85ef17fa1a2418782970e0235ac3719041046211246c2868d0fe64edc6988309261633fc47983f91aae1f9c355819e88931a7c31b8699116a627430e98971aae08f41d286ab29de10242ca988d05e50a8618b807f0efe313c6b58231191e11246c582a11b0e22a442388f531664e8ca18866088930a3c37185ef089234c4a189389284e36140ab85953016355c4218c913139112614798b319fe23a46ab92a30e0653ba150c07f0dc61dfc150872900fe1dfc52b86d70dfa49a46c284490c9a01da224cc8f00fe5754adb8bfd06ba08ac8df873123890a863948c8f051e081452b83590dbe34c415098b311d24a8cc05815729de355c67f85ed1b0a191c11996fc86b34e242aa946323321b7a18bc2310de60d6418b44419b2235a4b858d550eb24cc43cd43178fc2362462683172742332436393f905fe210c3a68c9129210c5e6c88c4d06ce1f846c4870d0d36294c6b484490e3e1d143a48657062d0d66118835900d74e8437987e12aae0c6c3a686350de6361c03586810d3222d42208d8b189e20bc665444188be1db4220445f997a310c4178d648883229c474844080d73124661806b1afd110634086e9132218042a2838725b10d6611886f30fc2526c1ac8d6b191e362c3758ccb0e2e33a43aa8c4f1b0e09bc454869f048a210c42093711922136c46e43598462526c37987e11b0e0d6410b8651044e1d3417f844112d21894412876d1885110662f8c170d8e32221acc23129364ba437987e10eaa0d6465e8c431aca31fc6b193f904de0914340845f05ba350c2a2840086b31104118949b25d21bcc3f083591892321c6618d7f04de27d42f782450da213649b8435984620d62454d3f911a2317a1acc6810882526c3b688a711d21d742a292d90dfe0e1c30086350e9a4b1ca1b93890a8200bc1ac476d91ee4a8cc35876d29de055c66b947118451db661e93f9196d1d969ce9102833f0814a1894ef0cfa4edc938815702d2067cc4980f1059d1a6637488a926d21804573875c8c5b0f6c1c644499b123324626910304de091452a884319223142220c6eb0dd2321a1dcc3b90d5d0946b4c86af04a20efc4ef44379e72300a21ad7412ff5022605780a9088210dc21a869101121122225c8d5232d0a76469837a84636164c39829d00fe499c225829d237208c43168765271202bc21f84b322a23cf44d490391c3918b6821844b053a4e2405794ef2d4208c41aa90850c1a08cc8dc89f9003261cc9c494ef00fe114460984b1095e14cc37a86991af64cbc33e833d04a61aec36d862d1eda1db484d4d7b8cde59946bd8f9a8d3319d434c86a70d6a4cbc12c909b1edb332c62792711b163db46c2509b8ea61dfc5fd8d2f1aaa323462691a91b05410e225829d271202bca7796a100fe08c4c39835d208642160a684b3197e232c2a050439826361cc118e251d0636446ab8d31189e362c37185ef19fd3a0e3bf8e82a0831c149e0503585e61cb27cdd1b9102b32fc4c486c0889761cc0b590430462507c225835d1f35112e14e941f208608c440a844b0a62051c0a9814d206a361c4675035852e0bcc167903525b9205614e815700fe40e4c1188151b224edc82050438aaa0a7481c854502ae01fcc1188151b2241066988bfd0dc60c24136984f11e12056c1190390efe34bc5fd868b04da028413e8c4d102a4a8c66b4f9bab5643227cbc14d200d3d4e5fc897c9e37263458b4df1ac5a394214ec29d0a5214ac6f84f1984da09fa6f8c231306601da4fac367233a234214ec29d0a5214ac4918076853b61cc0b5910b02d60a7429a9685046227d4ad5835d1e1127d6aaa89f493ef27dcc354dd39cbe38340c38dc698c356d405745fd8bfa12cc1974c139be2374c7a381731e211e6636c8798980741047a1817b221d29267cb909b030e467a197c32f182527de93c8cd693eb14ac2948077134a276c4cd91ed13ed1cfe29593f728964b52211c42313225114643432f98c23d4c0c48f1a853b61cc118979313ea1cfc39d83f50e860dec35f86510c961aec35a8077028e07acc5397f71ff62dd4a86829d291a0cc4197823b044a27a214ec35d053a502cabd49f584625e4c4fa852b1312116a4fac2311492054c4fa85291db929261188a49180607ac0f68147024a009c0644c038462292478c97f694931c7c9fa49f583da4cdc0f749eda84e53e405580890a851e6636e89bd149108c61bc81510f3208c41f889f502d627b24fac2312d560fc4c398799288e05444fa8d4f20860ddc03b8d87221627f451992112432137487449f584620fc43cc815113db567403b46cd8ce2091c24642318f3205449ad823108b60fd44f6445b8d5647644658d8f00ed08c63cc81510462116c6a786cd197e192c50193a721dd1b36118879908b6058c0b3815111960ddcad889fd13ea54748dc86cc93eb0544118879908b627f46a793a70f7e43bc89d46cd87da404a22dc1512b3a116c5ff8cbe88b70544465807706ee3e6c73642318f32054422d807f2a3a46e465f83e707da45046a78377283e300c46594270a7661cc4fa8231210a12c4885970b05e6094494986e3047a108c3ae877f11e235ac6c586cd1aad45060a8845b197e1e6446585429807300c9b2910a9807)) (q (ReplayFast.packedGroup 6 0x1e241ed890510ba190c133882885bb509c9c481e102d21554379831506b2417c24340c388823dcc2fe852d01861bcc15482dd0c9e509c9c4855503ae0d741bd92c71e11193e14786eb0a961b0c478932910f232444598d3b17c61e6c180863527d6375216ec52d0a963dcc21383a90d3a339ca1386910aaa11dc1ae922085531bcc38d87bf0c9e560c15440c38bfa14b42a5844117d61a246798c4105ba32ec38f8315287a030a39fc615132111062fe873f088221dc6a586a10a5a168c8d5875302d62fcc4538d75118a4e2469248c587f61e5c345886710e65edca49826b30b9229e51e87bf114e0e9469294d7292521de45a873e8883231445a816b11ae4e2429685630e1e110446e88771966263461c4877a82221dc43a931910d223ac3cb8bba91bb1a8469c88dd19aa219c47b88730ee2524c1b6985c91bb30243cb8d3891af05ac46288b5271228bc00c8d1b015e288c5f480a102d6183465c8d5b187e096c1b6937291a30f94b3348c582d618349fb844104a522d63c0852c8e7f17f4296873f1afa3534375854b02d62fd43d588f126521e5c9c48d268e7f1cfc2fe852d116a367c6b0816b18224e2446b8d40916b14b4462854b02d611049c486c311e24ca443c8c911169231629683510dd6152c0b58beb0f5623c440c93891a3a5f0462048b582d64e244598cb51a76105c61d48b3a8221e5c605473f8a5a168c220864f0e7d229e38d803f11620a7c526469d8d3a5042365d0830d9517f62cf85fc8fcf0d7c1378291313d17f63f392a70a5a1b842fe8825a71e2e846be46e1914e1e043c18c9a8bfb14b4860834d0b2a209418b86af06ba17f43c087830ac61b8469e45fd8a5a2094a7781570b2a1abc18b90c1069a22cc28287850bfa35042da85b101423d147bd96ab1ef922ce1a68d1304da20ba454c34b177d17f62ca8409245e1aac3b286af1b1e28ec2fe43978f021e0c6bc8d110e1e158c1cb48a7993e1e1464e482f9a7e368468998b3051e628a412c595284d1fb697f8351069630523f3c52d0fce1fb2061c31501851f9ec3994ef02d61f9c3c0861d8dde187463746ef869a0d0c1a88bda8d331a643778351178d1fb6296859530e60c5c94787e7b0e6165418b835d0d56165420494ef0fce12846c78b3d03aa50123f3c4090b2a1d9451d8ca9180a2eda39fc6f30e7e1f823b6c4d109ba43b2061cdb11476030a3b2c04f00aa496a3a5c8cf2d2a1d2a368d79b0da2063c0bc8f328da31b44887474b9ee2063c8b447038e0641d48b781871ee91c0ec38818b031e3c32368c1831e851abeaa1897b015d0efe39486af2d320efc8e946cb8fda0f2a363c25d26711b0ea3f98b317c51a7643a93693165113e2548691089d1a6664f834d182119863718c9d0dd63682318d5e130d518969cb928c8c3b0d0c1a38bc48a5f463c26343b98c9a0ee2296c4db00d5067e0cf83150a5e14b46d8807689b715fc2a7820f2f26179426cc523099b149c03b445f8efe348a224c36713ed10a696983c88847488c90f84d321d50e5e64d8c5904630d0c4fa40c386ba0dea035d85930e6030c118839700d6499c03f83550846515a035c0c315c6442c1cb8b1b0462499c035807e872f030c58d8ac5072e10a458e8b09046253bc3068afd0d421dfc03f819f12222b54146844911623c6c55b4449962a2a8c5628b1b15de112413f897304d20bfc3798999067910a61cb80c316362b145718aa329de030c58e8b0904622bf4361877f06c601fc0cf8ad4872f05ac0618b1b02ae2b14491823115c63c8c1478aa306ba09b41959267108e01fc47a947f0a8a1bfc08d820b2595030e1cb955301850e5e0619343072e030c6c88bfd06a649c469886870ea24edc0b594ef1a0e355c64783fb316623c4994881908520e1c62783fb04d61a94bb992751b0a089c3a54423a906555c18d821b2ab10e5e061816b08460d5c1cb83368847030c0b593890186341c061816b29de117c7a9823108921834211870525d2067c03f4423afea1d4c2668423191a34bc6aa8c4d0d1602841fd826b2ee6360c34686fd2f1a0e1c214886710e25edc40d97dd1b11108ebfa877f00fe067c488842311d223dc3b884db06da136465e44db884623c440c8c17186a3124050822b04f113663a9826b06da1a246568cb718be62cc1fd827f11e223bc46297b9198603343658631198913365fd8bc117c22ed43bf98b300fe23a40cf88f717960db43b8445f8abe0c5a224c16b0a8a150433d840f081a0cf41539363020201b479a97c888832774511431782d656744f242e587521a72150d2491f1e063c8c640c3b0e640e4061419f8e3e0c543a4874d1b621b5c32b8a4c818708c406198231a0601fc682949b19ea30ac6c3949b19421bcc3f08427131a33ac12285950802509c2a28cdf033e31a4aab831b19fa1d344c886351165067e34d870f1b4662cc47888ef11d232449d988f726960b9426e875881870c5c03f8231033e36449058e8301860c3c7128d8904a211045fd8595284e02bcc3e8d2e84a31cc439991fc8187482c6268a531b2235a48208755046232343b2828f13ea1b9c420855f2e16030c6c494ad099a0d7490a40c388121004936872904a219341898077022a374406184bb1949067e18b807f04621dfc3718a57189e0a840cf8d8719960a449fc88431082211c64893b311ea) (q (ReplayFast.packedGroup 6 0x131a1dec4fb00aa1a74c3a80e506f607bcc5397f7106e13f41ae86ab078211e41de86db06625fc412c80330d1a08ec112487d8b2200fa417c7331e3907c60f89105007d07c601f8905041607c448889a530b609643958ffa83e324141bb936512d202bc01f8905105e0ddc98f803f10fa25ccb0881f0938b22a49de89e6935325f44bdd0c1069a1b824b9c20f007e1dd430e90f31b0e419488e899492d3560401f4911823e045c12c985b1349241601f859103d923ce399909e91df337466d8785199520be353882e91d7610403f48dd91d6237462c48eb8f061e1462e48dd8f02316a46bc46129c523162da85ad0c7122d639b807e916722cc0c08193205d22ce786817d1e6522c61338265236922a681e82d905ae434a453c6f32b4522863138254871f09941c7489f9ef2065483d48779f62412c8724875a0d23dbc0ca91f290e7063c0c58ef490e314646e8486bac22364a433c6532845215e43388571e8521a696180bf2869219e0bb818d1e65217680d905d05be41aa1e4c3c920ed215e0c0910e83e3164493e932b1caa07c2417c72730b65f0c51d482985ae436a3cfc72b0f3d209e12680869037052c18f40719c2637d47268e532b9e01c23cbc33106b91e3e33b90b48dcf1b9c81f47898da613f215acf7f056a44e239fd1f320ea05f489846ef9f0e063c8c24683a2a23cf47ce8e1c87bf0f7c341925907b6492a1cbc04d008e0e5c8028fe52006297c80446ed8dda3c5c0ba90368ddb061c0b98f3a8dcf1b9c785817520591b9e0c381731e610f7e1ee83de8c3b187437788a88d8704f49cc460fa2f2183c89b40b1932a02c234ec72b252d1a66181903c87bf0f5c1ef924e8d070f641f0924c86b30f74249932306b1121e24391788cbb01240238fb48cab45d4899817320f5193e89b8f7d02f641fa318cf6702ea450c89382df216118967af90ba8c2f58ec728460f82ea3df2303cf7b226a05d48bb42b385664164156906a8bfb44d483e817b1ef5172e0c08f4c890f41fc0c38f7c88ef145c38e865d02ce2712224d1c1210111068ee921705063fda214cfd522ea0a0c8ae43c9a2e2061c7bb4397809a011c7f7435987ba143a16ed07f056246fa15cd1f3225205fc83442b7a45e135487842b582f64202154c5b10b864822118c54b0a9232ca01fd873007d030e84e91a3030e3e6201fd8590a5a030c01f8c830f02321201fc0c30bfa14b41188c9f18f6272c154955318de1b8401f8c9707521a442019389284e1554b82815708ee306c1b384492306064491d403f8e36192c458803f27d61b5c52642a98bfa030c118852d18f631d464f86a10ac61b845e2879710ce21cca0894931722325a118c52d0f0217f429680c3056a1b8429682312aa63dcc2a586f3271215540b28de105520f2464c835d2f9d0ad62fe852d01861b842968781056a14b463b854b178e1a643cb8867265221cc478941113223264649864b056d0ad629682318f0231f2061c52d0186209406185fd0a5a08c415a83970a5a1e0caa98d5d0a5a34f4606834d0f2e1a2c050887110363164135827c856f1a3437e8b0b0c1e513cadb851a856b08c406185fd0a5a358415a82b905ba35042a482b685bb368415c8733056a345429690c105ba367c31b87f31b310b76414985f1b310ade6d087331a2a0a3c7b985610a0a1b9c24890c104da1e5c43588672652209c95188a1056e0cac0b985ca85730ad468a852d057215246a087f31b320b4c86042b9856a3dcc6d08d611a2a0a3c296850505720b746a0869108060d7486083591b3e0ea42aa842924410d6632382d31b310b7668a8f731ac215849298d9f0c8e36642f6868318ba0fec24887550d4a09bc3c7961b10ce227c94e81750b950ae67b982b906ba155491a42b99b4214146b085a31a8212441ae922b2d4248c215ac52d1ac236840b586992182183415c86350e660b746d0879710d621c4413881b056a3374be382692f490ad6373828d0c0e0ad46cc82272e7d0ae62968d6105720b769c48d408573430492987971b3e21ac42b94b71b321a3432382330c1d08c629687810bfa14b406182dd046214b43c28c5b0f0a344c14783510a9609bc15c93890fe6055c6cb980b2512264215cc3511a7e20bcc59815705710b762fe852d018608c43c286eb0a9605ac86087ab057323c49948c0f27121e5c69f42318f0a357a061c5fd0a5a168c22080c305720b748d58cf906b2477c1188c4486b333e451e871b0caa2fcc6b78c4506ce5d3216ec8b501850ae62fe852d0882030c3c085630e1e0b741ac828f068608c415484872712055c3189389134e0ae431244878a5a158c38782310f021bcc61c856318aa504492988790c6a23fc9f586250eb10ae64de82b886b314b450282a9084e1bcc1ac8ce5271226f4617898d0572329a1acc5632822494c43c863511fe4fac3ac93b9194d0b762fe852d0882030c3c085630e1e33c41188c3e85731c7c16e40c38bfa14b40618d7d0a9635342208cfb1ee60d646bb85ef090e558c15c44878dd6349c67f8c4686b3152c51f871b0caa0ae66b8873f17e9030e2208f730bfa14b40618d151ac20a3c1ac8d9f0de6121c9c485552ac6055c6cc86ed18ba602c15c8c10890f3504a08887510d21e5c608435994fa345439786170e364fdc32587bf0caa08dca278d9906ba304411591bd238a) (ReplayFast.packedGroup 6 0xd461a88353166121d617995b304a9199e1ca88d88463214c118866718451e7ead9879e90e701049d290c880830ddc020485390e615242a58b848fab5afc47987830f0a2eba209c5bd00fe104c9db466786e20dac3338cb48ea70dc41b588ee8ddf569c8d344138d461d4c346877f1a5e2fec6468d8308265dca2c7d249248a1cdc8ff40c38dde4902020c5390a6a030cad592c72c220b741988357007e50fcad388d5234e01fc0b687d50cbe1decbb286a9250e1b4c12c97f109821a3435d838700820a842c7885310e72dfc2a68b9c90a701fc32d836b23aa1eb43988ff28b1f3efc5ce8b5b1676214c5cb42a184a20a82020d1a70b1e01047dc8cad0a9a33223eac03f05ba0d5c29a83310a724b1cad388d5287e5844ad591a702da01fc3ea887510e63efcb5f4875ad7e3efc3a587ad1f12063c8c347d586ae14d4a1f83310a72569c8d3816d0b1e21d4bf886a70d561ad42d087d50f3e4edc1b8836d16cd21d635d87d510e74edc1b892948fab1f54903458fa47e1cd48fd416d986a31345a6854d1f7d030e29a82dd018621cc46a40c38a6a14e416e803f0186197c3bd97650b1e1aa4943952121065fc446996a1287e112c34686bb0e063e54434845904763c74399807f015a2e2c2de81f92099030e29a82dd02da00fc4398f95287e030a24bc3d1075a514c24b40c3919e0b741ab803f10d222a414183730e061eb44b496bf06e221d49db967b018525a637085bd0b923da4adb904c90eb3efc1b885bd276d21ce29c83312b4d21a6781887320a121165118a411ec242f2224c44922d1181e7828dd688930b6c8af4429814a3aa216ec8751bb200fc16e933310ea22cc482861d0c2e1a0c224860f2c224e2425e837b029650dc18f9511286a00b40139561108a1cac06288a910d2168424d84290c0e11544c248b18c9e1cd48fb4875920a0b74963987506f5197635a86bb2e81193e399873123e1172e3079405077a3c142e185ca8bfb032c24d444989664e0c3414435a0023ad48c642dd85ba22cc21a837906ee0b7401f859908925dd42c9865f0c3a1b4c4fc85fc889361cc21a837906ee0b740f8803f042604ac2cc896526c218744b4902b0bfa193c87989bf085e1afcad38fcb11521cd44fb88711f5238544bd865d11e60b541f088b128350b76a0f8535086a0ddc01f90d90b320de49ed861d046621d444f89dd13ee1b8416e85b9089110d621a882f116610d4a0f882f887e14d4864443586ba31841ae8dd9007e0d7429c853521b220bc3548434905f14d41b98703119e00fc86c853906ba293421a89950d6a20ba526c535007e0d7486c853906e610d4c0186a70da61b5cabe443198ae10c42a04a4b82b6444485581ab1f8d29060d681a72155288e8ba90e9034644ca434d437004258449c585a10e5621a2422c725108927e69c492b5098d27de454807f30463a0c808489f913e485a4f2c7310e6a480a2fec1f10c9e1eb42fe49ddaa42197a21ac68f149610d24ebcff521d206dc89949c58f5a1cd47fc88f300fd26fe6ff8e388f5b1cd43d6497b9f4a3bf40bd8fc692e72d947878183206125a69b097112712519246ac6912fc1112e22588d5208e06547a54905b0e60d72479cbab0f022eb2462c1f91cd122ce9c480ae810b039404248a78c6245b2307c60f1cfa06340bb8f3a90fb5df4126486b90d63d545d3450b96e62cec5bf850b16cd0ffebf683ff23a24592422c84505f921ae7358b82904f396c72081751b8518e636984c68a031c8c4eb980485730ae439a88f2894b048c093802d01d655f20f8c8b31f05058e0139437104d00fe01f887d023e07c40a7cd930c761ecc1f48072823f058c0f8814f10fa00fc08f84a482cf39b40b38032894b058c0f8814f063d047e08f872b1d1d058e252803f0a2e058a252c1f102c600fc0a988d313fa4c2224fcd890efe362a0b1c03f10fa058c2f4850103e20c746c98051093e129443592c70c7200fc31d85008c7359b41e287b28a03229c435816310fa07c496381df007e17a427d847330f1058e435803f10fa058c0ef8d9303e200fc43e850110d64b1c0b1837330121dd43648639062e21c231cc1df0f124adc9dd863882c707c41b98162890f423c0c3918a82c721ac01f81f110fa140496388a730121dd4364832f02c61dbcc398f73090e16b46c348a783e200fcc04897310fa07ba435c905009e00fc43e81f1114e21ac18e863b272259b2453c87d03e200fc4bd81ea8a0325a4b5888c5114e25a4b58803f118a21f40f8850112f7047c4b9c117063d25a6a0f890492230d8c6da48c590fa07c4b0892c703d522a646e8f1f00fd21c639f8d8688ef5b5ca1b416382c611dcb36473f932a1e0c3c2928c857341cc3989078832f44ac835817d23dd061639f82b9030a065c81746ed915240f487482db23b51a764628f3e8d3312ec29b844c8c7313ec0878a408a031e24ad144798dda18e21dec5c90b8e3e4c0ba8b7883e307c41de81d306f621f4a2a847889fb428c2e485b1231511e60b5835c877b61cc1de43c1979e2f645dc87a7180d0ef60f8803f077a56ac1e0805507ce21c403b43c183e20ef4ad5887d007e1dd4289911d10e214542808edd00ee2694395905b00460ddc11983c112f61b844e28bf68783144c4be8af3137e1a644ed43bd90fa07c401f83bd1ba213ec02a87891da6)))) (q (q (ReplayFast.packedGroup 6 0x16f41de448b89d216f42e085490a96122c69944e99eb213a48b78c6b218913a679685c92cf2481a1dec0c30b924622150c11d00820d543c382bf058602341ad87010a6a14e4150877312b24b0434895a714f603940b890d9010a197412d83bd09d212dc37744e989d22cdc1ff892b0b923ee2274cfbf03f216f449c43bd80fe05b428583bd086b0dac1b28ca0877b3efc3a5873308690a861de808d2e6e0a842d043bd877a0a86020835504861c0408e82bf0dbe13a407281710a7214d404282c3011a1974377807f0c0a0a821dec5a100820d5408e80e502e2007c29c90d90a6a1e1c046870113d21a34ad3958d021e3e5c260411d823a0ef423cc555015d104e83184c6877b0474a0f9382823b04742cb83730826304c1de811d011a01041aa835b0b2201ac2408f1511521cfc2e482971c4a0b3cbdf86e705e60a0c0f2882a882714d41dec11d008211440f0859706e60d6c467835510e207f614b82f32e261ca4bdf82ce823b010408e8535011a0d6c0fe83732eca4a1c60984370902096478a86e70f5a0b5c23c83ff1172164c2fe41fd80820d54479811d919e114402083550a724364046835b06e6231432f86a90db619f4167868d0469046638086db052e551a046c66f0cea432c08e804106aa0d6c38084f106e614d404682bf058e12cc36f804112d260cc33a870105561654b3281e7028213d46f484bb00ee14bc03583cd05aa4ae408a8113023223741418fc51fa605d477d4115877a363408a841303fa23bcb3c43bd9fd239d4bae83bc88270c1435f841291df04ec973813f22c60a0c46e441384be098c1de914e83fb07f486088dd013a3bdc1418f40860b099c12f8263236504566c684131a8a04fc025825f060a59e441a8ef303fa213c35f975d2302460c6b687ee811b304c020808d059e1b6c14b865f10e10236c1980410e02086cc49808d03ce229c08a88d18b2e21c2453c6750cde01dc32986c107d64a4a42bc8ef0f021e0c66c44f1823a165c33d84f10a81205633a866f029a4b8c40a479fa5c61f72278c0410f3e0afc161811d0cf619d433783550e025d040f085910b2a01ac36f8c2905e61cb442b91a70d7e18bc27888d090af05348038cbf0c5d1e7e08e86750cde01041aa835b08a25d040f088cf06e630a41798870823b19d433790cb0cea19bc020835506b6215c3cf82c314f625844b788e731124a1c24d86d109660ffc1df8113114e04742e38b731732580c5a646d18da20efc1ff496f8cea19bc92e479f90ae19d4337804106aa0d6c3cf853518260dcc47384370eee1b6c3928723059e25a4c4986e7004e0b5c094849b07fd2556c49916b04e91e7e33a866f0f3e114242bc6750cde239c020885712aa0d6c53d853509361f524b4d889043e389412a495580820d5442b88f38a6a0d6c60988c58faa22a44fb836506e2345444fc7851a25215e9c086750cde01041aa879fae82436413a47738c6254343b992c88d8732fc8d3463197a2605a240c5332b4d02561a68b5e8083010404a9388808302bc020442b8db6379204ad41f0083025436e804105ba19e419e4413a30e450c0ba8f88877f0efc16c82d71e42429c0ba90b8877f0ee416d8f6522be05d48924095812a010416e94a706ee00fc16e80950082197c36d833d0cde1204bb287210c1a096ca53833f0e461b4ca3583bf2c223d6c24d83732c2203c402082dd0c1a096c01f83ff270212cc2098113023a229c2e384bb00fe2cec5ad8a4f0e620a344b78b96882712cc02082dd0c1a08ccb08803f082610ac36187ad0e6a171c7dc8b51167e25545d384bb0d7e5d747aa8245212a02748a78d0b22c110ae31890c305b2461a209c07f06062d6a1dfc03f05ba0254020865f0db60cf433784812eca1c84306825b294e1c8c369946b0dce304c2098121117210dc23c82d70e6a0efc03f82830b8e20aa209cc13007e126c1b9843705ae0ffe5b58b670f0a2db21dfcc25184214146114095807e0efc99982dd00820254a9c803f077e08cc9a4825328ce0cdc19c86d70cde4d6424089650b320ffc3ea81f1007e3eac39a89c513521b8486086bf0dda415c11596fd199d0ffe44f81f0877f025402082dd269210fc40d8095008210fc34184b30c1e584416e803f077e1cd403f85cb1f964d0c4d488c50fa90efe42b9862877342fc79281752159047672b90ba82333d8c8ad81752245044e215912a812b0ddc1b982dd06ae104c020860d007e1f5445483b91826044c1b8836b0b42032c4778533023a1cac3cf8db1053e025401982f509e604641c282551c8e5c1a1dcd6110966126c7088fcb09023ae435d87ad0b8601fc39890b722e5044e16e8357115200fc3ea804118260dc41b588ef265e044c3378480822700fc1ab87d5093622a46098371086e1834119932f053e19bc139811304aa1b9c17a82830e5620ac1ff81f9034e49c47838c8e822701441dc8077028e044c23c83bf0f5a1afc78a441380821144b08803f0faa126c85980cb1f9622a424097a908263ae244fd38900fe49bc39a877f199649c47b3487588ea032a439c7811ab908c6b108daf1ca2064c6fa4041808214d411898750029199eaee8ac88463576424c40418a6a00fc4399875008250fc1bc89650b32084c03689dd05ba56c401f887504a64f6cc3a88a91352110444f84c30dda08c49b186670669) (q (ReplayFast.packedGroup 6 0x17e44fd8b7529e62e1c6f68e5f1c1a3b946f181730b9239145c48a8d099d03f60b1800700020e1c33b866b0a6603f430b806b0a6212cc22683df30f626f49028dc10a96288230bc1630e864472298c1630a6605341fa8001070e12cc8d0853081fb058c3a1911d02c614cc07e80070db219c425983df106e12243bb85a08c1f12ccaec40fd8bfa058c00083870cee12cc07e91a12b8e15022fec1630cee584c2598540877b0ef401f45338a66199c2f4c5351b5114ce0b180150a5615540b183f50a63589c03b43ff8db236ea0b1c3ff0db21b543a4824d02c60c6c963450b9c9239446d78d9d1cc1058e36c86d502c61d22051c4d50145058e0b183730885058e338866b0636058c05443ff800e1b6436a8749290600fca3340078a4a001c20986d90daa1d249c6814b2d4a520c080400787fe1b5436c800689eb04fc09e8e4c89e319dc2fd85f902de2732267c1ab1c550ffe1ff85e88903396c0998e1288cb012c0248e16882700041c3874e87ff1b6436a83ff082617343a4824d2906133a21acdf12c5a38bc0be8df487ff0ffc21a83df0b9a110c36c86d51111110eb1d86171b5e060471743df87be36bc72e81831c5d10d629a84128863168c2c2852c8827149424c43ff8db21b7436a85d10baa33321dcc43101860ffc0f281e1011a010420983b909ea52e415d837a8773030c020808d07fe07840f2841302820144380918f0232541c1dc80ae88271c047e894af06f602bc05481450886009c209812488630ffc2c8808d01860ffc0f0843f00821c048c7950706f50ffe04680c307fe02bc04680410e02030c0908a7b296622e4ad183ff87fe29ec21f43ff8a6a29ec86443b985964b6c07f80a910ce00a411a40c3877222cc06143b9a83e030a12ac2f30e5209520b6cfa103263bda061c08d00821c049ac83ff0da2030c35493b5250e09640b6868317f212cc30783b90b96171c35e86bf2eba10c4473849b0aaa21ac282878517250ee604693b50d0601ac8858845169a1554285416d8a6a01041ff808d01860dec162814b276a1aa40b683b9086a1b0c3604435811a0dec95f8041058a052c368928704b24ed438086bf0fba5d74b7e84c107d601dc2cb90d7086a0cb4232895112a618dc4ab44659f7e16e432d4435a54214cc7df8a2d169d0ee635e86bb0d1a3c4c8d384f121ad05b61ff808d01860dec95f80e500820b140a586d1250e096432f86db276a1aa4380935900d60ee497795b10cde10d436086b9197e05b426093911466253c4ed8a4706d6330221ac6bf0fba435cb7e84c109160fac97043b98c62442c348816d0882142c21a84808187010404686d107fe1c049ac80c317f21b9c43883b924fa16442fe87d487730ee434184b30c1e11942e5865d104a171c97084d507ca460a232c06b221621143ea443183ce165404740c38a6a4afc21883ff00820234368870126b21b9c15d88a90a621f5406191a70b221192061c08d00821c04971852d2372030c40a92ee8dcf02341bd46d1861e1b42232c52d08ca046a368d32714de5c4c179872914a110c629a84308d3323ac32ec65d0f0a1e0453c465d94fa1e0c53a443187fe02341bd8041061e0aecbaa86bf0e024d64454853108621f52299d2a1088114c67df8753090113c62e485bd096e45647a891911b3a45ea274c30f14dd122e03f8a430c6e291a240c32d244a3de2218c08d00821c043cf84c10b22165425f944f02361cb4029851a87ff20bc046c37701190fde037837e87bf4284721818f1b59091e7258e130006000401d96050f462044bc28b9a817f02fc72681311c2502fe097813b1c3102361238591011a0dcc02080bf0dba58049ca8cc7059d02fe04686d907be091c338866b017e1b04bbe93e709fd02fe04683df048e00041c38677017e0fc41fb8535283e599a1fbc823086212cc6d443df8b1a091e04683730dba01041239601272a463c1674247811a1b6432f82470b4201ac1b9804106aa0d6c36e9713272a0b3c1ef81e71046550c25988270b8e21c472943df8db21b742fd85f900821c044ef853523723332123c595011a0dcc02082472f021b741ded395059d091e04686d90cbe0814020835506b619c436e866b2e260dcc9ca88c9059e02bc12386c12efa57bc93d807e848f582c35f824708ea1f7492b8ec52bf6312c8a642a1981e028469f408d86ee0232112d45f0989047639292ea822b1aac473408d811a0a849c4408d8542010408e82c7057e0b0c046835506b61c0405783bd044a12cc29986df0b2e16442ca80ff0976569c0358dcd3066010423d807707be0fdc08a918f0e5a18a41df8856822b0aac16a8e252ce2079c1788114844b01041ad8355011a047416182bf058e0a8405783bd00821c04c1985910b2a15043368673011e1b7c0f380e3231e2fbc1788224877b010453d83bd096614cc240928712c2164cad382590196126c1ff83bf1b9a142c5a6448189021f544628e111d721eb4089447b8d6a33da1deca7b00820ef494389610b26150420780c70936096436843bd8faa126c065847b0a810a861508597023a02341de941f0916120434886988917507c29c95a711a90ef6020835b054204741aa8787058e0b0c04694f90a6a07840208701055614e42c895a700d63bcc37784b7029a14c47cb8d8d0dea32fc1e68ec509160b54061c8710186) (ReplayFast.packedGroup 6 0x27c1f2820c80330ddc1b9816301fa00142a780070db219c43be95fb040a01fcb008153132a0064625416381fa01c4002854f000e19ac36a86bf06fe0fa40b18761041a587c118c7992665083636c84f90ce21df4102800700fe01acbc08d090efe35a20b1c6770d7e0014338800706fe0fa424186d901fa13e43be82050a9e0ddc1b9961f00fe01ac5c3850a81fb12cc038c071000a153c36a824d0f321662038c66b0daa01c43b080fc82a7594472940fd867601c42a780050462058c00386d90ce21b743be94d9049a08a49ca92db2c9e14ca038d3950dba0dcc167854f000a0cec0b186d90ce219ac07e877d06ae1b04b0093411d020d6c0a981a1049a26240a3800308ca07bc03885e9041a495a1adc6710db21df4246820481fb03f4278835c8677058c338866b18ae1b020b1c00710f9054e102800715022a0c7638ec90ad602fe003960e816300144f6409f800217d424084130b8e3bb46e18d9d1ce5001633586d5017e1d840b195f90a9e001c020809f1c760de4af3960b017e001436c86710cf21b740a9964f0e0e4ccc25998752bfa068419a8777221202c20b1c09f06f202fc36e853082a7001c1ad409f817e19ac36a876107fe054c04f84f502c6153c2598005086a4e5419d443587fe00140a9809f000e058c2a784b3017e1b6433885f72c4a315c2408777040a39949a0807f164a171ca6f43ff82a602fc62b82478a6a110a0b1c0bf0cd61b543b0854f017e058c00386dd048e4b6c9ca964f06b72b1456687851595091e0a982290499058e00386dd0bea17ec020823505a102fe1bb93950a9e001c0468005000200ec1c385f5017e0dcc0a984b3013e058c27a82468677058c003800100760e1c2fa8247abf601fc58f8907017a171c7768d0b1ce502fe29a80be84530fc44e440bf800a054c04f925709ea315c9ca854f000e0234000803b0db20dcc9a08e81049a26240958147000626d405f84750bf2032a0a9d4d9000b153c00386d90cf21b74bbe86bf06fe01d4002822906f24d8471d976729e24d0419a82f507fe08149ca806b05960104459878302a508a6003866b0daa00143b086bf2efa153c33c86dd2bde14d419d8479088610d2002c0070d7e17d4bbe854f00020e1c0468377272a57bc58a800518c215745518aef298e08ac1ad8ac4800b153c00383772efa023435f85f52bde0dcc0b1807f162a0cfc31a8545000214d458d8681132223c49f188192efe2a8c11485fd04fa025c00282470e6a3a5a2fec26b156d14ce3708ac48a173bac39a8e9c891b374c3b7883e891319ac33880072efa1b0220ac77f0409091e00088271dc200146e141539cfe001c57a8995116d03f69ca86dd06e60b3c2464007882a03f400385df048d001e2858001070e46840a9804f082a122400f80070a4a4334491891f123a12446e08ee286030d24180450b81fa10542ed8246882b054c140805500a203f400389211a12091c2e88498848f054c00386d90ce2248cc3987770a1624c20a9c24701fa054c0a886d90daa1052285c7810409091e0a980fd0db21b54285801b0e8d054e07e86d90daa1d1432b8a06817f495c0a980bf1c9a091c724415382a6099c1308e7882a73a7c12f8e8a81fb14cc0a986dd01fa14c69ca82ca81fb03f40368021020257e40a980fd0a66001c3da40fd81fa14ac36c86d502a61d1c07e83f500ed054e07e815305fe14cc00386d90cf21b742fb86d50a5214c420a8315066a27bc48b890d2c0624a22f4c001007617a49c2453386e61b6436a85330e8d17e60d093848bd304d409d8dfa8acf269c53687a713cd14ce36c86710eee03f4299820530e60fd4003852b236201da299c52501f914c607e850b8e86536207ec0fd2ef513d69a08eac899f54cc3eb448d8cf21b7488a425d86364e7207ec25d01f9120600085f50a1510d600083870cee19ac2268aef22165e2207ec24d01fa57bc36c86d50296001c49192cc8827171c758412789e6049a07ec0fd04bb1b6436a86bf0e8903f636c86d50e92104c07e85a3063658943978001007617dc2fd9611000610d4a4d825b08ca097472d8e490d8e392a12ec0070e5e000401d8209277e1fe444893c31ce6097474344359d9612020b1c4f51d22396a07ec00107ae0f647704007886a03f400386dd0bea17ec0b1933306f200fc11a82ca82c710d40b180fd02a2001c36e8213250a00fa21ac37701fb058c21a848d0c1e03f436c86d50d7e1a52246c163086a1234259941f0ff643fa246c43501fa1b6424686bf1fb1123621a8163029a03f436c86d50202008420a4435802a10d42678dd31b5203f43389429040a058c00385170cee1b54246806b0f32158c2b3804f0d9a289a246c671285208142fb85f902c6001c28b89fb0cee2e1ca1f848c899f17a421acc5701f90f7e7778ee30b6639721dec001070e039425983de81fb058c36c86d501fa1d1c1de84350636183a21ac3bd0db21b5407e8747063617f21efd1a12b8d0ef61de803f01fa1b6436a8694877b058c28b83bd02c6001c3388b7507be374c5c3942904090f7e1de8163000e19c4a1483df04090ef636c86d501fa1d1c1de853500290ef61b9843481fb058c33b80fd077a12cc29d43bd82c61d0c36e83bd02c619c407e9429040a001c2678dd30a2e2dd45c344cf82c619c407e9429040a001c28b83df8bee))) (q (ReplayFast.packedGroup 6 0x76c21887010636082c30c87470e9a445caac84b727d208d4011913a8c3300fc18d820b2aaa2084acb865717fe192c32889a5004608d4165811f13de185c37693bd0acd185e1a583471305183eaaf8ad68bfb10c401f948b077117ee01f852d052e4e6a0e0c1c116261c2459643c7afce4ea41e3438987124dfa0dec4151c662b42038cb4916de01c45bd409f8e8206f404f45f9998e564496d44238e16530215bc4230eda0ada1fbd7ab07ed17de10687351f65105e5898add160e105c59445f586e60cd2000c0012591045600081148bd300044b740c38002030a08cc00102310ee600083b88bbb0004bf845cf800250d2223c001088d1696000866881130004044458380021cf22c0c0011f9515760008ec08ab7000473b4241800209022a4c00122c914ce00098168a630004824450b8002424a27ac00114f513c600094ba8243000409044e78002541a077c00101dd090e0008242899b000486544bf8002535224cc001310512560009740891b0004962448b800212fa047c001011d12260009736890f0004b5340878002021a242c0012a19120600095a688f70004add447980025512236c0010d651196000954c888700044734435800225aa214c0010cf9109600086de88430004379911d1b26051484c4117822e03fc18c8dd0883b0c644ec441b952a1dfc548437d86fa0eba20ac3631b4d104e33786750d810d461a5835317b102561a8809516810d4601f835087330e6411a43ff800211ea1fbc40d0a8505b60b686c8878b00042c0871d223a18ec09083c509fd0f7e18d874d29060c6c36d8e09059d0ef61aa895e80af1b3c02b43b18d121a1c54f438995862a741a28a9886ff26443ae86eb158d059ead8816686b734441a38c0c85f30a5c17c435793ca0944923433b8c9e22c491840fd81fa2eba166c28d0cc90a06a1b80e7066d093632487590d462d3a123d55d1b3d08c6000814b25e21cf20afc15f20290836106979f036606bc7de420da01e46920b6c16d065d08163b490dc813f1d0404f90a51eba42b20b6c1b5039205b20e0c7050e1e2c3a0b6c16d1fa906f60da90a4836308140d881c1036a07247e141b1840a06c488d81bd1fbd0816102820d22a6444a106c1a903663f22102c1b1231506462b9857115f5058e2438f8c829f38c4576411f8dae266207ecb8d17262d4c5b6898d175102fe0a7911c817b11b424240b1a47a431a052c2d52231011620f8044813f06a47c040718342307a01cc0391a15015e389888a808b035c2d240199e123f4200acdb113c1001e06c8fba800b0f4c1d8400384c6359a000c005013e0064000867700ad00060038001070e17d42fb85fb002a014c02a83f700065e147308a5b046a5612001c015000e17d42fb80710006249449686371251000e00a8053000e0fdc0008005013e12648dc84cb008a01c42fb85f509160294212841100a2000c07e8055032207ec0468428814b0154029801f000217dc0b180ab0a9210846d98dbf0c3224a2038c01500a2000c00383f700aa014c0008e2d1dbe04bc0388411084a0292038c015000e027c00284992372132c02280fd0abe0fdc00f80010156372c10284211239011600383f700aa495c028800300a601140028001007638a47448edb1de204bc130837d0c3217743ca401580e200140008387002a00648d083f1029a01da00ac005002901c6002809f017a01c400380010cee02bc05f8daf084202c40cc811f1ca102fe05e8071015e170405f4205800e06440c78db9011a371a05fc09f000a001c0008677041a02fc21081911b72047e046853a80e302f404f80711cc200144e08001015e372c21085c115dd01c60038019000a005404f80710fba4a04c124071803202f404f8071023e3982038c005000201c44e08ee7083616fc57740bd803200140008387002a053405e8989234102f60028019002a05344c48005003200540028ee300e23bc472e809f000e00042fa85f704620f7caf88edb017a124420e8dc5077a5ac41028e0f16022c0c31b8afe817b00041be80051dc63bc41ed80bd0712213c428887f0f62125422a84591bd65d4cb588e4309ce3712118c0051dc63bc4000820d083a02bc6e2420d800e01fc2fa85f71a5218dc6954205800a001c04687fa816334d40038af4813f027c00c85d30cee001429d409f800e027c0584163800e17d42fb8a1d143218dc50a40b1803202c41f884cc823f01c400c40b189120062038c0072ef9006624c8005800e1b6433c86dd0bea17ec002806f009e007c029806d00e200642ed84b32a3a354cbb382350152084c2c189b9067a0b3404682d10081006600c816300e2001403680070cd602c410994ab023d058e00c8007000a1b6433887770d3101c62ab8005003201c407ec00707ee015402980510db217d42fb8d532372342451c8a33146a28dc31b96572f0901c600c8163000a007c038963501f9058e00280071262054e4968785124503f600c8007011a091a058c281000e0fdc02a80510bea17dc490892d124a24a431b8a44813f0fdca6c40198ab6001c002805500a21b6433880191aa601c42ec8d090efa28e420a8a3c80e300140378007102d0066003800500de173c40b400580e200142a786d5046200640b180fd00e200142a780070162054cafd807f272a027a0a9c66b0daa1d84a6c962525c2) (q (ReplayFast.packedGroup 6 0x45463c8573039a306208ac1152849073664e8acb007e2d740e6854f039e055c9c0932f18c62f0c1358668839f2b2c01f8b5d01721a8c1b881cf270255fc9978c8103a2318a0e7d34319361154565803f285607cc5ae80b906e23ff42a6818b18e65c84ad58c00839b2b2c01f8b5d0172115464e8371039e055ca1581cd0e1e32042bc8ffe839f32743518acb007e2d741b8854f270255fc9978c8118c60a5408489010fe2073a278c4fb0f12619426044ef840a01c223cc37709350d3689590e1036e3fb213fc5dd0a6509e623c84ef28dd0936bb689908457085c5cf8a8b049a09e41158b7284f31aa4a0a935b06aa0102126c217173e5d945b38a8b16760d34354894f04562dcca0a935b0cfe4ed4a3a8041077262249b089e30dd908ae10b8b9f2eca2d9c5458b3b069a4a1c34942178ed2085c3ea824d26862dca10bd873173a2a2c11586eb0de62d343518b3b045609345b9876908422e3c387827911d223dc2788b6706da085c3b8427995160d4c4c8947f172e2d6c32893e906365c7c25b874c842f2d9c2108b3b169a09ac545885f284e1abc5bf80a104f2557c10b8b9704fe2d6c1aa82991da109e69fb9373173108ae2af8b3b15160d341158b97042e5d841138b67169a1c44135836d0d461dc447f881924ea558c5bf422b95162cec1a69873049a2dcc3b4870b11e24f8c40c822b16b60d5414c831b0596193c5a68227091209ac93a8b7e84572a2c1a6822b296e18d431d848916fe028413c424d96762a2c1a398730e0e09342988b970e1623a495198310c2a2d9a244c4890b41185630a824116b51c2e5ce8769151626442a288530de64e2424485a10e3a145c32c911d090a5224a1b4531849a157c3838a8b16760d1c13683210ed2085c389822716ce1814bb18843108e206448192750eb22dfca108b98849b1c1c59d9873173a1a24545834704da0c843b4853116ce1814bb18843108e206464888f512061bcc3758991172e5f749c98b99169a2e3c126869b0e291baea1388528a631c1c38f86eb0e261c2ca508caf0a62520a389d7610e0d1c2e38392dd2a311bae38386eb2ec208ea375cb5b064261cc1ae870716762e74545834704da085c5cb822b23861c2c5bf86eb051e1dbc8b3854526d51c2e3b58f188e0f61cc3b487d4869b0d341a98b5b30d22e7237ac06b151511b6074946085830b04245442f87e610bc23646efa86e1b9e01682328dbf05e4b5e42778da61302004c27700111b7673880f48db3232cb604621aa82538a23ec62108fa548a36ac12f29c91b3603e81831d7d1b1e1f989a48d8710f4a7c451d88de513a1e2c6bf0bd5058628e83c50e9a1c740b0831d0a9e276450943c5942e1c7428e85590de62f5c361810f078a1eca361c6f30e3a147411884c6878b16141e245598ab212a4361873b28661b1c55646cb8d221aac26646c7922a5f8a361c5252fc615643798bd70462568a359cadb165e2c44582898d164d1a5618a805100a63f3a2acc695155a12a44658559089f2454227469589521564a0c415d86460572349cb4d0f4e2e62343c5c9218515d62e085748cfb1c8431943898c3a0e2233cc785182d0d161a28349176111e623c92f48cef1e1461545e38a9e178a2cec6e30a9a1eaa2a4c051248514862ce806a893b0dac71f4489893a122434884032b4a14842a498950b1a4742338c913129d19ae14584248ccf191c43695b72df9196e32d82852ae63492142c2851a4e196c22fc57d26b50a1632d82850efe1ffc69142858cce2df465587110cb628345ef8c3304d619a468b84a3050a53343bf855f1a4626c44e142858cce2df46558bdf04d61a8c1b788ff25fa0a1411e824508be3482334c36f25f6521a22fd3f708bd199e32d85a30a59196e68f98731a4a196cc398d251a3e1e144108d228cbb04a407585f88cb71e04693464f8e3a10d2324c36506e22bb22fec26f0e26091468745058b2e2b042828ab70f0217f22cbd76530b24ed42828ab70b2e2af43c285fdb0e62afa2cbc59724ee2abc53f8ab130e62afca3c8a968b2f2ad45578a7f0b2e2aec38c81090e2e141455b8565110e17f428184e30752498c55945fd94fe2abc0848ab105221c5c713882d05c60bfc3798a0e8b2f1bcc9fb944b258114162828a7f0b2e2ad42fe857d2a2e2abc0849351157633843698d2d0a9e4ab4365935f156615bc48c45fd9562243c56085fd155e024c55e8aad11ca18662a794188bfb2b04aba87ff1571165e2a797b5158255d42bc890f0a761a4c55c45058a0a54f45604505aaea2ae40cf857f041e2ac45578093255e2af226bc54f0bc90b9631a82e4860f04c4b7c830686b734443c18d148543186401f85fd08620d6cc34837909ae185c15085912371135e2fe835b06f200fcc3481d728fa27bc502896d06a60a821adc5fd06f219242fe80af0c3200fc0eb947d03b610c4c3484d70da20d6c468864e86b70d44218910b0e6a1e142828f3b1f120d6c7934505830223448a1435b86460b64653435186a20d6a26bc649054317f40ed803f30d21b442fe80af0c3200fc0eb947d03b610c42af85910b2e01ac8608871104a215c46e8f7921d248548f784d70a0a0b6c13588f90541193e7b88181225519262fe8379003600fc38085fd14760fb49498a1f09660fc446597048c6330943c28c268c3300fc2fe81d728fa) (ReplayFast.packedGroup 6 0x1a4425485512b165f82101c5a3040610c4234852c84070b74027815300da01bc4ae8023144a1534028854f1f7d07a616e806d009e0144037983303d2126c4ae41e9809e01440f498330406126c18843438efe2872188c02300aa250c115877f12ae1efc0b089530c2225344a5898d12750bf63c080228407008cc1982dd00da013c028806f093647220f4c153009e0144101803f03d20be421880c28407080c16e802300da013c028806f09360c42101c20300a24e9a101c61505ba008c0368055009e01bc17e833f0a3e25744a98947063e1c3417c893f0d2a24ec28b89f50f02080c049855f24e50bf616e802305fa0c7c1a18a010efe28221a1c153009e01441a58a4a863f0b74011806d00de0c462c4895c85fb054c036802100de0be4080958b087d0b76410845f26b6054c0368051018609d6c2c8212812701ac115402381264d0c04989a700a6014416e80230d5a5d9432f854913ce1c8c51e8275093a256a13ad35b02a6014401f8bf90b16075c061402382a6024c13a82dd14ea29f43828093134e1a8c4c1805500a6008c028895b06e20c7c30a829f05fa36c453686d30e560c3c51e89cb04660a5447f93e319225ecc53196fd0c6a186c34c8311094624f42fa431f94fa024c4d3895b06e20b7453a87050d46260c02a805300460c7c28d8585209e626c31a8a63046a28f436d86e5052a23fc47e93e3115652dcbdd89cb070e0d54165869905fe1ce4281854f04ed0c7e4f3895b1306054c00f80a9134e01b4029804f00a229b42a4831e85bb260c0a9801f0152013c04989a700da015402980510f7e20844638a6d14fa279c2a482dd12b60c7e4708a2f1fc628840508ef91e4206ac0e28f411ed615ec10942dd82a609d6683803e8127054c02a809330e61efc50289a71306185c16e82f90acd024e13a898304ea269c16e831f30b229f4049830f1b610c7e4d38153003e28141a3826f0042013c0b8895b02b60d9434b884310320c7c5108fe3145e02e47e4431faf4a054a16ec153003e28141a3802106ba00fc0b8895b02b60d94899427582a601b4010801f0046013c3479869020200fc0b880a904ea0c7cbb28615068610dc4a38993141211e44f885730172207cab982dc88f31aac2048428886f054c01f8347086e268c4c5893b1356267c14787050f061a6cc0d899b2556265c2af84a323b110de0a9803f086e273c49f80ad0d461c149558df30ae626ec93e89b6886f054c1a3803f051e10dc53c895714d21a8c3868df3303628e493e8a2a886f054c1a3803f00da01bc23c895d086e1e0c115447982a600fc036804f00a255cc10980c30b5110de38289f50abe154a1a1c153007e013c4b1893712da25fc4b3898706860a3c38289f5303615ac4b8942512e90c7e2ee986900da0c7c0a98021003e00fc0b881010046013c02882330bc20d1c21b898f128626bc1b2847917ed10de0a99869003e02a4036831f004200fc0b881010d1e10dc9818212886f054c0298051077e10da2f0c06d063e054c010801f007e05c40278051128e264c4e98a0113660dac181834c8bbb61cc4c145898efe255a049c9e7140a024c53a4311862228ba17cc71f05f1161602a80530c8e146a2a4c9a714da09144f3451380aa013c50d44f9809e01441e1890b11bd0be6029805105f1135e1d4849124a1119e02a8053009e28244d589eb14ce28c41af8fe723c211648f14311875229b217cc31105f1054e0a998731261067e248900c82a7054c49a910708ce083c233819f2f2511a6289854888cf054c49a890908d2245c3ff846688d30154027819f24e6247c0a989350ae6014423487bf02c224a448d892088d3054c2338934833f054c49a805509ae067c0368469124216442bc821288d3054c49a9107033e157c0a98935009e15fc2ea94251212247c23383a90d36156448e83fb09f221ec23480b9121d13e645d89010f36521c31a932d122d067e27c89090bc216142c48921123e18242ee819f1259185602a80531e5118260a9893500aa182426bc4d71251182648b8153126a263448745e19246054c3c0893489f3054c49a91070abe054c49a804f0a3e50942bc8535123e248438784f912521784a66890e8bc30ea40a989350d4223fc43c85dd125a156448e83fb08c6123ca0c45dd82a61dfc49a451f809e014424d44f982a624d402a84d78f7e119e3bf892c82a720849ad857d02a50a96a9084c5098613e4087c6fd021d0a262f085e530ea40ea076c0ed054a05c20e8c6472f59073e354848c839b11540638762822b182421240ad822a326c0569301022a155c64d4115839e07440e68c6d16ba04542be951726a230646318c9504de0d9434f8291048a119c63c80b90cca0a24640881d307e5ffa233d2ad03a104560e880ad022a07442ee957718e615e463c8c9d138e119c64a985b00ee1e8428f84d688cf1a845ae8573039a31b41b485ef0eb2119c47f45dd98f22d740e68c6d193a0da4640986b11fe4bf460c826f050d119ec108bc283a301fc3ab86e130b21aa4bb28b5d18c630649a28c810aca0734636836102121c5c148826f03a2055cc238c790d4a02e433287af08ce325411e8531874a19f20e8c1cd18da09bc1b0829111da4aec05c884118f24ecc93189810e4232520e7c03f1595073656581cd00824d720e6c45f193a2b2c01f8b5d015a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc56c826d0e2e03b4c2c801f0aca0d8498a810910824dc4066823d09e22c94390863303a20e9458f84e30b722642278d76515b209142cb40ed91d24a8ca3c985901d90b7616e84f9161213c458742dd85ba208458944f985ba2c4c5708513104213e45874513b0e62c445708349154113e62cb976515a61aa4982801f06c20a449fc8843108232449d9982b250e2c3216ed87316221dfc587878105ba2c22278c78509b361cc58842a589e2584415242898a9e15e4abf97790511135e6af87851ac1129e3c8963e893b377ca3f44838906135cc348c2e8907120c24e8c2b094e127428284830e5e0104a2a44d78906127433b44a78f0a30ba24ec49d094e15f4618877f0905129eab98c2f09064d6c3bf8c30893b55cc6174483985a120c16ec525050a0b745f34483985a61cc617882118621e046154479a22605f482242f78dae1b4c17b403d80a61a9c255803c88d361cc57b4111825e4eac0884467888603240f2848288370c5438f93f503d20c5438f923c85cb051c10b401fb0e62a4c0768a9505ca007c0768a950efe2a4414292ae803f03b454a801f05cb1e0411542318e3a08c431d401f8abe03b454a854f003e1bcc0b08559050a14943ff8a89150a2f9c3f0934f091e128c2558a8f150e014c1fd86ff05ca251200fc0ed083500769c4816f003a007a118c6f3223a08c432c40eda6b661cc549882115221e142be822a803f007c076444f803e1362225c01f0f41107600f841c82cf007c0b34229803e08a2224c01f114d110600f8e22880f007c2034437803e28ea1d0c01f0ca50e4600f925486eb007c9c5411b803e046a1a9c01f094d0c4e00f83128687007c5f7431f803e465217ec01f20250be600f8bcc85bb007c4724285803e2ab2124c01f11b1085e00f89888407007cb6d401b803e006a0f4c01f1405073600f89fe8397007c0e5419f803e27620afc01f2e89054e00f89d08187007c4e440ab803e22b2053c01f272101de00f89b080df007c4d6406d803e236a02ac01f25c100ce00f803280a7007c03b4051803e22ba027cfb900a216cc027805321b6439c16b90fa80a7014c83391e91db2475a029c2db05be4802028c0511cae1122028c625217d013e0b183c905b220a2010c35500410096410808d26b5008e01185c71e55008e34391008043007c354867f294e0244943935b104202a40108c8b03ae059c1bd839113c5008600f809101521a440108319094e1b041d0824880430a6496d837b2666175c2e89457283e1ae200fc0ab003e1494055854f0156007c2ac806d0042009403786ff04064b6200fc0c3063e013c05580a7003e17442ea805302be008c02a805106e21dfc51c8153248a48ec26a90f882a7008c02980ab014e054c036801f0ba2175c3bf806f0a9a067c50e404f80a607a4011401f80a6030c055802300aa013c93981cd003e07a63bf89a2839b030c18f401f803e07341a1405382be01b406180ab05ba0154027805100de26ac51f895d00a649cc51880b90ade3f04289810914e218544f5405385ba029c0a989ab0156008c029804f0ba207a41bb844106a6261a0f4c0ab014e175c2e8815300da0b74011806f0a9a28940cfd58b11a9057e055857908d202aa061c0ab041e029a055c2dd00461d5c34c806d014e084c055892f0a5902ae0a9806d014e084c01f82dd0046015403780ab03d20d541ba8db10186067c3df942702bd07a601182dd0eae1a640a9806d014e084c01f82dd0046014c02882f9063607a41a986ed277907a616e80230f02261a0cfc2dd00461d5c34c40ab82a601b4053821301560a840eb938882bf12b43c0846681570ddc053c0ab014e151429d8153004602ac053854d0a96100c50892af0509030e02a804f223d029e05580c308d2030c2d180a7033e008c296858901564aba061c0a7033e008c3bf82fd00fe19c404940a78156067c0f4804f00a23fc429b876502be085c4f6804f00a201bc061853d0976155425684f900de12b40a9804f00a228a450581f901423f7c8c980a71dd1085e2b585731451057e29b93108187054c02780510a7a057c0c395a8815707a402780510a6a030ca1284310af2085c21b85591f7e007c0a980ab00aa1efc4a5894d12a625241d48f91014224da21bc431033e008c2c4804f00a23efa1a1c77f1455085e0f480c30a6a14e410b844f050b054c011854d0686067a10bc1530046153401081e9003e030c2bc804f284a14d40368055004a01bc3df8559015628641428a0b07521494379844b0982080e080950f0745030e16e802302a6014406182030a9615341888a111fc624ca101c1e90a6a067c027805104060c447df821686231644035420385fa067e0f482dd0046054c036801f00de080c52b854b062202ac512843712ba07e40cf85351ea202844c3419f85ba080c52b815300da01bc21b895d03f207a41888a250046152c02a804f00a23fc429b8765146212b40cf4437af260b741888a2502a6008c1018a570a9607a402a805100de14d406185910b2a1efc51f8a31095a135c538431185ba100c18881e904063f8c51885552e0628fc0b58a0902a600fc02a805300a214ec06187bf05f226ac53889eb14ce0d7c1d491e086230b747f18a3102a6008c1018a570a9607a4036804f00de25740fc8569135602e47ef85351fb9080e036806f0406) (q (ReplayFast.packedGroup 6 0x331c006822b013a010c06b81af287e0f0a06bd18b038a50fc7eb4043801a331c999809d009200d4397822b017e14e429a81132d2a010c3119169026204848c380d72672098c1b1915481af033c06b8fd72eaa4612090c4b92b5612dc28b842b08ca0b1c6b686131bdd010e0898097006a07dc0fa818f1f7e5d543c392412f220484ad584b708ca0b1c91c80431d9e0e3c8e34121ad2a47fc92283dd248a07d40fb872f25b24ce412f826704c6479c7678df9238d044e04b832d2549027605f90bf031e43e429a822b21f606cca1f8fb6801b0034999809d022642b4006936102b21cbc115903302b6550ca338203031244ac7d5812102ee44fc3de84d5112a32f441d82db0fae4494aaf912082ef08acaa1818902424d8410194670f1e1d3423e84470a81056e04e9033001a02fc79b819306ee44ca089c159059a003604e8159045602fc00684f51826550c14681b0801b02fc115911303ea07dc397809f093642b4aa18f37182600d40c6818f226645140ad8113001a05dc43a84b31d720f74708400d84c6097c890800d224905de02492f902125bfc2598e1082b742b4024872f097a052c25982c309760b847088583227a1bbc8a483d9278644842868892813b0564397822b017e090415e8c13198e06fc24d8177108a0c5485f8f47009200d40c1918905f6188c1b4809d22d212f40a584b30586173c70894370b061bbc38d8133267200b48c6825b259d027611582bd017e090460981bf198e126c18a8f47030646241b4862302b21cbc0bb884505f600d485f804902b604c404e915504c61e94440822b0936160475c80cb08aa11fc49e8493067a02845ea436981ae16048c2409da17e04c47a38035017e304c2598e1106c60da404e800d077e2f2a1b4c62300924ce21b1c25f001a457a17dcf470456126c05f8c130dae1b6c17082bf0256052c43a811308563ae470883dd1b9e224c06b8fe105f50c560d181751e490bee85f82fb22a905de0c081771e8d0b8636d82bf0b9d0af612082bc859b050c3798498857b02fc99982cd1e2205f415e42cd83020af61bb90f2848308ac05f815b2a86090415e93612b16050c0c48121059a2d2c4eb8cf5194205f4084901e859b0ddc15ec22b2a8609040d8849b051b0484b6b81288483331c999849a82b308ac05f8241008202340ac947d0cba0a340ad8cf519420424874817d02ee407c99990be851b02fc120808d22660af4aa18f37031a064c1469112857b02fc120808d0082056432e807f0456126c4518fab28ce1cd41a6428da66640ca120c07f045602fc0df8241051a1d9c0d8428d845606fc05f954318264d840a196a528c1090604f818928ce1664c3f82412a8648a2120c1bb203e05ecaa18f24837f331c999809e831342bc0c481bf03763eda0c4cfc9038a42b20acc0bf02b24ccc1dc4159817e0234020947d0e02376409083b90b324d4c88590f282430a3405f824107721cbc115849b09d62cd426581890caa0b347e68623222604e42878159111e1f14379864f01ee048415e8d48859b08ac05f82cd02e606947d342cd817e08ac0fa81f70482062432a83b90e5e126c2758b3509e6132c8198fc9227e00dc02383d32dfe1bcc3278121057a44ac1319120831311e40bb818920650a3611593b5017e0a2c1468041011a52d2146c22b276a106c145c28b06de0dac627428b98460dc4665424184820de488e4241817e01fc020808d1bb24ed45fc94b52416181405f824121e60d2cc1142418e024d8410195a3015d02fe28280bf162e09049438b1c817f0a2c5718241163a5d9456a86a9017e61cc146934516110a361b0910b0bf90a2e1208b1d2eca2b5405f81a10cbe1b6c3908723162e2c24084828b06aa17e412c93550a090a2e1208b1d0cbe1c8c5848721162e4d6cbb28ad5017e2b1428282cd0b262bf2120c0bf0ed2090205fc22b0dea02fc2908b1d062a1c741468ae30de6145c9f98ad50cd60d8c145428d8dea0c5438e80bf051a121ca41428d84561bd49358ad5051a2b12145c22b017e148458e86f50b362bf4350855f0e221dc447e93b3062a0a2c52e8b16851b0a3411580bf0a422c7438883150dea166c57e86a10abe141420a85310ee223f49d9947305c10c5611580bf0a422c7496885128517192c31d40bf8dea0a2c05f807e85174d6c58e877f0a250906c398b1d1cca01fc0d0842104822b8c584836900fe1c7437994a515e6447431d87e1063a18d458b84991c01090658e857108422b8c1208ad505221522120c6f3163a15c4c39851308422b8c1b483150e3e5d84a4d958327d648f458a8b170c6a169434086e90eb223fc47d93e3097e1804120828b070e4e7426485452945108658e81a108d6157c2b88421161111ae20d8ad50e22068439785050d4614c4a66853d11fe23f4367828b051a3244066864f086a2b14584871b06360d5408484e109ca2c5c12c85f921a20f4c235937a8a93141429ec36f0e2214c4a6688fd27661fac1709473161114c611e824527ee2c5a28fc71b0c964fd228dc5730ade2c4a02bc665021215bc1d480568a2761cc58d44f9832a5c02278d01b055a405a076c2dd2eca1aa407687090dc61e1437a8ad515460d84a3c8109308a0a44136884310824dc42a28c912766033411e82e30e661cd493f8afd0ade1e6c2718531162d03b6bb286a9154e) (ReplayFast.packedGroup 6 0x5140038eaf014e3aec3988640817703047508145000639ec0038eaf05aa17cc2f885ef0bda0f6407c8dfd01c602ec1308ebb071a2154426881110b2093c1418ddb1dba0fa475383af09a2132c75b81e5024503e60038eaf07b203047508145000639ec16a80590be617c42f7806510aa2134424881110b21f34125824f04c20a0c75d8ddb1dba0fa4aa58ea71c6e0eb4a8184552c4636da060c0031cf6001c75782d50be617bc746825f0496203442780c1010a3a8a060c2d51d1a000c73d825f0be617bc125880d000e3abc409889d013a3aec0608dfd2966200c0778dbd1ccd03be2f985ed056208ba060c0071d5e3a3416a85f30bde000c73d825f0496204c44e809d1d76038c0a080bb1d4604041f78a6f0582182c38f96dc81770b542f985ef000639ec125880d109e001c75780858be217b45d14003800e3abc2f885ed05d20bbc1788e8d0006122c75183d9071a2154432809d1d76045417480030282038c537810080070ba474682f105de001c75782d51bfa52cc0428835117e000c751809d1d76372441e8e66813b17bc2f6873704ce0f843204003800e0ba41778dfd1d1a3abc2f885ed07b20e3442a8849100e1f3400188e31ccd02166fe8e8d0bda1f1440180031cce08dc37e842480cb17c42f6838c80bb0364005c2171d55001e02e8dfd05aa17cc2f780651c9e001c25a84af09ce3acc74694b31d42062c04e80f90562399c005824b01de39ec6e48eba8017062c406880b0f8a1fd4a938e372d0a3adc0da80ba800f0194727805d1bfa051c16a85f30bde17b4751808505d2139c0058e7b09623acc0c58007049620343e2884f1e5e1fbc06d953b1d4d021604280651c9e01746fe8e8d013a030436986d70dfa12c4759818b05ea0b5411b900b1ccd0306751809d00ba0b542f985ef099203040a380590be217b4406880b109e20cc3f78f01071a0c2c7538eab07b61cbc27685d9197e3aea04ec25f04ce098c73d8ebb1cce0bbc17881148017021401f81a100ca393c02e8dfd028e0b542f985f10bde17b41748ea11cf6001c125880d101e1f1442787bb2a4e3cbc1c68e37001601840ef968f1bb5001e02c85f10bda019c1c6884f042e1fdc0038eaa810b0174042406580ba0194042c70109ce52ca032c065013a01746fe80ef1d46018c42688490f9a04ac42c8e37010a353a095c05901be03d401f817f0b32176c75940ef85aa17cc2f784b509ce3a3413380c1849639ec17782f10849027602e8dfd00b2203440987c5109e218c0318ea3095e3acc00d8ebb010a353c71b80df2e9d02162f885ef099613b475383d5075d019600d8eba80c7051c2f885ed071a3c043f783cd07b63aac7538ebb0bbe13b40f4951c80bb01740318e8d028e097c032405dac22051c16a85f30bde0174405824b00cb39ec17885a480bb018c1558e8d05aa3af402cc0591c9e04d409e813b025e37f47578e8d1c360174031c2e705da03ba02ec0591c9e04bc70d81351bfa038c09e8eaf00ca17c42f785ed231e570426584b71d4e5b4c751405980ca018c2f885ed010a016402d8e1b025a04c46fe8e8d01822024424812a80b7074c2364059810a017403285f11c6e0164746813f026e04c47578dfd1c3629ac663918f1d6e06840ec84cb09da376c75384610c41016671b805b00b217cc2f8809d1bfa04e406f8eaf026605bc45e811382261e2a099c12d1c3604e475780df010a017402d805900c617cc2f885ed05561c0413c81a103b23a846ed80810f1a1e4c3dc88072d1e08bc73d955f1ccd027604280650be217bc0ad885b013a386c8c7961109961c0415d83af08f63a9a04ec05b00b2019403185f30be217b409980e11d5e05dc04e880110121e2c424808100fa376c6db96b108220e2c090417782b622fc0b7c08500ca018c2f785ed2daa18fc75d415b80ca018c2f885ed1006213c04e96111c3604ae099838d1d5e048625b8ea2813b17cc2f6809c810b018c2f985ef0bda0b540428eaf027204cc09f8dfd1c363a341748e7b049620344019611013b0aac162809c810b0b5402d805900c617cc2f885ef010a386c09681311bfa3a340958e7b0496203440180c1024105666ed95431b6d03062f985ed30ea2304060412b810a386c0988e8d025a37f409582eb0b49048671b80e10f1a044e03c807d015236da060c2ab013b08bc733408585aa017403185f30bde02140d081d303b238dc7508ddb0102027473d824b01825a3a04ec12b05d20bc474681370b4a37f2042c2d500b6016403185f30be217bc0428ddb013a036c07480e31c6e37f404081370f1a3a3440682e9049639ea04ec2d500ca018c09585f30be217bcac9953b25da132c75383af10c22044125809c810b0194031812b0be217bc70595932a764bb42658ea7075e21844088085013b39ec17482ef1d1a03bc09b8dfc810b17cc2f7824b05aa031401392f4808700349998043010a507c7a34085801a331c99980430456035c0d58085013a048438e8a732b5613fcb378112824361cc11580d70356021405f81f503ee0274397853502de044cbaa95431f0e0cb47c58f7906aa56ac7c492d92cc2031c7c2845509aa0d642a68d688227507c77f408581ca02140b8808b1dfd035ea0f8f24813b027406b81af03663c94aa18fb681af0f0caa18f8c813b462c85f8f47038a550c7eb4043a666))) (q (ReplayFast.packedGroup 6 0x1b1c2208d811cf63a345cd8e66800f21243e6884f10fe213442c803b0006386c02485f30be217bc0038dfd01ba5c04229878b055601e401f800b1c6e01146db807b013602646ed988f08aa0eb4753966f0f6e3adc75584930b4616ac2cc8eae808b001c42487cd0006386c6fe97010be200ec42680490be603743c5800b0023507c71b400b9bfa05ec0408158800f00ec0a480111d5e12cc75980471c6e507c6db804d109a000c70d800703aa3adc6ed80450015013699985230895011e42680031c3601242f985f101c2044a008c03b109e223c42680031c3601640088eb7000e4ccc2d185092786135439887351d4e3aec74683e900d90046427888f0006386c02c84d30b5a1422003c0031c3601242f985f103ae077471b8ddb01c2017a001c0590be217b400180111d46001c0328eb7008e37f4071918f0996013475395c11d5e0f641c6884f111e14242d58eab07ca2752026c003008e37f48c784cb00223a8c2f785ed1a1a216c42787ee808f000c003805b1c6e0044751803b0be617c406f804d03b2376c02380810f16213404280631d5d013600180070286004475180590bde534c265804d10b6223c6868ea709da3abc1ec8e850a110136001800700b638dc06f80111d4600ec2f985f10bda213c0428eaf09da3a9c02683cf0f1a0e2c040807d0822376cb588db680cb001c0a180111d46000c2f781db024e534c45c8ea709963abc1e9837d2d020192003c0111d4600ec2f985f11c9e04540d080db1bfa001c75b81e503c2376c71b804701a2020406f81730f161fd476640db80223a8c00185f10bde17b48c784cb000e3adc27584f31d5e3a9c1ec96d2800f001c2da8e4e800f000c0918e3701b637f48c78007099604ac75340db822a048c71b81e11d6e077c6ed80111d46036c75783d91c9e0164032884f0fee223c3e985090096132c2f1806a8247004475180db1d5e0f6472781231bfa0194a8f95268247004475180db1d5e0f6400185f10bde17b48c784cb000e5b4c75340079c9e001c06c8eab07ca048a003c003231e13dc26580111d46036c75783d9022a068472780590be617b400382ab0e02156c23d8e6705763a3413187fd040d036e0a3800302663a9471b8e4f231e37f40b9812501b600447518135027327f4753413580b217b436e4133828e04540d08e4f00223a8c2f784cb09d613b475b8ea7079e0df442587bb113204ac71b81331bb63a8409a876f0aed04d675384571c423aaa099c0d111ad04ae0088ea3079e17bc1be884b022a393c02c81df1bb65c9c75041159c9e000c6638dfd02563abcb3988b91c6e3adc0b98114825704ac0018cc71bfa0044751805907b201944278849111e1f34284952709964d7c71b412b8006331c6fe80111d4617bc0998eab009604ac75783d90b5e019475b884d109221643e695271e5e38dc06d935f1d36132c1be8ea68257000c45c812a8267000c2e285b31d5e22e475b412b8b6a3ada08ac1a9003d01ce1c0847108765b3c313821f070610a202fc0810f15004600883eb00be2754727405f8022017c1728eae80bf004407c8e8d0006017c8c78dfd009607cc2e38073017e140c02c85e50e6a147475383d30a222254432809d0d7e3aea039c5031d1a153c35f8ebb0e9a22d202fc01101f23a341728eaf0b8e00441f581230996017c07783e100e63aea077c0590a1101ce17f8dfd00e617cc2f680ef0c7a399a077c60b16e1017e281801107d6048c03984cb00b222544468891100e219442c87f9013a3aec02f80610411017e6fe807303e600442f885ef022a0ebc02f80d51d4e03bc6db83811dae399a091c14100a501ce00883eb009637f40a0805501563a3425b8ebb1d5e0274baf974a8097061c0b9818b1b6e38dcba38eb280233aac0398e8d0022393c06c81231d5e0f742e2804b099604ac0998dfd030e05cc0c58db71c6e2bc475941338006016466381a1025f1f7c284412b9c9e3aac75785c507ba036408aceaf1c9e016428488910ff225da025c0111c9e3aac0918eaf0b8a036400180590be617c48c78dfd006e012c6ed8047022a036c0748e3702e602040d2812a822b000c0088e4f1d56048c75785c50a5a04a2025c003231e37f40088e4f1d56048c75785c507ba03640398e8d1d42012c092812900ea04540f28ea70bc60e04a2783c702ce361a025c037000600b407482531c6e39ec0b981a70096097c813412b8f161fd4100412387da051c02940118022030675783ed00dd00460a180731d1a3aac02983dd0286000c2f885ef07de0f8c75d8ea7013a22f442c83af0022132c7318eb680e7051405380731daa3aec1f68ea701820de472740c19d5e01cc1e68eab000617cc2f885ef0bda03642e280c11bfa331c8c784cb000e0ebc15582c510b6399c4018265045d03067578eab0b8a036403983cd0be217bc0608db70246376c22c8496824758f408aceaf1d56171406c81a103ca077c75b8e3709a205cc70140c19d5e3aac2e281f3028a061c0608ddb022a07942f180be822b051400192df1c6e3a840d3801e8183000c22c8ced0342069496f8e36817712dc6fe4007834200fc7014003800639ec060814501763a8c0038261014e3aea07cc3eb00e5001e0608145000e3abc07c83dd07c23aac0558eba81f30b542f985ef000639ec12585ed0182204c44e80bb1d46) (q (ReplayFast.packedGroup 6 0x1c7038ea2808f001c75184b71d5e00dc00880071d46000c70d80590be617bc2f684bb1d66011c6db804d1c9e002c2dd80d5031e0114701811104023a9c03383e105aa1fd43fb87f921c60e0475d80731016200c44884112d2639ec2838e6717361cbc1178e8d0556206a026c0071d4600441f5814900a5011e0038ea309763acc01b801107d6000c70d843d29f238dc0238e4f0292562a01bc4cb006d011e2dd86df00c202ca022c3d32b86013201bc011000e3a8c00180371c3500d600880071d4600d47038db6806f134c26a8eb70a3a3a9a008c0071d4600447578045006e02ea022ceab00ca393c06c80031c3601146db804700c63adc2d9807d1bfa03740c392f680c7011c0228db70102018c0328e4f00223abc0f180830b9a3acc0c7801e8107020403181e3008e01947278eab0b9208aa023c065008e393a022c0651c9e000c70d80451d5601947278063000e3a8c5788eb30b7e004475784b71bfa000c70d80dd01b2598a040c07d1bfa020c0408eb2810700447578007095e3a8a040c0031c3603740328e4f1bb606ac75580d90b7e598a03ec0111d5e001c090406380ca393c75580031c3638dc07081a300fa376c040806280fb019472780031c3638dc0d18eab01b2001c751808300f201f46db8085013215142df86df0996026c75396612f9a513a04dceab00ca393c02c875f0fea21642f885ef07a20eb422a96228133001c04d8ea2810b001c04e8ea28107019472780031c36068c07080071d46012402c85f30be21e343fb80851b6e020c04c809d82f2026eb648eb28133019472780031c36068c75580d903fd02160ba92f280cb001c75180110181017e0018e1b009201642f9817f01c200dc2f884a70102376c07a87c310b201e42f78e992a12068475b80c72dd600ee22a83b31d4d004675580071d46000c70d803b1c9e004402f80dd020a01946fe405f8a0600ec7278011010a3aac1ee80031c3601242f985f100be026471b809b1bb6034c2e180ef111a224c3c58883016e01ec2498db7082253e204dc03b1c9e004404c934d1c6d02660018e1b03723a82032c06509763aca032c5b702920f7402c80650a1102160038ea30006386c01b80351bfa36dc25d95431bb606dc71b9875039653e202fc0110006386c02f8ddb03863a82008ceab000e3a8c0088dfd097600ec7278eab002237f40a483dd000e3a8c0018e1b00b217b475985b7010a038471b987500ca142426584d309aa041c75b8ea703ae4744712886f16d101961ee80071d46000c70d888d10b20134032405f8006386c269805f1d6d02167558eb30b6e00446fe83dd0006386c9bc803b1c9e05240038ea30006386c26a80659daa3a9a031c0d3000e3a8c0018e1b009201642f985f10f1a01b43e8845508b2043475384cb289d00460038ea30006386c024803701ba018c75b80650996135402f8ea71bb6513c069845500da01ec04080111b6d01b62f985f11a0101a60038ea300f201ecb648db680cb018c75b80031c36037401b83dd000e3a8c02485f30be217bc46683ab0fa21f64753878d112e01e407785b71d665b246db807b00fa376cb378e3680c7000c70d80dd07ba134c2d593788077000c70d80450075017e0038ea30006386c26584d52cc23a9a01dceab0076171406c83dd000e3a8c0018e1b00be132c26a8ea7255a513a02fc059025d01362f885ef09aa0eba01dc5c500760c44115403b8b8a03641ee80031c36016475b84d3025d001e2f885ed000e00ec5d18eae8077013475583f1007601bc727403b809a3aac01d800b8006002c70d403b809a3aac01d805d84523a3201dc03b1bfa0134755804b000e000c70d85f10bda0e343f796451d320f6c75382d505b6132c75d82571cf5013600385f10bda3c0201dc0070be217b401d862d1d7500ee00385f10bda0e340a683d701563aaa005c1a3035606bc71b8ddb2eaa3ada003c00b07b63aec1eb8eab07b23abc0038e4f10921f340018e1b00b202ac0a6805f1bf9002e0038e4f00163abc0268dfd029a01740018e1b00920164424803b00d2002c757804d1bfa05340038e4f008e21343e78859109e17c42f782171d56018c6ed8edd13fa0fd47538ebb2d5a0eb499082651d6e115473d8e672ea6557c71b82d50da9018e0058eaf009a37f40a6884d10b204e42f885ef00c9013601d8849000e393c0058eaf109a1f3c031804c80cb11641d64063800e393c42487cd0006386c02c80d91d56017e025950a809b000c70d8047009201640348ea10006386cb2382d501ba042c16f8e8d1cf62684aaf8ebb04ca399a023c0031c3601160d68ea08017001c72788490f9a000c70d8059001637f406e80f71e5e54a4155804b031636dc01f8eab1d66550c2e2854f1bb606ac115400b8bde000c70d884d10b20134753803b1092001c727800b1c6e2154432804900b201140a58e8d013a3aec023806904c6097c7338e7b04322282026c4d51a19011e06a941f1b6d011601d884d000e393c0058e37109e223c0018e1b00b20114759854f009a3adc0d785af008d0136003803b1c9e213400585351c6d011e28484cb0125011628183870a8a5c92005c7cf0006386c02485f30be222140708a6509aa1e2c75b8ea700f202046ed847f0191001e42a8811000e000c70d85ef07b20f5c1ed83cf1d5e3aac75d8ea702a2) (ReplayFast.packedGroup 6 0x1bc00d83ed079a42446ac864480bb1ccc39a90910036422a026c37906ee012401e82d5009661cc1bb861d2b62094a025c37706f2183a024d06920f60b6480e403d90ba00f483082db203d00f616c82d7203100ee43b803a806b516c044401386ee4d62008c2110896148c01a80a70022153c13b865e80230ddcb43801300ba61d4108810101ce0cdc1bc820f007a112c2919611005a094c01380c5006a029c055899d07121bb40248b63168e2dbc7fa90e92266485490792130022484201ac01300ba61d41bb82110202039c19b820f004e031401e802d04a6584422585232d0e0de4a0b803500960e2419d89d70dda2daa01ad2870422004c02e8101005e5ed42c383cb0896148cc3a837701ce0cdc1bc9417007a00b412996112d0e067c9ba83890a9e00d4026405d8896148c02e865f0a9e548202ec44b00c60e7c1bc8069282e019c1bb9687007a004c107838900b9018e225852300c5017611d805c80d3112c291821100d1019e22585230422019c034c0a700c5019e1bb844b0a4608440cf8413066a153c9b1406186e2019202fc337054e518202ec04b00ca47bc90d8733015900f6225852300ba019c1bb9687007a004c1bc80610a9e0c9c26182f70736353c02f40618896148c033806100c7153c26140618896148c009839b0511017e30e80af00c10176009837900be01747a4405f80be00f4282820f003e1924033837706f201940314067802608441bc961102020bdcab082f280c7017c1bb96870ffe004c031406585662fda02fc211041e0de402f4063ae7a02b202fc72500bd00f61bb93570cde0a7c19b95b10422083c1bc803d00c6603417a4063a8920952030c9730569017ebda9287094a3eb202ec013041e0de439587292f7e0bcc373959280b3331cb6c94608027153c009404b932a01c4277877f2521004e22780130e021302024c4ef13ad00d6376833b19b2334c658854d1459004e2258211014e0de402484b70e9a12ec1bb9687041e0e7c1cd83eb1196012caac82cb09d22b5c539865f198e00d4009804d016a425caf1404d8dda0cec56c4035841e331c057874d006a013419d804703321d6c98382511f1d01361a889950dda484c7bc841f196100d601a8351132a485a01ac20f0676163c02382050069012e107821b046a515c86c854080930ddc1bc82c916e20e7c22540479bba2f741a58c10808b2dec5d28b4305a62d8201dd1e710ee43e416d91fe806f0b6418340358e5e1dfcab99290802306dc051400b8a56014a003c49f00fd001601883988007001c7518011008e37f40258eaf006e0114002800b1c9e013475980031b6e1b0c02f8e368007012c75780471bfa0134759801100c200dc0018e1b01ba00d402480590be617c42f7819509f2129c3e1807900f621646ed87b70076031a026c011008a000c70d80471bfa037401a80071d460fac02480590be617c421c84ad0d560134015802700f20e8c3c5868d0f8603d42298495010e0aacad7404d8022001c75183eb008a10e4256845500c2012c75780370006386c0238dfd01ba00d402485f30be217bcb648db7009a3a9c1d9885b0f1a01a40628dda809b004423780651d6d01160258eaf006e000c70d80471bfa037401a8011000e3a8c02485f30be2011420c87d10f1a013403c805c808b168c030804b1d5e00dc00880031c3601640058e4f0bae3adc0e281bb1bb638dc022808b0f6e3a9a026c0031c36011c6fe87c5009901860258eaf006e000c70d80471bfa037401a8011000e3a8c02485f30be2068420c87d10f8a1e3403c80052d5e36dc026c4f90a9e3aca002c5f10be6000c70d80471bfa037401a804900963abc01b84190fa21e3403c80071d4600442f7804d08aa0014753846f1d6e019402ed6af1b6d01360018e1b008e37f43e280071d4600441f58e051b6e13e475984390959012e03080471bfa004402e8e4f009601346db80d500c6019c75380031c3601642d185d304023adc3fa84dd21bd01860238dfd00220174727804b00c2001c75196a108723acc2e080be80bb018402e8ddb00ce3a9c0268db7000e3a8c00880031c36016494f988f019610e471b81dd1d661b3475b406380c201746ed81a101950186008805d1bb6019c75380031c36011c6fe85f10bde115423a8eb709ba0ecc43187d9119a071c750405d8be217cc0018e1b008e37f406e8035009201346db807b0f1a1f443dc878b00ce3a9c008805900c2018c466964705460e9c16a87c7047e39ecaaf8e6704c60172031c0110006386c01a80471bfa03740268db700ce3a9c0318eb70ba6068400585991c9d01862f885f30006386c0238dfd01ba00d4024804d1b6e01ec3c6885b019e019c7538011000e3a8c036806100163aec0af8e4e80c7033c230806280cf01346db80031c36011c6fe80dd006a00440038ea3009217cc2f883812d3e3adc03296b50996019c6ed807b038a4e1a033c073000e3a8c1c0804d1b6e0044b4f8eb700ca5ad426584af1d66000c70d94510822019c0d081bb285638da039c04d1b6e00440038ea307025a7c75b8065019e51446ed842d2cca1202033c0471bfa06540018e1b00b2233487187d111364e7c72796cd311e38da031c04900c501960018e1b008e37f406e80350022012422a84731bb6033c031c07b038a01b2030c5f10bde0f541d6404d8022)))) (q (q (ReplayFast.packedGroup 6 0x194056805b1ee243848db91cf0326002202dc6ed0e6601a416d807b21f900ee1bc804d002e001c1bc83bd06ee56c419a8233066e61cc16a805900220b54c4486ed283e16644be874d0d7e3ee42de85b1007614d452c405980b6017a013c00f06ee0de48f7813705aa1bb4874955f01ba01948dd84cf01e5001e0388027002e0b54008837706f201648f78007250e09648e78245276a208432f806d29a61b6c87092db02124e746b987851ae9001e00b837900b20ddc8f7802705aa01bc12c91cf048a109c008800700ce4e7494787812396325a003c427000e43041a482471b3501be00b837900b20ddc8f782d5002201743ea807329a601bc870807f021249ec6b5407386ee0de439383890e02183c1648a1f10da182c585406f85aa534ca09882480bb5c743df815113f90166013801705aa00441bb837900b2017403782912f5e210c42092fd276601f4039823d2abe096498b80650d462d8464787eb0dc2321428b971c80fb0b54943825900e71d9c376406f85aa01bc943825928d2109a037c2d500e60194aaf806e80e731a4637878118e101be16a86ed23b6050ca69824500a6616c2134059804e005c00782d500220ddc1bc807300fa183c02c92db0592019c36d806f21aa0914213886d0c8e2dc203ec2af18d231bc3c2878118da2084638407380221d9c013807304de005c16a801100fa08f412c928713e64e7494787110ad623e203ec02700e6003c1578137002e00441bb837900fa0b6c03480ad01021f2c41d830d0fae099c8d791eb00f30ddc1bc807881031874552407d855e435403d90fd0e6602b42cc874c80f7097c1578137003643dc39a80ad061a20d43e28803118642b403c90cf045a035a03cc65116e101ce00b800f05aa00441bb83790c1e0164033806f21aa097c122807321fa006c87b87ad0d7e43d2039c2af026e1ccc1868839114a01cc2cc90f680e70f84321406f855e04dc16d806900de47ac133830d106a1f1470f406f803647943d686bf1f7101a6399873523d6006c8f24027801e01bc038807300d20abc013848280e7005c16a801106ee0de402e807300f20194aaf86ed0dce518203ccc1b182e02b43c08821183901ce1818679183501c637c801280df005c007837706f247bc03780710a0a064cac494f91ee101c600b837906ee47bc03487ed0a0901a6008837706f201a2037c01706f20ddc0cb850480d34b6c36d80670cbe22a2033c37706f2445c00d931a804f0d1460d401786f20ddc0088017004e019c1de806906de0dac9a1806f261e2084020850480df307462e834f177901a61bc801706ee019c9a183bd004e025400f406786f20ddc00b802700ce01a4036c37706f2197cbba86db25b627ca034c36b06c2120a033c2d500cd009e03480270dd901a616a825304b256c49438067814a01c2013c2d500b6534ca30802d004e03ac12980c5066e47347f5828309064ed45aa405d86ee0b541bc805900961bb2026c11f0dae1b6c00d8746802f0b6400782d506ee0de400b82af009a3d3caaf86ec809b00443b3401785aa00441bc8017077a2d5c9a1805d06d608ac5b0804d16bd017660d8c1d182e01363c288210159005e1bb8379009a0d7c5aa8361002e2d12026c37706f2120c1b5836d16b22dec00bd8b125b5003e03382d5001e016c1bb801728c203ac19b802700ba0de40268c5305ae40bc19180c500da120a033c2d5001e016c1bb801728c203ac19b802d06f20164a69805d009a314c816905d0646120c1b5836d16b22dec18182ad0a022ddc82986f10471005e007814306ee0de400b806700a5005e1bc804d00ba003c0ed806906ee314c008801680db0b5c1418fa280d3419c16b9076802f0b5471a814300a602fc0ed805b028601a40928c8b05ba158c2b081db29de005cc0e8b0680d34c7c68c838880cf076c0a1803f25b6018e08c87011062145476a92e480bb0ddc1bc800f028600441098965211e017401f870125b60b2408c805316e20e7c418405d802202fc2d685b12116085c844404d85aa003c02d801106ee0de4c44833900ba013483d804b30e60e2202ec1430426183c01f404d801e0b5402d804986ee622419c8259037a1414943803d86be2bb2007c2d506f200f4026805d06ee0124008955f00c6003c3978067088a41ca033c03d05aa01bc0a8821700360fb41f383cd00ce3d5c8438069202e13c481085ff0c8a22fc401822f042a094a034c2d900d24154836906f0bfe01cc3229077117a01b49d787db205e49840ae8fa300f20774062400f80c60b541bc803d0096557c1bb8049001e406c2789025015a006c3999028801f018c16a8379007a557c026805d06ee0124c44801105b201a482a907300de054410b801b07da0f9c838907920da41bc2ff807320ee01b419c902f0646003cb7e8ae480e71dbcb5685b108ae137442597d880db075cbb3822b0b7a41d2031c2d506f200f4025955f009a01741bb804931120044281806d00ce018c3a682b9015a01fc2d684f105b201a483b807303ae007a039c339205e0c8c574406380c602aa036c04d0022170c05f406985b206e40e1902f269a3e8a033d07105b2408a031c20b003e0dac282405db11200441bb837920d6407c098804b2abe019482c826300ba0c340568839114a018c845874d017e170c2dc85ad21124234217908e80c7) (q (ReplayFast.packedGroup 6 0x8c6e6860701c2018c6a3849b077e00dc5b48b6d093a2cca031c6070046007c53b8062802f1afc4a2801680c7181c0118e590346170c7ed406180921d3202fc049002200f43a681e90aaa1c0407f83df098d016637e805880bb146408b405b80220136003837a807b00f4024c529001500f600380110e9a1afc8d386bb0d6a106c0098029099a02fc03580930516010c467401380ee153c1e2874c8023001c009861900a2195c009841306e6004419a86db0c3d0046028801306360dcc014841b30e6001c294803d231e4b1c23b8011071200fc2e58845045500f602886570a5200a41b980070de6004c18e831b30e6131c76a839b009202bc01e811b002214d401f832f1b56217a024c007017a1b6495f80af007b10fc008401380a2195c18e831b06e600a420d9873000e067c10b84a10d7a1adc1f583e5011e1efc01e86f30c3e14bc31c92c703ce126c2d080fd002627cc15b8781172900f630f86390db64b1c19b4029a23a014432b863a8027361c12e822b1fea45d40d2913280230e24a0280be801f36ac2d4822a800f0de4007804d000e1c7c05894ec800f003c41098730026001c008837706f200a401f93330b321d3431a80790ca2012401e8c2718ca2db40308cdc8093317c115828b00c900f63c0854b19a2319c24e8bd280532b7456a878115b5003e0098007002201c4007976526b6010456a8adb002b1e1456c400f801e004c003801106ee0de401a802925ae4d2414f81a10286353ca2482f500a6616cc06400f86ee4d9400980070022003c00a88a92eca18c4611400f801e00a63ea803f0037497c05f4015802600441bb8379007a00a437090c1004e0a3c135834106ca5ebc8f78843108e206497e88f5050e011c00d80150f021984344830904fa15142a380972f5234fa00ac02706ca1b848608341051e5ebc42389031b4215ac3518015052a16346bc404789ae1e0c439403d8026001c008800faeca4ed49ad8041001d00a603f939d30460d948f7801b8e661cd490d801b2429005637090c1002a009e1ad8781113d00561b283412431004e1bc804700220ddca599333052e4c7403580270292014c274822700261c04c34803d0da2430446e882512ca09ac02c823525ba00c4014801500921e043c289791bba2cb46cb827b0a960932024d0c104d6012c3c180491655012e6d08d991bba367c37286850c6e4fbc30140498f06158c1a88d1106ce4862023c00700220ddc1bc9869007a00d432f86db25b66164999400f95a2003c0768ada807b0de40338149007700ec029403590ae33249688cca804f545c0ed811c80270de400981490779004e380837706f256c4a2b82990596112411a400f95a22b6c1a48a9a800f011c1bb800f0022001c0a48213007e0de416a860f004e00f400987750a5a4d6c354918f054200d4376835326ea3ee400d85c31ece060489790b105b2450a023c011000e0524109843706f200ea009c00f0022001c0a48213007e1c04009843706ee0de416a860f004e21c4023807f06a21bb48c781db0a2a48642d69214808f003c00880070292084c01f870100260b540138871001e00440038149042600fc3808013086e0ddc1bc82d50c1e009c02386ed23de463c39a8515242900f600880070292084c0eb935b06ee001c0a4800f26ca0394008821303a600fc16a8379008e10dc01e86ec808f0044885800f0022001c0a4821306f2011c21b878300760d4201ec169007a1b6c1108153039a0e4c1da8384807b1c04165842525ba086495e8629073e0be2007c37726ca004400780bf000e052416a837900a6009c024803b83d214a43a64027800e0524008821306ee05ac5c040178156085c3a6400f800e05240088274800f001cc2c8007001e005c0eb81d305aa0ddc1bc803b004e00f4ad89343082a094c99e86ec804f001c007801702d6009a01dc00f06ee0de44af8e35004d003e003801703ae074c00782d500220ddc1bc803f25b6257c033804b0db6507c01d86ed0ef221c40c98f651e4a0b6c7b84017800e082c1bb8379002e00fc38082c9086e2dc402cc3a1073e4a4a01dd2b7143d005e01d8007002202fc00b9859004f0ddc9b28011000e02fc10582d506ee0de428280490e5e019c0f4805d07121d3412c802723b639bc17281db03b2091490880bd24323fd42308b00809302d43c08e3c802f0ddc1bc83bd2b62005c19c8337046619bc36b804d00ca1d84370403b800e00441bb8379007602fc0248059002e0cdc20a804d268638f4597405986f20ddc0038e35007a076cc3983890dd9012601d82d5009100f69ad80088077001c105800f05aa00441bb8379007e4b6c0258437007a00ec376403d807e257c164870102fa00f40f89123030a2dc416f8c57015e4adc1ce90a9225a442c00d81db055100f696d82d905ae429c01dc1db00c5005e98781d7294d002628284150079001e1bb80072b620b54129800706ee0de4008800f002e0ef401d800900b60ce402c821d00c901661bb82d500b20de4376805f21c2473c06e812d06ee56c41bc80f70f922014119941f236e08b47b8405f855e02b4399873500d20b6c87b801b21f9016e36d86d705aa0164ad8866f0cea0cccc4484430ec21ddc11987d500ca0d3402d80ac801300ec1bb82d5000e0164ad88379077a005c0078337066a507cc4482330dda) (ReplayFast.packedGroup 6 0x7ac882852d0b4616c401882e51e290016003800f0086005c18b803f004e155c008935b009214dc0b4800506e6255424083ff005e168c0168035001a01d422d8024801b168c15580531d2600340fe8253007500be29b801702d2001c0078043062e004401f800506e62554240816526b614b499f802f006b146428a8052800b005c01f8007001e010c18b80270aae00449ad94b5000a0c64364805310e212ac2d1933f0a59001600b803f000e003c021831702d214dc380801104460b2450f831f07fe00149494027802e550ca0f8007001e010c0f64017800e003c021855726b6012400b4011b0e6001c007804326b6012400880178a9e1f52008c011000e003c02181ed0a8619b43398409011d004600384b3001e010c008954b287e022cbfb935b007e1aac3808537002e013415f8425004e36ac01686bf2a2a25a4bab862f2069009e01f80070a9e012400780430126017427d83b700a5005e003854f0092003c021805506ea36acb6083b70125004600384b30a9e01240078043002208ac049803f26b6017465184bd30d2014c1dd801705fe0dcc15d81ef02d611ec88585371b0e496c9088ff5243211846a840178092001c259854f002208ac01f80931946003c03f804300ba014c1dd825900b261a425d935b283e055c2a2804d067e0d5429b8d8706ae0fcc35d83ff089a09a401e4011800e12cc2a780e502ae003c0218dab0d7a1afc35b8495002e0bfc963805502964d6cc34830f00b20fac1f2853709020e1417e89690492436431781ef020622a48608027006a0d1c3d389110021005e003800f008612cc6d586bd0d6e125435f80e5283e055c078854526b60dec19f84bb009600fc0f7870130d252341638141252600b4614805306a609a41e684a107ca18bc1cb801730d2001c00780431b561afc247854f0a8a22a48608027008e21c41b38243104a15849068039297a34fa025c53704fd0126003800f00860684024943f009661cc27a84b30a6e153c9ad804f00b64d6c0d080e5287e003c0038dab0d7a1adc454827f00a20dd4026405b8e02001c106800f00fe03fc02985f70e620c3c15d8ec3084a26743269838809f001c007804303420124a1f804b30e613d425985370a9e4b1c02785f700fd013e0038dab009a1e5c240404bb0e6012429b81a1000e003c021941f287e012c1ff804f1632153c2aa800f000e4d6c0b683731152014403f805b00be34c45fe8d911aae49c4345826b0ea202e46d2933b0b39017e3bf980080b70f240b1873306e249c47cf405183f26064023404b834219bc33a804a809f0684a1f86bd0d6e1204025c04b066205b2025cdf70a650126003800f008606c40d08007001e010c06280cb0816150a021c54f077100e63f287e30fd24ca440c92a311ea00e419586c521825e943d58d3c8073338c677929b17b1005e6c683570526005c02182d500721f8c9518329004d00e6ad0819b03f644348fc91b70072480a021c3c1014234dc6588c370f4e338a01ec07f0bf64a0c6c3920b2746264447888e910324a8cbd2832917a900be0b8870112aa1314016853700fe01ac1ff83573012361a016cdab0b4e14dc240402586aa003c046800706e6255401298690e0200b4262853709020ffc6d5807f00d60d5c1218870805b001c0078355011a5fdc0748037004a61a4454837301521c0417281471d2a014c1f6883100b20be4aa4806b0232009c860802f008e2094167836704de1584113804b14921e142488d3e801b0a6c167821912aa00b405482ab028e14640fe800d007a21c4609403d805a02a40b881a12fee1024240803b809e00d2006c06b02e2003201bd4270772002a018c08d0d3900be92f808d09f900ae18c80a70d8100a61428be70956014200ec78510422a9a005d3890806155400e80212b6a002c01497032e0a05ac08d81cb06b900a62aa80bf005256d400e94270b4208c492f40298d965ea2005d2a92b6a0e6c00e80bf0016497a010d389283e5f8a00ed82f0aaa5c5c00e87f30042004c99a80bf2b3e007ca1385932712100c34892a930e61aa40e78941072a12541248faf07120d740b885e90a1603a426282250e4a5e5c4698574803b567c9c486f30e32007424281710122073a010d3892b3e1aa401080291bee1232014c6910d520084299401380522b340098acf0efe003c0564029aae602fc0098acf0f0261cc5664023aa421314261810f0c550076aa9801d0869004ec398821159a02b422f8785017d0036302800c802336542138d9f0d021ba43f3400f9042003c02f987306ba016a007c0112aa6003a008c023001e00a4003841b0022004c244803d005612cc6d5822b0516010a015c0070022004c014803d001e1224026802b009259ac3a6843307fd00ae198936e80470044011400f8022003c011c6bf00c1005e99283052405003e008803b00ea003c02f803d0a8a00a4003841b0022004cc39851f009259ac3a6815523a21aec32886b50746556c015802f0062119c094840700b600fc035833f0a0a1acc4bc837f11e232443c08416801f017c01e8029000e106c008801330e61cbc8c780170a3e012425d82590e9a4fa431a86bb03d21ad407d800f00b601ac1ae8dab02d615740f3400f888e1514221800f0a6e09fc026400f800e008c22a85a1001d008e0038023093608aa011c0071de6))) (q (ReplayFast.packedGroup 6 0x640038be709520a22006c00b276a004a005c005000e14140048015001a0074005801f001e4d8c08d84c3066a2f9c2f28675009a1afc25584a301f25d540118313009200241c8801115023efc3ad981e801f0054002800f0035007e00c80050012001c1bd800f11a60144114841326ad002e002800a803b00740028009269200640078007053900760028009066e0034007801526c6006e2a7801a801b001400c8009001a013200cc005001e013400c801d00124ed400d401d800e113c20e8be68007003c002801b003a000c397808d276a007a001c005001e4ed400a80030061007e00a8008803b4d6c009c00500490046002801e80130b74001c01d004a136c00e8003004e00245558689005209b40258755003e0044420850506ca52c41fe86630026055c71287c116520fe43d44011803a007c00886490a09004698c80cd0996007400f8037000600243ff8b2d038200a4555826d0096004419295650d9e004c02b8e25255a1cc401784de80231ffc5968843004e2aac344826d0eaa002c9568af9160e0fecbdc8b291c4a1ca400980211645002600e8003004e2aac344802904da012c2658add05221c5c007804f165a02fc3718009003e00dc008810928f261149b888431082002c2a2823d103232449d980cd255a5c4421182e3160e004c39987350e021e6c2718b29074a5f74353862f2ada4d9c32684c1029a014a004c01d0006009c0078b2d0dc6013c05f802915ba2aac015801d001100ae1078291004e0c042a2857f0bce17941f8852700a5000e00e8003004b02fc007804e8007003c956870f003a00a4012848f095200b4350856d00721dfc1d88aa715ea0d2400188ff0055000e1fd8029154e09b43aa88192f425ee42f68003164a2c7c48287012fb900e62b686a10e1e00740148755008a011c234826d00561a2c1fd88ff10f25e84bdc84630bda00f41d280390d4e1ca4c254025803a4ab438780290eaa002c01686a10ada0094022846904da1a2c1fd802b11fe5e84bdc85ed007a21bc01c402b805600a2012c56d0d421c3c3aa877f07622a9c57a826d004a23fc015ca610a0900961fd97a12f7217b4592886f163d007600e976500521414137804305221aa4c2c801f0eaa0094015856f0d4a02e402a87af11da00f411e81570e4207449c49567007211a49be80be803b007422f80be803b0074014c03f00b200fc0208adf00521c7c568805b05ba1c6c213898d0a0900a601d80bf007e0174292802880bb00fc01d8bd7017d016e01d80bf02c200fa020c03b017e00fc292803b017e00fc020828517cd010601d84a3017d00fe574803b017e00fc3bf845f15d900ee0208ae9007601664108aec80831e1401f403b8f0200fa018c005161d008637e8666802b197c9ad857d26b600ec01087210e3200c4020801530b2164c00f805b0056016401e405bb0b2007c2c980210e421c643c28b03164a016602a8504802b1c64018804100761c9400a87250e3200c4020804280771c6401d40218e4601640108bed00421c9439087230db6161ca9e8be516722f245f88bb301720dac122805b04b23f9a02dd45d28560cf2010c0590e32008401dd35b0062010405f40218e4600ec010865a80770164391803b08be024a01dc68b00b21c94390872308be00ec65e8d6518861d44135879d0ef6350a02cc7190062168c9ad804100b21c8c3c28b0e80b3168c38c872300624d6c02084d880af4ab47128b070f362ca202ac2450d3e015a028c3f50185006ec39801a809f61cc92f404bb0e6578a024d8730d65011ec3980b4808b61cc5544043b0e62b6a01fd87315d500f6c398b26807761cc6b44039b0e62c82019d3810c1a150419e840d081e0a9c01940378a364ab40c88b0680630d5400c402f960e2ca41d48b12803b001400e4025a4c6164c3908024803b0074018802f0b460c849da80ec803b00bc1a58349003900c6410802f8eae003c002925e805b2c0c583877f005761cc5824027b0e62cba012c59f27521ac4c2383f7287e56f40ce845c803301340138025053201542fa866f0cea104ca3e802b07d2039400c402785321c0496d82d10bea0c64224821a804b4bbc01282990e0219ec13982710892014c11a930d05a200cc072947c804b0c6407f83bc803319ec139827105f900469a3814e801b4b1c1404005801e001c0068019004e0014008943f2f9a032a008c00d000a00440a68053042e00ba008c02d26b6009c012801106e60014007800710d2233c3818de70ede07245d687d50e661bec9b686f7008900b6227800c804f0034003800f000a009c01682e5028e014c017c3f5119614ea016c4012fed009e21883b8804b02bc0548405000a0034a0f800f000e14fc00cc44f077100460068007000a00640a6821700a60fd4465800f0a460ee429d400d800e003c00683b9000a17ac0cf84310d7a12a405786b7004a03fc0084025800e0064228837302aa03a400bc53904fd0046003800f001a0ee400285eb095601540cf86b7095202bc35e84312ae603ec00880010a660cc40264011800e1a0c1a1860d06b90036002800f000e4d6c2f285a700fe27b429d80370812004401f82a50456046c42f8373124e58440064011800a14ec38084c1098a03fc02980a707d6232a006c09f287e17da002c0270022001c0078043002e001421f8f3f03da) (q (ReplayFast.packedGroup 1 0x153c2f2800102aa03a40f080168003153c2f280ff120a0cc40004005800a001c0058003089e153c0068033001100362a785790bc9002e006800b006a) (ReplayFast.packedGroup 0 0x700160dcc001844f17ce1af435b819f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40633 : (runProg 6 (evenMask 217) (s40633,get4 s40633 0) p40633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h64 h78 h88 h95 h96 h106 h109 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s40633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z7007 u95 95),(R u1 Z5 1)⟩,⟨Z780,Z4412,(R Z7702 u95 95),Z780⟩,⟨(R u117 Z1903 117),(R Z5180 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2581,(R Z6134 u95 95),Z2581,Z2581⟩⟩,⟨⟨(R u1 Z186 1),Z3691,Z7133,(R u1 Z186 1)⟩,⟨(R Z1102 u24 24),(R Z4736 u78 78),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2023,Z5387,Z2023,Z2023⟩,⟨(R u53 Z2758 53),Z6418,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3885,Z7278,(R Z487 u78 78)⟩,⟨Z1396,(R Z4854 u78 78),Z1396,Z1396⟩,⟨(R Z2241 u105 105),Z5569,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6725,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z660,(R Z4182 u86 86),(R Z7453 u95 95),Z660⟩,⟨(R u65 Z1689 65),Z4997,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,Z5840,Z2432,Z2432⟩,⟨(R u64 Z3267 64),Z6845,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3540,Z7045,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4508,Z7750,(R u65 Z851 65)⟩,⟨Z1942,(R Z5213 u87 87),Z1942,Z1942⟩,⟨Z2645,Z6202,Z2645,Z2645⟩⟩,⟨⟨Z248,Z3761,Z7167,Z248⟩,⟨(R u121 Z1276 121),(R (R Z4759 u78 78) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2062 120),Z5424,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u53 Z2820 53),(R Z6533 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z540,(R Z4016 u78 78),(R Z7311 u95 95),Z540⟩,⟨Z1447,(R Z4892 u78 78),Z1447,Z1447⟩,⟨Z2278,Z5675,Z2278,Z2278⟩,⟨(R u121 Z3036 121),Z6751,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z705,(R Z4242 u87 87),Z7477,Z705⟩,⟨(R u106 Z1755 106),Z5042,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2452,Z5872,Z2452,Z2452⟩,⟨Z3351,Z6886,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,Z7071,(R u68 (R u65 Z64 65) 68)⟩,⟨Z924,Z4650,(R Z7783 u95 95),Z924⟩,⟨Z1966,(R Z5267 u87 87),Z1966,Z1966⟩,⟨Z2690,Z6274,Z2690,Z2690⟩⟩,⟨⟨Z307,Z3795,Z7196,Z307⟩,⟨Z1322,(R (R Z4783 u78 78) u87 87),Z1322,Z1322⟩,⟨(R u106 (R Z2183 u105 105) 106),Z5478,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z6574 u95 95),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4062,(R Z7364 u95 95),(R u68 Z574 68)⟩,⟨Z1505,(R Z4919 u86 86),Z1505,Z1505⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z5707,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3093,Z6780,Z3093,Z3093⟩⟩,⟨⟨Z721,Z4290,Z7527,Z721⟩,⟨Z1808,(R Z5081 u86 86),Z1808,Z1808⟩,⟨(R u64 Z2470 64),Z6006,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3390,Z6914,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3649,(R Z7098 u95 95),(R u4 Z154 4)⟩,⟨(R u4 Z980 4),Z4686,Z7846,(R u4 Z980 4)⟩,⟨Z1995,Z5322,Z1995,Z1995⟩,⟨(R u53 Z2729 53),Z6342,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3860,(R Z7239 u95 95),(R u1 Z398 1)⟩,⟨Z1363,(R Z4817 u78 78),Z1363,Z1363⟩,⟨Z2212,Z5527,Z2212,Z2212⟩,⟨Z2946,Z6654,Z2946,Z2946⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4122 u86 86) u87 87),Z7415,(R Z625 u45 45)⟩,⟨Z1565,Z4951,Z1565,Z1565⟩,⟨Z2406,Z5752,Z2406,Z2406⟩,⟨(R (R Z3206 u125 125) u128 128),Z6803,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z744,Z4352,(R Z7598 u95 95),Z744⟩,⟨(R u4 Z1838 4),(R Z5131 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2501 u128 128),(R Z6066 u95 95),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3446,Z6944,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,Z7020,(R u1 Z11 1)⟩,⟨(R Z784 u32 32),Z4420,Z7724,(R Z784 u32 32)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5185 u86 86),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2601,Z6150,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z208 65),Z3719,(R Z7139 u95 95),(R u65 Z208 65)⟩,⟨Z1155,(R Z4742 u78 78),Z1155,Z1155⟩,⟨Z2027,Z5398,Z2027,Z2027⟩,⟨(R u53 Z2762 53),Z6434,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z512,(R Z3976 u78 78),Z7288,Z512⟩,⟨Z1418,(R Z4869 u78 78),Z1418,Z1418⟩,⟨(R Z2264 u42 42),Z5576,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3002 57),Z6733,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z664,(R Z4190 u87 87),(R Z7457 u95 95),Z664⟩,⟨(R Z1734 u42 42),Z5005,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2436,Z5845,Z2436,Z2436⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),(R Z6851 u95 95),(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3568,Z7051,(R u65 Z29 65)⟩,⟨Z877,Z4528,Z7756,Z877⟩,⟨Z1949,(R Z5221 u87 87),Z1949,Z1949⟩,⟨Z2659,Z6218,Z2659,Z2659⟩⟩,⟨⟨(R (R (R Z275 u72 72) u78 78) u86 86),Z3776,Z7177,(R (R (R Z275 u72 72) u78 78) u86 86)⟩,⟨Z1282,(R (R Z4766 u78 78) u86 86),Z1282,Z1282⟩,⟨(R u120 Z2070 120),Z5430,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6542,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z545,(R Z4032 u78 78),Z7343,Z545⟩,⟨Z1471,(R Z4897 u78 78),Z1471,Z1471⟩,⟨(R u106 Z2282 106),Z5687,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3040 121),Z6760,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z709,(R Z4250 u87 87),Z7484,Z709⟩,⟨Z1782,Z5049,Z1782,Z1782⟩,⟨Z2458,Z5958,Z2458,Z2458⟩,⟨Z3357,Z6897,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,Z7076,(R u4 (R u1 Z90 1) 4)⟩,⟨Z940,Z4661,(R Z7792 u95 95),Z940⟩,⟨Z1971,(R Z5292 u87 87),Z1971,Z1971⟩,⟨Z2694,Z6294,Z2694,Z2694⟩⟩,⟨⟨(R (R Z330 u72 72) u87 87),Z3801,Z7200,(R (R Z330 u72 72) u87 87)⟩,⟨Z1335,(R Z4794 u78 78),Z1335,Z1335⟩,⟨(R u106 (R Z2187 u105 105) 106),Z5492,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u57 Z2922 57),(R Z6594 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4076,(R Z7368 u95 95),(R u68 Z583 68)⟩,⟨Z1509,(R Z4923 u87 87),Z1509,Z1509⟩,⟨Z2363,Z5722,Z2363,Z2363⟩,⟨(R Z3101 u128 128),Z6785,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z725,Z4306,(R Z7536 u95 95),Z725⟩,⟨Z1816,(R Z5093 u86 86),Z1816,Z1816⟩,⟨(R u64 Z2474 64),Z6021,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3417,(R Z6923 u95 95),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3672,Z7118,(R u4 Z158 4)⟩,⟨Z1023,Z4700,Z1023,Z1023⟩,⟨Z2003,Z5333,Z2003,Z2003⟩,⟨(R u117 Z2737 117),Z6362,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3873,(R Z7248 u95 95),(R u65 Z424 65)⟩,⟨Z1375,(R Z4823 u78 78),Z1375,Z1375⟩,⟨Z2221,Z5533,Z2221,Z2221⟩,⟨(R u57 Z2951 57),Z6674,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u109 Z640 109),(R Z4130 u86 86),(R Z7435 u95 95),(R u109 Z640 109)⟩,⟨Z1569,Z4960,Z1569,Z1569⟩,⟨Z2410,Z5800,Z2410,Z2410⟩,⟨Z3211,Z6814,Z3211,Z3211⟩⟩,⟨⟨Z753,Z4366,(R Z7602 u95 95),Z753⟩,⟨(R u68 Z1854 68),(R Z5146 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2505 u128 128),Z6082,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3458,Z6964,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,Z7031,(R u1 Z16 1)⟩,⟨(R u96 Z803 96),Z4488,(R Z7734 u95 95),(R u96 Z803 96)⟩,⟨Z1924,(R Z5192 u86 86),Z1924,Z1924⟩,⟨Z2609,Z6170,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z218 65),Z3727,(R Z7143 u95 95),(R u65 Z218 65)⟩,⟨(R u57 Z1248 57),(R Z4748 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2032,Z5405,Z2032,Z2032⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6498 u95 95),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z518,(R Z3986 u78 78),Z7297,Z518⟩,⟨Z1424,(R Z4874 u78 78),Z1424,Z1424⟩,⟨(R Z2268 u42 42),Z5584,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3012 57),(R Z6739 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z668,(R Z4198 u87 87),Z7464,Z668⟩,⟨Z1739,Z5023,Z1739,Z1739⟩,⟨(R u109 Z2440 109),Z5852,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3323,Z6865,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,Z7058,(R u65 Z33 65)⟩,⟨Z899,Z4552,Z7761,Z899⟩,⟨Z1954,(R Z5234 u87 87),Z1954,Z1954⟩,⟨Z2663,Z6238,Z2663,Z2663⟩⟩,⟨⟨Z281,Z3783,Z7183,Z281⟩,⟨Z1302,(R (R Z4770 u78 78) u87 87),Z1302,Z1302⟩,⟨(R u106 Z2174 106),Z5451,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2846 117),Z6550,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4044 u78 78),Z7349,(R u4 Z554 4)⟩,⟨Z1481,(R Z4905 u86 86),Z1481,Z1481⟩,⟨Z2293,Z5692,Z2293,Z2293⟩,⟨(R u64 Z3069 64),Z6766,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z713,Z4258,Z7498,Z713⟩,⟨Z1790,(R (R Z5057 u86 86) u87 87),Z1790,Z1790⟩,⟨(R u64 Z2462 64),Z5974,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3375,Z6904,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3635,Z7080,(R u68 (R u65 Z116 65) 68)⟩,⟨Z958,Z4666,Z7819,Z958⟩,⟨Z1975,(R Z5298 u87 87),Z1975,Z1975⟩,⟨(R u120 Z2703 120),Z6310,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u4 Z339 4),Z3808,Z7216,(R u4 Z339 4)⟩,⟨Z1339,(R Z4799 u78 78),Z1339,Z1339⟩,⟨Z2194,Z5498,Z2194,Z2194⟩,⟨(R u57 Z2929 57),Z6614,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4100,Z7400,(R u68 Z590 68)⟩,⟨Z1519,(R Z4934 u87 87),Z1519,Z1519⟩,⟨(R u109 Z2376 109),Z5733,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6789,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z731,Z4314,Z7580,Z731⟩,⟨(R u4 Z1825 4),(R Z5100 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2484,Z6038,Z2484,Z2484⟩,⟨Z3424,Z6933,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3679,Z7122,(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),Z4708,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2009,Z5339,Z2009,Z2009⟩,⟨(R u117 Z2742 117),Z6378,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z440,Z3877,Z7254,Z440⟩,⟨Z1387,(R Z4843 u78 78),Z1387,Z1387⟩,⟨Z2232,Z5540,Z2232,Z2232⟩,⟨(R u121 Z2974 121),Z6694,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4148 u86 86),Z7441,(R Z646 u78 78)⟩,⟨Z1573,Z4967,Z1573,Z1573⟩,⟨Z2420,Z5806,Z2420,Z2420⟩,⟨Z3237,(R Z6830 u95 95),Z3237,Z3237⟩⟩,⟨⟨(R Z757 u95 95),Z4380,Z7692,(R Z757 u95 95)⟩,⟨(R u68 Z1862 68),(R Z5160 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6102,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3465,Z6989,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z7040,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4496,(R Z7738 u95 95),(R u65 Z840 65)⟩,⟨Z1933,(R Z5205 u87 87),Z1933,Z1933⟩,⟨Z2623,Z6190,Z2623,Z2623⟩⟩,⟨⟨Z230,Z3753,Z7159,Z230⟩,⟨(R u121 Z1268 121),(R (R Z4752 u78 78) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2056 u56 56),Z5411,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2806,Z6514,Z2806,Z2806⟩⟩,⟨⟨Z529,(R Z3994 u78 78),Z7303,Z529⟩,⟨(R u96 Z1432 96),(R Z4886 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2272 106),Z5656,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3026 121),Z6744,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z672,(R Z4226 u87 87),Z7471,Z672⟩,⟨(R u106 Z1746 106),Z5037,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2444,Z5862,Z2444,Z2444⟩,⟨Z3335,Z6874,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3585,Z7064,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z915 u86 86),Z4612,(R Z7772 u95 95),(R Z915 u86 86)⟩,⟨Z1961,(R Z5256 u87 87),Z1961,Z1961⟩,⟨Z2670,Z6254,Z2670,Z2670⟩⟩,⟨⟨Z301,Z3789,Z7189,Z301⟩,⟨Z1313,(R (R Z4778 u78 78) u87 87),Z1313,Z1313⟩,⟨(R u106 Z2178 106),Z5462,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u120 Z2897 120),Z6558,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4054 u87 87),Z7358,(R u4 Z561 4)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4912 u86 86),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u109 Z2336 109),Z5700,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3076,Z6773,Z3076,Z3076⟩⟩,⟨⟨Z717,Z4278,Z7518,Z717⟩,⟨Z1797,(R (R Z5070 u86 86) u87 87),Z1797,Z1797⟩,⟨(R u64 Z2466 64),Z5990,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3384,Z6910,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3642,(R Z7086 u95 95),(R u4 Z145 4)⟩,⟨(R (R Z968 u84 84) u87 87),Z4674,Z7835,(R (R Z968 u84 84) u87 87)⟩,⟨Z1984,(R Z5310 u87 87),Z1984,Z1984⟩,⟨(R Z2716 u84 84),Z6326,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u4 Z352 4),Z3833,Z7223,(R u4 Z352 4)⟩,⟨Z1347,(R Z4810 u78 78),Z1347,Z1347⟩,⟨Z2202,Z5506,Z2202,Z2202⟩,⟨(R u121 Z2936 121),Z6634,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z600,Z4114,Z7407,Z600⟩,⟨Z1533,Z4938,Z1533,Z1533⟩,⟨(R u106 Z2385 106),Z5740,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u64 Z3169 64),Z6795,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z736,Z4342,Z7586,Z736⟩,⟨(R u4 Z1833 4),(R Z5112 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2491,Z6058,Z2491,Z2491⟩,⟨Z3430,Z6940,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z175,Z3684,Z7126,Z175⟩,⟨(R Z1097 u24 24),Z4728,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2016,Z5370,Z2016,Z2016⟩,⟨(R u117 Z2748 117),Z6406,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z466 u42 42),Z3881,(R Z7261 u95 95),(R Z466 u42 42)⟩,⟨Z1391,(R Z4848 u78 78),Z1391,Z1391⟩,⟨(R Z2236 u105 105),Z5557,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6718,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z656,(R Z4168 u86 86),Z7448,Z656⟩,⟨(R u96 (R u88 Z1649 88) 96),Z4977,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u109 Z2428 109),Z5814,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z6839 u95 95),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z762,Z4398,(R Z7697 u95 95),Z762⟩,⟨Z1871,(R Z5175 u86 86),Z1871,Z1871⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6118,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,(R Z7003 u95 95),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,Z7009,(R u1 Z7 1)⟩,⟨(R Z781 u32 32),Z4414,(R Z7703 u95 95),(R Z781 u32 32)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5181 u86 86),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2582,Z6138,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z202 65),Z3692,Z7134,(R u65 Z202 65)⟩,⟨Z1146,(R Z4737 u78 78),Z1146,Z1146⟩,⟨Z2024,Z5388,Z2024,Z2024⟩,⟨(R u53 Z2759 53),Z6422,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z493,Z3886,Z7280,Z493⟩,⟨Z1398,(R Z4856 u78 78),Z1398,Z1398⟩,⟨Z2242,Z5570,Z2242,Z2242⟩,⟨Z2999,Z6727,Z2999,Z2999⟩⟩,⟨⟨Z661,(R Z4184 u86 86),(R Z7454 u95 95),Z661⟩,⟨(R u65 Z1698 65),Z4999,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2433,Z5841,Z2433,Z2433⟩,⟨(R u64 Z3270 64),Z6846,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3543,Z7047,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4510,Z7751,(R u65 Z854 65)⟩,⟨Z1944,(R Z5215 u87 87),Z1944,Z1944⟩,⟨Z2647,Z6206,Z2647,Z2647⟩⟩,⟨⟨Z249,Z3762,Z7168,Z249⟩,⟨(R u121 Z1277 121),(R (R Z4761 u78 78) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2064 120),Z5426,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u53 Z2821 53),Z6537,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z541,(R Z4024 u78 78),Z7321,Z541⟩,⟨Z1450,(R Z4893 u78 78),Z1450,Z1450⟩,⟨(R u106 Z2279 106),Z5677,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3037 121),Z6754,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z706,(R Z4244 u87 87),Z7479,Z706⟩,⟨Z1761,Z5044,Z1761,Z1761⟩,⟨Z2454,Z5927,Z2454,Z2454⟩,⟨Z3352,Z6890,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,Z7072,(R u68 (R u65 Z65 65) 68)⟩,⟨Z926,Z4652,(R Z7784 u95 95),Z926⟩,⟨Z1968,(R Z5278 u87 87),Z1968,Z1968⟩,⟨(R Z2691 u56 56),Z6278,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z322,Z3797,Z7197,Z322⟩,⟨Z1326,(R Z4785 u78 78),Z1326,Z1326⟩,⟨(R u106 (R Z2184 u105 105) 106),Z5488,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u57 Z2916 57),(R Z6578 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4064,(R Z7365 u95 95),(R u68 Z577 68)⟩,⟨Z1506,(R Z4920 u86 86),Z1506,Z1506⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z5718,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3098,Z6782,Z3098,Z3098⟩⟩,⟨⟨Z722,Z4294,Z7528,Z722⟩,⟨Z1813,(R Z5085 u86 86),Z1813,Z1813⟩,⟨(R u64 Z2471 64),Z6010,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3412,Z6917,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3651,Z7099,(R u4 Z155 4)⟩,⟨(R u4 Z984 4),Z4688,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1998,Z5324,Z1998,Z1998⟩,⟨(R u53 Z2732 53),Z6350,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3861,Z7242,(R u65 Z415 65)⟩,⟨Z1364,(R Z4819 u78 78),Z1364,Z1364⟩,⟨Z2214,Z5529,Z2214,Z2214⟩,⟨(R u57 Z2947 57),Z6658,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z637,(R (R Z4124 u86 86) u87 87),Z7418,Z637⟩,⟨Z1566,Z4952,Z1566,Z1566⟩,⟨Z2407,Z5796,Z2407,Z2407⟩,⟨(R (R Z3207 u125 125) u128 128),Z6807,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z746,Z4358,(R Z7599 u95 95),Z746⟩,⟨(R u68 Z1848 68),(R Z5137 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2502,Z6070,Z2502,Z2502⟩,⟨Z3451,(R Z6950 u95 95),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7023,(R u1 Z12 1)⟩,⟨(R u96 Z790 96),Z4472,Z7728,(R u96 Z790 96)⟩,⟨(R u117 Z1913 117),(R Z5186 u86 86),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2602,Z6154,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z212 65),Z3721,(R Z7140 u95 95),(R u65 Z212 65)⟩,⟨Z1235,(R Z4744 u78 78),Z1235,Z1235⟩,⟨Z2028,Z5400,Z2028,Z2028⟩,⟨(R u53 Z2763 53),Z6442,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z514,(R (R Z3978 u78 78) u86 86),Z7290,Z514⟩,⟨(R Z1419 u32 32),(R Z4870 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2265 u42 42),Z5578,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3003 57),Z6735,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z665,(R Z4192 u87 87),(R Z7458 u95 95),Z665⟩,⟨Z1735,Z5009,Z1735,Z1735⟩,⟨Z2437,Z5846,Z2437,Z2437⟩,⟨Z3317,(R Z6852 u95 95),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,Z7053,(R u65 Z30 65)⟩,⟨Z882,Z4544,Z7757,Z882⟩,⟨Z1950,(R Z5228 u87 87),Z1950,Z1950⟩,⟨Z2660,Z6222,Z2660,Z2660⟩⟩,⟨⟨(R (R Z277 u72 72) u86 86),Z3778,Z7178,(R (R Z277 u72 72) u86 86)⟩,⟨Z1288,(R (R Z4767 u78 78) u86 86),Z1288,Z1288⟩,⟨(R u120 Z2073 120),Z5445,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6545,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z546,(R Z4039 u78 78),(R Z7344 u95 95),Z546⟩,⟨Z1472,(R Z4901 u78 78),Z1472,Z1472⟩,⟨(R u106 Z2284 106),Z5688,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3041 121),Z6761,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z710,(R Z4252 u87 87),Z7490,Z710⟩,⟨Z1787,Z5054,Z1787,Z1787⟩,⟨Z2459,Z5962,Z2459,Z2459⟩,⟨Z3359,Z6898,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,Z7077,(R u4 (R u1 Z91 1) 4)⟩,⟨Z941,Z4662,Z7803,Z941⟩,⟨Z1972,(R Z5295 u87 87),Z1972,Z1972⟩,⟨(R u120 Z2697 120),Z6298,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R (R Z332 u72 72) u87 87),Z3803,Z7202,(R (R Z332 u72 72) u87 87)⟩,⟨Z1336,(R Z4796 u78 78),Z1336,Z1336⟩,⟨Z2189,Z5493,Z2189,Z2189⟩,⟨(R u57 Z2926 57),Z6602,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4080,Z7383,(R u68 Z586 68)⟩,⟨Z1510,(R Z4925 u87 87),Z1510,Z1510⟩,⟨Z2364,Z5723,Z2364,Z2364⟩,⟨Z3102,Z6786,Z3102,Z3102⟩⟩,⟨⟨Z728,Z4308,Z7562,Z728⟩,⟨Z1817,(R Z5095 u86 86),Z1817,Z1817⟩,⟨Z2476,Z6022,Z2476,Z2476⟩,⟨Z3418,Z6926,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3674,(R Z7119 u95 95),(R u68 Z159 68)⟩,⟨(R u53 Z1027 53),Z4702,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2004,Z5335,Z2004,Z2004⟩,⟨(R u117 Z2738 117),(R Z6366 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3874,Z7250,(R u65 Z427 65)⟩,⟨Z1376,(R Z4824 u78 78),Z1376,Z1376⟩,⟨Z2222,Z5535,Z2222,Z2222⟩,⟨(R u57 Z2953 57),Z6678,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4134 u86 86),Z7438,(R u109 Z641 109)⟩,⟨Z1570,Z4963,Z1570,Z1570⟩,⟨Z2411,Z5801,Z2411,Z2411⟩,⟨(R u64 Z3219 64),Z6815,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z754 u95 95),Z4368,(R Z7603 u95 95),(R Z754 u95 95)⟩,⟨(R u68 Z1857 68),(R Z5147 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2506 u128 128),Z6086,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3462,Z6982,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3506,Z7034,(R u1 Z17 1)⟩,⟨(R (R Z806 u72 72) u78 78),Z4490,(R Z7735 u95 95),(R (R Z806 u72 72) u78 78)⟩,⟨Z1926,(R Z5193 u87 87),Z1926,Z1926⟩,⟨Z2610,Z6174,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z219 65),Z3729,Z7145,(R u65 Z219 65)⟩,⟨(R u57 Z1253 57),(R Z4749 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2052,Z5407,Z2052,Z2052⟩,⟨(R u117 Z2784 117),Z6502,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z522,(R Z3987 u78 78),(R Z7298 u95 95),Z522⟩,⟨(R u96 Z1426 96),(R Z4875 u78 78),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2269 106),Z5585,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3013 57),Z6741,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z669,(R Z4200 u87 87),Z7465,Z669⟩,⟨(R u106 Z1740 106),Z5027,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u109 Z2441 109),Z5854,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3325,Z6869,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,(R Z7059 u95 95),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4596,Z7763,(R (R Z911 u84 84) u86 86)⟩,⟨Z1955,(R Z5249 u87 87),Z1955,Z1955⟩,⟨Z2665,Z6242,Z2665,Z2665⟩⟩,⟨⟨Z289,Z3784,Z7184,Z289⟩,⟨Z1305,(R (R Z4773 u78 78) u87 87),Z1305,Z1305⟩,⟨(R u106 Z2175 106),Z5452,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u120 Z2891 120),Z6553,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4046 u78 78),(R Z7353 u95 95),(R u4 Z555 4)⟩,⟨Z1490,(R Z4906 u86 86),Z1490,Z1490⟩,⟨(R u109 Z2323 109),Z5696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3070 64),Z6768,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z714,Z4260,Z7499,Z714⟩,⟨Z1791,(R (R Z5064 u86 86) u87 87),Z1791,Z1791⟩,⟨Z2463,Z5978,Z2463,Z2463⟩,⟨Z3376,Z6906,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3637,Z7082,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z964 u84 84) u87 87),Z4668,Z7827,(R (R Z964 u84 84) u87 87)⟩,⟨Z1976,(R Z5302 u87 87),Z1976,Z1976⟩,⟨(R u120 Z2704 120),(R Z6314 u95 95),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3809,Z7217,(R u4 Z341 4)⟩,⟨Z1340,(R Z4804 u78 78),Z1340,Z1340⟩,⟨Z2196,Z5500,Z2196,Z2196⟩,⟨(R u121 Z2930 121),Z6618,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4104,Z7401,(R u68 Z592 68)⟩,⟨Z1520,(R Z4935 u87 87),Z1520,Z1520⟩,⟨(R u109 Z2377 109),Z5735,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6790,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z732,Z4316,Z7582,Z732⟩,⟨(R u4 Z1827 4),(R Z5101 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2485,Z6042,Z2485,Z2485⟩,⟨Z3425,Z6935,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3680,Z7123,(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),Z4722,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2010,Z5360,Z2010,Z2010⟩,⟨(R u117 Z2744 117),Z6382,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z461,Z3878,Z7255,Z461⟩,⟨(R Z1388 u95 95),(R Z4844 u78 78),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2233,Z5541,Z2233,Z2233⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6702,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z653,(R Z4162 u86 86),Z7442,Z653⟩,⟨(R u96 (R u88 Z1643 88) 96),Z4972,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2421,Z5808,Z2421,Z2421⟩,⟨Z3254,Z6834,Z3254,Z3254⟩⟩,⟨⟨Z758,Z4388,Z7693,Z758⟩,⟨(R u68 Z1863 68),(R Z5163 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6106,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3467,Z6990,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,Z7042,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z4502,(R Z7739 u95 95),(R u65 Z843 65)⟩,⟨Z1935,(R Z5206 u87 87),Z1935,Z1935⟩,⟨Z2634,Z6193,Z2634,Z2634⟩⟩,⟨⟨Z237,Z3754,Z7160,Z237⟩,⟨(R u121 Z1270 121),(R (R Z4753 u78 78) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2058,Z5415,Z2058,Z2058⟩,⟨(R u53 Z2817 53),Z6518,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z531,(R Z3996 u78 78),Z7304,Z531⟩,⟨(R u96 Z1433 96),(R Z4887 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2273,Z5661,Z2273,Z2273⟩,⟨(R u121 Z3027 121),Z6745,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z675,(R Z4228 u87 87),Z7474,Z675⟩,⟨(R u106 Z1749 106),Z5039,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2445,Z5866,Z2445,Z2445⟩,⟨Z3337,Z6878,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3586,Z7065,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z916 u84 84) u86 86),Z4614,(R Z7778 u95 95),(R (R Z916 u84 84) u86 86)⟩,⟨Z1962,(R Z5257 u87 87),Z1962,Z1962⟩,⟨Z2675,Z6262,Z2675,Z2675⟩⟩,⟨⟨Z302,Z3791,Z7191,Z302⟩,⟨Z1317,(R (R Z4779 u78 78) u87 87),Z1317,Z1317⟩,⟨(R u106 Z2180 106),Z5463,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u120 (R u88 Z2898 88) 120),Z6561,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4056 u87 87),Z7360,(R u4 Z563 4)⟩,⟨(R Z1498 u125 125),(R Z4914 u86 86),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z5701,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨Z3086,Z6774,Z3086,Z3086⟩⟩,⟨⟨Z718,Z4280,(R Z7522 u95 95),Z718⟩,⟨Z1799,(R (R Z5071 u86 86) u87 87),Z1799,Z1799⟩,⟨Z2467,(R Z5994 u95 95),Z2467,Z2467⟩,⟨Z3385,Z6911,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3644,Z7093,(R u4 Z149 4)⟩,⟨(R Z969 u87 87),Z4676,Z7837,(R Z969 u87 87)⟩,⟨Z1986,(R Z5311 u87 87),Z1986,Z1986⟩,⟨(R u53 Z2722 53),Z6330,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z387,Z3835,Z7224,Z387⟩,⟨Z1349,(R Z4811 u78 78),Z1349,Z1349⟩,⟨Z2204,Z5507,Z2204,Z2204⟩,⟨(R u121 Z2938 121),Z6638,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z602,Z4116,Z7412,Z602⟩,⟨(R u96 Z1539 96),Z4945,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u106 Z2386 106),Z5745,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u64 Z3174 64),Z6796,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z738,Z4344,(R Z7588 u95 95),Z738⟩,⟨(R u4 Z1834 4),(R Z5113 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2493,Z6061,Z2493,Z2493⟩,⟨Z3441,Z6941,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3686,(R Z7128 u95 95),(R u1 Z176 1)⟩,⟨(R Z1098 u24 24),Z4730,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2018,Z5371,Z2018,Z2018⟩,⟨(R u117 Z2751 117),Z6409,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3882,(R Z7262 u95 95),(R u106 Z470 106)⟩,⟨(R Z1392 u95 95),(R Z4850 u78 78),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2237 u105 105),Z5558,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u121 Z2979 121),Z6720,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z657,(R Z4170 u86 86),Z7449,Z657⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z4978,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u109 Z2429 109),Z5815,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z6842,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z771,Z4402,(R Z7699 u95 95),Z771⟩,⟨(R u53 Z1874 53),(R Z5176 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6126,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,(R Z7004 u95 95),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7017,(R u1 Z8 1)⟩,⟨(R Z782 u32 32),Z4416,Z7718,(R Z782 u32 32)⟩,⟨(R u117 Z1907 117),(R Z5182 u86 86),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2585,Z6142,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z206 65),Z3696,Z7135,(R u65 Z206 65)⟩,⟨(R Z1151 u24 24),(R Z4739 u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2025,Z5389,Z2025,Z2025⟩,⟨(R u53 Z2760 53),Z6426,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z506,Z3889,Z7284,Z506⟩,⟨(R Z1415 u32 32),(R Z4857 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2248,Z5571,Z2248,Z2248⟩,⟨(R u57 Z3000 57),Z6728,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z662,(R Z4186 u86 86),(R Z7455 u95 95),Z662⟩,⟨(R Z1706 u105 105),Z5000,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2434,Z5842,Z2434,Z2434⟩,⟨(R u64 Z3276 64),(R Z6849 u95 95),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3563,Z7048,(R u65 Z27 65)⟩,⟨Z859,Z4512,Z7754,Z859⟩,⟨Z1945,(R Z5219 u87 87),Z1945,Z1945⟩,⟨Z2648,Z6210,Z2648,Z2648⟩⟩,⟨⟨Z250,Z3763,Z7173,Z250⟩,⟨(R u121 Z1279 121),(R (R Z4763 u78 78) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,Z5428,Z2067,Z2067⟩,⟨(R u53 Z2822 53),Z6538,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z543,(R Z4028 u78 78),(R Z7323 u95 95),Z543⟩,⟨Z1469,(R Z4895 u78 78),Z1469,Z1469⟩,⟨(R u106 Z2280 106),Z5678,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z3038 121),(R Z6755 u95 95),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z707,(R Z4246 u87 87),Z7480,Z707⟩,⟨Z1765,Z5046,Z1765,Z1765⟩,⟨Z2456,Z5953,Z2456,Z2456⟩,⟨Z3353,Z6891,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R Z7073 u95 95),Z88⟩,⟨Z935,Z4654,(R Z7787 u95 95),Z935⟩,⟨Z1969,(R Z5283 u87 87),Z1969,Z1969⟩,⟨(R Z2692 u56 56),Z6282,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R (R Z328 u72 72) u87 87),Z3799,Z7198,(R (R Z328 u72 72) u87 87)⟩,⟨Z1328,(R Z4792 u78 78),Z1328,Z1328⟩,⟨(R u106 (R Z2185 u105 105) 106),Z5489,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u57 Z2918 57),(R Z6582 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4066,(R Z7366 u95 95),(R u68 Z580 68)⟩,⟨Z1507,(R Z4921 u87 87),Z1507,Z1507⟩,⟨Z2348,Z5719,Z2348,Z2348⟩,⟨(R Z3099 u128 128),Z6783,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z723,Z4302,Z7529,Z723⟩,⟨Z1814,(R Z5086 u86 86),Z1814,Z1814⟩,⟨Z2472,Z6014,Z2472,Z2472⟩,⟨Z3413,Z6921,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3665,Z7103,(R u4 Z156 4)⟩,⟨(R u4 Z986 4),Z4690,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2001,Z5325,Z2001,Z2001⟩,⟨(R u53 Z2735 53),Z6358,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3866,Z7244,(R u65 Z418 65)⟩,⟨Z1367,(R Z4820 u78 78),Z1367,Z1367⟩,⟨Z2215,Z5530,Z2215,Z2215⟩,⟨(R u57 Z2948 57),Z6662,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4126 u86 86),Z7419,(R u109 Z638 109)⟩,⟨Z1567,Z4954,Z1567,Z1567⟩,⟨Z2408,Z5797,Z2408,Z2408⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z6809 u95 95),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z749,Z4362,(R Z7600 u95 95),Z749⟩,⟨(R u68 Z1851 68),(R Z5139 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2503 u128 128),Z6074,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3455,Z6952,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,Z7024,(R u1 Z14 1)⟩,⟨Z791,Z4480,Z7730,Z791⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5190 u86 86),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2607,Z6158,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z213 65),Z3725,(R Z7141 u95 95),(R u65 Z213 65)⟩,⟨(R u57 Z1239 57),(R Z4745 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2029,Z5401,Z2029,Z2029⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6493,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z515,(R (R Z3982 u78 78) u87 87),Z7294,Z515⟩,⟨(R Z1420 u32 32),(R Z4871 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2266 u42 42),Z5579,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3010 57),Z6737,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z666,(R Z4194 u87 87),(R Z7459 u95 95),Z666⟩,⟨(R Z1736 u42 42),Z5010,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u109 Z2438 109),Z5850,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3319,(R Z6853 u95 95),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7055,(R u65 Z31 65)⟩,⟨Z885,Z4546,Z7759,Z885⟩,⟨Z1951,(R Z5232 u87 87),Z1951,Z1951⟩,⟨Z2661,Z6226,Z2661,Z2661⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3780,(R Z7179 u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨Z1299,(R (R Z4768 u78 78) u87 87),Z1299,Z1299⟩,⟨(R Z2078 u72 72),Z5447,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u117 Z2843 117),Z6546,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4040 u78 78),Z7347,(R u4 Z548 4)⟩,⟨Z1473,(R Z4902 u78 78),Z1473,Z1473⟩,⟨Z2285,Z5690,Z2285,Z2285⟩,⟨Z3050,Z6764,Z3050,Z3050⟩⟩,⟨⟨Z711,Z4254,Z7491,Z711⟩,⟨Z1788,Z5055,Z1788,Z1788⟩,⟨(R u64 Z2460 64),Z5966,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3372,Z6901,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3632,Z7078,(R u4 (R u1 Z92 1) 4)⟩,⟨Z942,Z4663,Z7806,Z942⟩,⟨Z1973,(R Z5296 u87 87),Z1973,Z1973⟩,⟨(R u120 Z2698 120),Z6306,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z333 u87 87),Z3805,Z7205,(R Z333 u87 87)⟩,⟨Z1337,(R Z4797 u78 78),Z1337,Z1337⟩,⟨Z2190,Z5494,Z2190,Z2190⟩,⟨(R u57 Z2927 57),Z6606,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4088,Z7392,(R u68 Z587 68)⟩,⟨Z1517,(R Z4930 u87 87),Z1517,Z1517⟩,⟨Z2368,Z5724,Z2368,Z2368⟩,⟨(R Z3103 u128 128),Z6787,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z729,Z4310,Z7578,Z729⟩,⟨Z1818,(R Z5096 u86 86),Z1818,Z1818⟩,⟨Z2481,Z6030,Z2481,Z2481⟩,⟨Z3420,Z6927,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3675,Z7120,(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),Z4704,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2005,Z5337,Z2005,Z2005⟩,⟨(R u117 Z2740 117),Z6370,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3875,Z7252,(R u65 Z430 65)⟩,⟨Z1377,(R Z4825 u78 78),Z1377,Z1377⟩,⟨Z2224,Z5537,Z2224,Z2224⟩,⟨(R u57 Z2955 57),Z6682,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4136 u86 86),Z7439,(R u109 Z644 109)⟩,⟨Z1571,Z4964,Z1571,Z1571⟩,⟨Z2418,Z5804,Z2418,Z2418⟩,⟨(R u64 Z3220 64),Z6816,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z755 u95 95),Z4374,Z7619,(R Z755 u95 95)⟩,⟨(R u68 Z1859 68),(R Z5158 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6090,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3463,(R Z6983 u95 95),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,Z7038,(R u1 Z18 1)⟩,⟨Z811,Z4492,(R Z7736 u95 95),Z811⟩,⟨Z1929,(R Z5194 u87 87),Z1929,Z1929⟩,⟨Z2611,Z6178,Z2611,Z2611⟩⟩,⟨⟨Z225,Z3730,Z7150,Z225⟩,⟨(R u57 Z1254 57),(R Z4750 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2053 u56 56),Z5409,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2785 117),Z6506,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z525,(R Z3988 u78 78),Z7301,Z525⟩,⟨(R u96 Z1427 96),(R Z4883 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2270 106),Z5586,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3014 57),Z6742,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z670,(R Z4206 u87 87),Z7468,Z670⟩,⟨(R u106 Z1743 106),Z5028,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u109 Z2442 109),Z5856,(R u109 Z2442 109),(R u109 Z2442 109)⟩,⟨Z3327,Z6870,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3582,Z7062,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z913 u84 84) u86 86),Z4600,Z7764,(R (R Z913 u84 84) u86 86)⟩,⟨Z1957,(R Z5251 u87 87),Z1957,Z1957⟩,⟨Z2666,Z6250,Z2666,Z2666⟩⟩,⟨⟨Z291,Z3786,Z7185,Z291⟩,⟨Z1310,(R (R Z4775 u78 78) u87 87),Z1310,Z1310⟩,⟨(R u106 Z2176 106),Z5453,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z6554,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4048 u78 78),Z7356,(R u4 Z557 4)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4907 u86 86),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u109 Z2325 109),Z5697,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3071 64),Z6769,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z715,Z4266,Z7512,Z715⟩,⟨Z1794,(R (R Z5066 u86 86) u87 87),Z1794,Z1794⟩,⟨(R u64 Z2464 64),Z5986,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3380,Z6907,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3639,Z7084,(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z966 u84 84) u87 87),Z4670,Z7833,(R (R Z966 u84 84) u87 87)⟩,⟨Z1977,(R Z5305 u87 87),Z1977,Z1977⟩,⟨Z2706,Z6318,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z345 4),Z3823,(R Z7218 u95 95),(R u4 Z345 4)⟩,⟨Z1341,(R Z4806 u78 78),Z1341,Z1341⟩,⟨Z2198,Z5501,Z2198,Z2198⟩,⟨(R u121 Z2932 121),Z6622,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z595,Z4109,(R Z7402 u95 95),Z595⟩,⟨(R u96 Z1527 96),(R Z4936 u87 87),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u109 (R u106 Z2379 106) 109),Z5736,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6791,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z733,Z4322,Z7584,Z733⟩,⟨(R u4 Z1828 4),(R Z5108 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2487,Z6046,Z2487,Z2487⟩,⟨Z3427,Z6936,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3682,Z7124,(R u68 Z172 68)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4724,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2012,Z5361,Z2012,Z2012⟩,⟨(R u117 Z2745 117),Z6386,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z462 u42 42),Z3879,(R Z7259 u95 95),(R Z462 u42 42)⟩,⟨(R Z1389 u95 95),(R Z4846 u78 78),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2234,Z5552,Z2234,Z2234⟩,⟨(R u121 Z2976 121),Z6713,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z654,(R Z4164 u86 86),(R Z7444 u95 95),Z654⟩,⟨(R u96 Z1644 96),Z4974,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2423 u45 45),Z5809,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6835,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z759,Z4394,Z7694,Z759⟩,⟨(R u68 Z1864 68),(R Z5164 u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6110,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3469,(R Z6992 u95 95),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,Z7043,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z4504,Z7746,(R u65 Z845 65)⟩,⟨Z1937,(R Z5207 u87 87),Z1937,Z1937⟩,⟨Z2635,(R Z6197 u95 95),Z2635,Z2635⟩⟩,⟨⟨Z242,Z3756,Z7163,Z242⟩,⟨(R u121 Z1271 121),(R (R Z4754 u78 78) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2059 120),Z5416,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u53 Z2818 53),Z6522,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z535,(R Z4004 u78 78),Z7307,Z535⟩,⟨(R u96 Z1439 96),(R Z4888 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2274,Z5662,Z2274,Z2274⟩,⟨(R u121 Z3028 121),Z6746,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z676,(R Z4230 u87 87),Z7475,Z676⟩,⟨Z1750,Z5040,Z1750,Z1750⟩,⟨Z2446,Z5867,Z2446,Z2446⟩,⟨Z3339,Z6879,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,Z7068,(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,Z4616,(R Z7779 u95 95),Z917⟩,⟨Z1963,(R Z5261 u87 87),Z1963,Z1963⟩,⟨(R Z2688 u56 56),Z6266,(R Z2688 u56 56),(R Z2688 u56 56)⟩⟩,⟨⟨Z303,Z3793,Z7192,Z303⟩,⟨Z1319,(R (R Z4781 u78 78) u87 87),Z1319,Z1319⟩,⟨(R u106 Z2181 106),Z5474,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u120 (R u88 Z2901 88) 120),Z6562,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨(R u4 Z564 4),Z4058,(R Z7362 u95 95),(R u4 Z564 4)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z4915 u86 86),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z5705,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3087,Z6775,Z3087,Z3087⟩⟩,⟨⟨Z719,Z4286,Z7523,Z719⟩,⟨Z1802,(R (R Z5072 u86 86) u87 87),Z1802,Z1802⟩,⟨(R u64 Z2468 64),Z5998,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3386,Z6912,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3645,Z7096,(R u4 Z152 4)⟩,⟨(R u4 Z973 4),Z4682,Z7843,(R u4 Z973 4)⟩,⟨Z1988,(R Z5312 u87 87),Z1988,Z1988⟩,⟨(R u53 Z2725 53),Z6334,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3837,Z7225,(R u1 Z389 1)⟩,⟨Z1355,(R Z4812 u78 78),Z1355,Z1355⟩,⟨Z2207,Z5508,Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z6642,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z620,Z4118,Z7413,Z620⟩,⟨(R (R Z1551 u78 78) u86 86),Z4949,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u106 Z2391 106),Z5750,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3183,(R Z6797 u95 95),Z3183,Z3183⟩⟩,⟨⟨Z740,Z4346,Z7593,Z740⟩,⟨(R u4 Z1836 4),(R Z5114 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2495,Z6062,Z2495,Z2495⟩,⟨Z3443,Z6942,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3689,Z7131,(R u1 Z180 1)⟩,⟨(R Z1100 u24 24),Z4732,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2020,Z5372,Z2020,Z2020⟩,⟨(R (R u117 Z2752 117) u125 125),Z6410,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u106 Z476 106),Z3883,(R Z7263 u95 95),(R u106 Z476 106)⟩,⟨(R Z1393 u95 95),(R Z4852 u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2238 u105 105),Z5566,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6721,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z658,(R Z4178 u86 86),Z7450,Z658⟩,⟨(R u1 Z1663 1),Z4993,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2430 109),Z5816,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R (R Z3263 u95 95) u125 125),Z6843,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z773,Z4404,(R Z7700 u95 95),Z773⟩,⟨(R Z1893 u45 45),(R Z5177 u86 86),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2560,Z6129,Z2560,Z2560⟩,⟨Z3473,(R Z7005 u95 95),Z3473,Z3473⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7019,(R u1 Z9 1)⟩,⟨(R Z783 u32 32),Z4418,Z7719,(R Z783 u32 32)⟩,⟨(R u117 Z1909 117),(R Z5184 u86 86),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2598,Z6146,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z207 65),Z3718,(R Z7137 u95 95),(R u65 Z207 65)⟩,⟨(R Z1153 u24 24),(R Z4740 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2026,Z5397,Z2026,Z2026⟩,⟨(R u53 Z2761 53),Z6430,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z509,Z3970,Z7287,Z509⟩,⟨(R Z1417 u32 32),(R Z4858 u78 78),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2263 u42 42),Z5572,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z3001 57),Z6732,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z663,(R Z4188 u86 86),(R Z7456 u95 95),Z663⟩,⟨Z1712,Z5003,Z1712,Z1712⟩,⟨Z2435,Z5844,Z2435,Z2435⟩,⟨(R u64 (R Z3285 u56 56) 64),(R Z6850 u95 95),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,Z7050,(R u65 Z28 65)⟩,⟨Z864,Z4520,Z7755,Z864⟩,⟨Z1948,(R Z5220 u87 87),Z1948,Z1948⟩,⟨Z2649,Z6214,Z2649,Z2649⟩⟩,⟨⟨Z251,Z3775,Z7175,Z251⟩,⟨(R u121 Z1280 121),(R (R Z4765 u78 78) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2068 120),Z5429,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6541,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z544,(R Z4030 u78 78),Z7327,Z544⟩,⟨Z1470,(R Z4896 u78 78),Z1470,Z1470⟩,⟨(R u106 Z2281 106),Z5679,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z3039 121),Z6759,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z708,(R Z4248 u87 87),Z7483,Z708⟩,⟨Z1770,Z5048,Z1770,Z1770⟩,⟨(R u64 Z2457 64),Z5954,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3355,(R Z6892 u95 95),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,Z7075,(R u4 (R u1 Z89 1) 4)⟩,⟨Z938,Z4656,(R Z7789 u95 95),Z938⟩,⟨Z1970,(R Z5284 u87 87),Z1970,Z1970⟩,⟨(R u120 Z2693 120),Z6286,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z329 u72 72),Z3800,Z7199,(R Z329 u72 72)⟩,⟨Z1331,(R Z4793 u78 78),Z1331,Z1331⟩,⟨(R u106 (R Z2186 u105 105) 106),Z5491,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z2920 57),(R Z6590 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4068,(R Z7367 u95 95),(R u68 Z581 68)⟩,⟨Z1508,(R Z4922 u87 87),Z1508,Z1508⟩,⟨Z2362,Z5720,Z2362,Z2362⟩,⟨(R Z3100 u128 128),(R Z6784 u95 95),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z724,Z4304,(R Z7535 u95 95),Z724⟩,⟨Z1815,(R Z5087 u86 86),Z1815,Z1815⟩,⟨(R u64 Z2473 64),Z6018,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3415,Z6922,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3671,Z7104,(R u4 Z157 4)⟩,⟨(R u4 Z990 4),Z4692,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2002,Z5326,Z2002,Z2002⟩,⟨(R u53 Z2736 53),Z6361,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3868,Z7245,(R u65 Z421 65)⟩,⟨Z1370,(R Z4821 u78 78),Z1370,Z1370⟩,⟨Z2220,Z5531,Z2220,Z2220⟩,⟨(R u57 Z2950 57),Z6666,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z639,(R Z4128 u86 86),Z7434,Z639⟩,⟨Z1568,Z4959,Z1568,Z1568⟩,⟨Z2409,Z5799,Z2409,Z2409⟩,⟨(R Z3209 u125 125),Z6813,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z752 u95 95),Z4364,(R Z7601 u95 95),(R Z752 u95 95)⟩,⟨(R u68 Z1853 68),(R Z5142 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2504 u128 128),Z6078,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3456,(R Z6962 u95 95),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,Z7028,(R u1 Z15 1)⟩,⟨(R u96 Z794 96),Z4486,(R Z7733 u95 95),(R u96 Z794 96)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5191 u86 86),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2608,Z6162,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z214 65),Z3726,(R Z7142 u95 95),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),(R Z4746 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,Z5402,Z2030,Z2030⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6494,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z517,(R (R Z3984 u78 78) u87 87),Z7296,Z517⟩,⟨(R u96 Z1421 96),(R Z4873 u78 78),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2267,Z5580,Z2267,Z2267⟩,⟨(R u57 Z3011 57),Z6738,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z667,(R Z4196 u87 87),Z7462,Z667⟩,⟨(R Z1738 u42 42),Z5022,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u109 Z2439 109),Z5851,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3321,(R Z6854 u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7057,(R u65 Z32 65)⟩,⟨Z888,Z4548,Z7760,Z888⟩,⟨Z1952,(R Z5233 u87 87),Z1952,Z1952⟩,⟨Z2662,Z6234,Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z280 u72 72) u78 78) u86 86),Z3782,Z7182,(R (R (R Z280 u72 72) u78 78) u86 86)⟩,⟨Z1300,(R (R Z4769 u78 78) u87 87),Z1300,Z1300⟩,⟨(R u106 Z2173 106),Z5449,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2844 117),Z6549,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4042 u78 78),Z7348,(R u4 Z551 4)⟩,⟨Z1479,(R Z4903 u78 78),Z1479,Z1479⟩,⟨Z2287,Z5691,Z2287,Z2287⟩,⟨Z3052,Z6765,Z3052,Z3052⟩⟩,⟨⟨Z712,Z4256,(R Z7492 u95 95),Z712⟩,⟨Z1789,Z5056,Z1789,Z1789⟩,⟨Z2461,Z5970,Z2461,Z2461⟩,⟨Z3373,Z6902,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,Z7079,(R u68 (R u65 Z115 65) 68)⟩,⟨Z943,Z4664,Z7810,Z943⟩,⟨Z1974,(R Z5297 u87 87),Z1974,Z1974⟩,⟨Z2700,Z6309,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z335 4),Z3806,(R Z7206 u95 95),(R u4 Z335 4)⟩,⟨Z1338,(R Z4798 u78 78),Z1338,Z1338⟩,⟨Z2193,Z5496,Z2193,Z2193⟩,⟨(R u57 Z2928 57),Z6610,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4096,Z7398,(R u68 Z589 68)⟩,⟨Z1518,(R Z4932 u87 87),Z1518,Z1518⟩,⟨(R u109 (R u106 Z2375 106) 109),Z5732,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨(R Z3104 u128 128),Z6788,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z730,Z4312,(R Z7579 u95 95),Z730⟩,⟨(R u4 Z1822 4),(R Z5099 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2482,Z6034,Z2482,Z2482⟩,⟨Z3422,Z6929,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3677,Z7121,(R u68 Z163 68)⟩,⟨(R u53 Z1038 53),Z4706,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2008,Z5338,Z2008,Z2008⟩,⟨(R u117 Z2741 117),Z6374,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z436 u105 105),Z3876,Z7253,(R Z436 u105 105)⟩,⟨Z1381,(R Z4842 u78 78),Z1381,Z1381⟩,⟨Z2225,Z5539,Z2225,Z2225⟩,⟨(R u121 Z2973 121),Z6690,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4142 u86 86),Z7440,(R u109 Z645 109)⟩,⟨Z1572,Z4965,Z1572,Z1572⟩,⟨Z2419,Z5805,Z2419,Z2419⟩,⟨(R u64 Z3221 64),Z6829,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z756 u95 95),Z4376,(R Z7688 u95 95),(R Z756 u95 95)⟩,⟨(R u68 Z1860 68),(R Z5159 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6094,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3464,Z6985,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,Z7039,(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4494,(R Z7737 u95 95),(R u1 Z814 1)⟩,⟨Z1931,(R Z5201 u87 87),Z1931,Z1931⟩,⟨Z2613,Z6182,Z2613,Z2613⟩⟩,⟨⟨Z228,Z3732,Z7154,Z228⟩,⟨(R u121 Z1265 121),(R (R (R Z4751 u78 78) u86 86) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2055 u56 56),Z5410,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2787 117),Z6510,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z526,(R Z3992 u78 78),Z7302,Z526⟩,⟨Z1430,(R Z4884 u78 78),Z1430,Z1430⟩,⟨(R u106 Z2271 106),Z5654,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3015 57),Z6743,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z671,(R Z4212 u87 87),Z7470,Z671⟩,⟨Z1744,Z5036,Z1744,Z1744⟩,⟨(R u109 Z2443 109),Z5861,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3331,Z6871,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3583,Z7063,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z914 u84 84),Z4604,Z7766,(R Z914 u84 84)⟩,⟨Z1959,(R Z5255 u87 87),Z1959,Z1959⟩,⟨Z2668,Z6253,Z2668,Z2668⟩⟩,⟨⟨Z296,Z3787,Z7186,Z296⟩,⟨Z1311,(R (R Z4777 u78 78) u87 87),Z1311,Z1311⟩,⟨(R u106 Z2177 106),Z5457,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u120 (R u88 Z2895 88) 120),Z6557,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4052 u86 86),Z7357,(R u4 Z560 4)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4909 u86 86),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u109 Z2330 109),Z5699,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3072,(R Z6770 u95 95),Z3072,Z3072⟩⟩,⟨⟨Z716,Z4272,(R Z7513 u95 95),Z716⟩,⟨Z1796,(R (R Z5067 u86 86) u87 87),Z1796,Z1796⟩,⟨Z2465,Z5989,Z2465,Z2465⟩,⟨Z3382,(R Z6908 u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3641,Z7085,(R u4 Z144 4)⟩,⟨(R Z967 u84 84),Z4672,Z7834,(R Z967 u84 84)⟩,⟨Z1982,(R Z5306 u87 87),Z1982,Z1982⟩,⟨(R u120 Z2709 120),Z6322,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3830,Z7221,(R u4 Z347 4)⟩,⟨Z1346,(R Z4808 u78 78),Z1346,Z1346⟩,⟨Z2199,Z5502,Z2199,Z2199⟩,⟨(R u121 Z2934 121),Z6630,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,Z4112,Z7405,Z599⟩,⟨(R u96 Z1530 96),Z4937,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u109 (R u106 Z2380 106) 109),Z5737,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3158,Z6793,Z3158,Z3158⟩⟩,⟨⟨Z735,Z4328,Z7585,Z735⟩,⟨(R u4 Z1831 4),(R Z5110 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2489,Z6050,Z2489,Z2489⟩,⟨Z3428,(R Z6937 u95 95),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u84 84),Z3683,Z7125,(R (R (R u68 Z174 68) u72 72) u84 84)⟩,⟨Z1093,Z4726,Z1093,Z1093⟩,⟨Z2014,Z5362,Z2014,Z2014⟩,⟨(R u117 Z2747 117),Z6394,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3880,(R Z7260 u95 95),(R Z464 u42 42)⟩,⟨(R Z1390 u95 95),(R Z4847 u78 78),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2235,Z5554,Z2235,Z2235⟩,⟨(R u121 Z2977 121),Z6716,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z655,(R Z4166 u86 86),Z7447,Z655⟩,⟨(R u96 (R u88 Z1646 88) 96),Z4976,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2426,Z5810,Z2426,Z2426⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z6836,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z760,Z4396,Z7695,Z760⟩,⟨Z1865,(R Z5172 u86 86),Z1865,Z1865⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6114,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,Z6997,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,(R Z7044 u95 95),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z4506,Z7749,(R u65 Z849 65)⟩,⟨Z1939,(R Z5208 u87 87),Z1939,Z1939⟩,⟨Z2639,(R Z6198 u95 95),Z2639,Z2639⟩⟩,⟨⟨Z243,Z3758,Z7165,Z243⟩,⟨(R u121 Z1274 121),(R (R Z4756 u78 78) u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2061,Z5417,Z2061,Z2061⟩,⟨(R u53 Z2819 53),Z6526,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z538,(R Z4008 u78 78),Z7310,Z538⟩,⟨(R Z1444 u84 84),(R Z4891 u78 78),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2275,Z5673,Z2275,Z2275⟩,⟨(R u121 Z3029 121),Z6749,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z677,(R Z4236 u87 87),Z7476,Z677⟩,⟨(R u106 Z1752 106),Z5041,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2447,Z5868,Z2447,Z2447⟩,⟨Z3341,Z6881,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,Z7069,(R u68 (R u65 Z63 65) 68)⟩,⟨Z922,Z4620,(R Z7782 u95 95),Z922⟩,⟨Z1965,(R Z5266 u87 87),Z1965,Z1965⟩,⟨(R Z2689 u56 56),Z6270,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z304,Z3794,(R Z7193 u95 95),Z304⟩,⟨Z1320,(R (R Z4782 u78 78) u87 87),Z1320,Z1320⟩,⟨(R u106 Z2182 106),Z5476,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u120 (R u88 Z2904 88) 120),(R Z6570 u95 95),(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨(R u4 Z566 4),Z4060,(R Z7363 u95 95),(R u4 Z566 4)⟩,⟨Z1500,(R Z4918 u86 86),Z1500,Z1500⟩,⟨(R (R u109 Z2345 109) u125 125),Z5706,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3092,Z6776,Z3092,Z3092⟩⟩,⟨⟨Z720,Z4288,Z7526,Z720⟩,⟨Z1803,(R Z5074 u86 86),Z1803,Z1803⟩,⟨Z2469,Z6002,Z2469,Z2469⟩,⟨Z3388,Z6913,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,Z7097,(R u4 Z153 4)⟩,⟨(R u4 Z978 4),Z4683,Z7844,(R u4 Z978 4)⟩,⟨Z1990,Z5320,Z1990,Z1990⟩,⟨(R u53 Z2728 53),Z6338,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3854,Z7238,(R u1 Z392 1)⟩,⟨Z1358,(R Z4815 u78 78),Z1358,Z1358⟩,⟨Z2210,Z5525,Z2210,Z2210⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z6646,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R Z621 u45 45),Z4120,(R Z7414 u95 95),(R Z621 u45 45)⟩,⟨Z1564,Z4950,Z1564,Z1564⟩,⟨Z2401,Z5751,Z2401,Z2401⟩,⟨(R (R Z3205 u125 125) u128 128),Z6798,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z742,Z4350,(R Z7597 u95 95),Z742⟩,⟨(R u4 Z1837 4),(R Z5129 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2498,(R Z6065 u95 95),Z2498,Z2498⟩,⟨Z3445,Z6943,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3690,Z7132,(R u1 Z182 1)⟩,⟨Z1101,(R (R Z4734 u78 78) u87 87),Z1101,Z1101⟩,⟨Z2021,Z5383,Z2021,Z2021⟩,⟨Z2753,(R Z6414 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u106 Z482 106),Z3884,Z7275,(R u106 Z482 106)⟩,⟨Z1394,(R Z4853 u78 78),Z1394,Z1394⟩,⟨(R Z2239 u105 105),Z5567,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u121 Z2981 121),(R Z6722 u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z659,(R Z4180 u86 86),Z7451,Z659⟩,⟨(R u1 Z1672 1),Z4995,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2431 109),Z5838,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R u64 Z3265 64),Z6844,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z779 u32 32),Z4410,(R Z7701 u95 95),(R Z779 u32 32)⟩,⟨(R u117 Z1900 117),(R Z5178 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2576,Z6130,Z2576,Z2576⟩,⟨Z3475,(R Z7006 u95 95),Z3475,Z3475⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40633 ok40633)
