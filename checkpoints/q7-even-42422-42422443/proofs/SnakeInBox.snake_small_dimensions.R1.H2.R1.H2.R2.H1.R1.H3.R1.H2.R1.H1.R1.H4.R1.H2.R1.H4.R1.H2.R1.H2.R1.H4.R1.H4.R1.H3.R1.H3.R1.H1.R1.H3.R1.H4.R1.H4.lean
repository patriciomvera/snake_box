import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38748 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 66528440295513) (lf 5903651734897633214476) (lf 90117)) (node (lf 88521357615247) (lf 131950455947292) (lf 8560181047596826542106) (lf 88521357615247)) (node (lf 105015911276699) (lf 1035945568885194780) (lf 105015911276699) (lf 105015911276699)) (node (lf 1818826) (lf 1026938369496236096) (lf 1818826) (lf 1818826))) (node (node (lf 1384601) (lf 1157564759124410608) (lf 8559964868217642598414) (lf 1384601)) (node (lf 125906229469349) (lf 1026919680013271092) (lf 1153049058693939232) (lf 125906229469349)) (node (lf 13356277955) (lf 8486529181489698734110) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 9372063007504822370404) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288604689) (lf 3277113) (lf 1044913185855602702) (lf 3288604689)) (node (lf 97318390292645) (lf 1135020364721520718) (lf 7674737355146901635140) (lf 97318390292645)) (node (lf 13893198019) (lf 9298194935630231552044) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 1022418280549646358) (lf 1958125) (lf 1958125))) (node (node (lf 14563877015) (lf 3441003) (lf 6493974572352735019030) (lf 14563877015)) (node (lf 12148170899) (lf 1026915279751708700) (lf 12148170899) (lf 12148170899)) (node (lf 12396716465226540220432) (lf 1144013269854847028) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 141303419347177) (lf 1022425979412856888) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1138823) (lf 136905641238745) (lf 1153009474932572172) (lf 1138823)) (node (lf 122606218043535) (lf 963857187447488517) (lf 7674593220167616217120) (lf 122606218043535)) (node (lf 4362510381) (lf 1144046255204073500) (lf 4362510381) (lf 4362510381)) (node (lf 1827031) (lf 1135039055815114816) (lf 1827031) (lf 1827031))) (node (node (lf 13624270987) (lf 3326221) (lf 7231844330904412749838) (lf 13624270987)) (node (lf 127005338427555) (lf 1080966174210916410) (lf 7010591507102250238000) (lf 127005338427555)) (node (lf 1630279) (lf 8412499018511429255212) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1022408384273760268) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 3342661) (lf 6051252713483388846100) (lf 1812111379)) (node (lf 25841409253391) (lf 1080989263820882020) (lf 972886377337913414) (lf 25841409253391)) (node (lf 130306155323589) (lf 837765192497971246) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501029) (lf 1022431474957811738) (lf 8389501029) (lf 8389501029))) (node (node (lf 12550627475) (lf 3187075) (lf 7010555464011580047382) (lf 12550627475)) (node (lf 1098979476296319140) (lf 1135002771930857500) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564237461) (lf 9298276004821570879540) (lf 14564237461) (lf 14564237461)) (node (lf 974965) (lf 124807858061382) (lf 974965) (lf 974965)))) (node (node (node (lf 1155205) (lf 8389566557) (lf 891789698207891468) (lf 1155205)) (node (lf 10625473221738958618640) (lf 918828890909671468) (lf 8191183119025716002848) (lf 10625473221738958618640)) (node (lf 35738356146207) (lf 9371729702649489375262) (lf 35738356146207) (lf 35738356146207)) (node (lf 140202699579599) (lf 9298194953222417596492) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 7527046280383705464964) (lf 3293463) (lf 7674638246268285353998) (lf 7527046280383705464964)) (node (lf 11879653543) (lf 131948912050181) (lf 1153029268558086192) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 8486340038001930223660) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 1022407284896333838) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268876947) (lf 3244369) (lf 792714904452071444) (lf 10268876947)) (node (lf 7010555477762724118670) (lf 1135039055815114757) (lf 140751984623704) (lf 7010555477762724118670)) (node (lf 52232104534087) (lf 1135002771931004974) (lf 52232104534087) (lf 52232104534087)) (node (lf 1957999) (lf 1022439171941974048) (lf 1957999) (lf 1957999))) (node (node (lf 2214830093) (lf 126452897726469) (lf 8191246163922941165590) (lf 2214830093)) (node (lf 16577454247) (lf 963872580610506780) (lf 16577454247) (lf 16577454247)) (node (lf 52232641372183) (lf 9298077849736501100602) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131061) (lf 1044959923018727518) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 335889) (lf 141304358953183) (lf 666610816350584846) (lf 335889)) (node (lf 8338730055520019054755) (lf 1080959577006932014) (lf 8560181050895361425440) (lf 8338730055520019054755)) (node (lf 140200551768223) (lf 1080950779504230430) (lf 140200551768223) (lf 140200551768223)) (node (lf 140752388292768) (lf 9298276019115222040654) (lf 140752388292768) (lf 140752388292768))) (node (node (lf 113810124955787) (lf 3326245) (lf 7674728318260832927758) (lf 113810124955787)) (node (lf 12550774955) (lf 1026932874152804428) (lf 8191246182614638837816) (lf 12550774955)) (node (lf 13490512069) (lf 8855355984270085161004) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803301) (lf 1022405086275698708) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14429708439) (lf 3244383) (lf 140747421220884) (lf 14429708439)) (node (lf 91882494649641645491159056) (lf 918821190502694940) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 131406606491847) (lf 9298239972726016966702) (lf 131406606491847) (lf 131406606491847)) (node (lf 16040911023) (lf 1022431475763118118) (lf 16040911023) (lf 16040911023))) (node (node (lf 52229017165839) (lf 112159112134684) (lf 6493974574551758274586) (lf 52229017165839)) (node (lf 11511308765289616048152) (lf 927853678659469340) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882121) (lf 9372080998813587701818) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 155655) (lf 13872496543863466164280) (lf 693631314603229196) (lf 155655)) (node (lf 105014166282391) (lf 136348502523932) (lf 8560226083593100328986) (lf 105014166282391)) (node (lf 102816283967642) (lf 1144031961552699420) (lf 102816283967642) (lf 102816283967642)) (node (lf 14899822746) (lf 1135024762163740736) (lf 14899822746) (lf 14899822746))) (node (node (lf 1138699) (lf 3383707) (lf 6789095451536813932558) (lf 1138699)) (node (lf 8412526037914533249156) (lf 1080962874132037639) (lf 828752497564123172) (lf 8412526037914533249156)) (node (lf 55530505183301) (lf 9150620975343705309214) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229124) (lf 9298276032309361573990) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10805715087) (lf 3277117) (lf 1153049057485979662) (lf 10805715087)) (node (lf 130304007577765) (lf 1026938371710943318) (lf 8191291225207982391364) (lf 130304007577765)) (node (lf 1663115) (lf 9372026947921477763116) (lf 1663115) (lf 1663115)) (node (lf 1958115) (lf 1022435872735952918) (lf 1958115) (lf 1958115))) (node (node (lf 12416458905) (lf 3408241) (lf 7305631311597431685142) (lf 12416458905)) (node (lf 12550824099) (lf 1135001672419213340) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595533) (lf 8855364995867386429492) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347121) (lf 1044959920468590648) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1204363) (lf 141303956054201) (lf 6789194529629104635916) (lf 1204363)) (node (lf 8191075032088930599054) (lf 1080950780913909790) (lf 7010555469509138186272) (lf 8191075032088930599054)) (node (lf 8389140525) (lf 6420241643651337650206) (lf 8389140525) (lf 8389140525)) (node (lf 14967038159) (lf 1144052852273938496) (lf 14967038159) (lf 14967038159))) (node (node (lf 1155085) (lf 3260687) (lf 720654011879129102) (lf 1155085)) (node (lf 1384489) (lf 112155286831109) (lf 8191183127821809025072) (lf 1384489)) (node (lf 47834057990211) (lf 9371729710346070769708) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870068535266394278) (lf 1022424876948422668) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10134659219) (lf 3260743) (lf 7010483405318030360596) (lf 10134659219)) (node (lf 91277957943849737030778894) (lf 1135032458745249797) (lf 140750776664134) (lf 91277957943849737030778894)) (node (lf 1062963875027697860) (lf 8412553062806469427246) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389500973) (lf 1022407286104293408) (lf 8389500973) (lf 8389500973))) (node (node (lf 18143888236557) (lf 3416479) (lf 7674674279463350894614) (lf 18143888236557)) (node (lf 1098979476296204436) (lf 918833285130780700) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14497120404) (lf 963872580610555962) (lf 14497120404) (lf 14497120404)) (node (lf 811059) (lf 1022435876628267088) (lf 811059) (lf 811059)))) (node (node (node (lf 1105927) (lf 140754468897004) (lf 8560226075896518934540) (lf 1105927)) (node (lf 10625612834976674545680) (lf 1080958476085460999) (lf 7674701306558673305632) (lf 10625612834976674545680)) (node (lf 69823216705583) (lf 9297969747952281223198) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967054545) (lf 9372081008709192351820) (lf 14967054545) (lf 14967054545))) (node (node (lf 25840603766799) (lf 3277083) (lf 1153018271159943182) (lf 25840603766799)) (node (lf 12416524453) (lf 136348502523968) (lf 936845485690978352) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 9371783753541599313964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 1022421578547707918) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1237015) (lf 3424599) (lf 828743701471100948) (lf 1237015)) (node (lf 8781505959783715618958) (lf 1144046255808168048) (lf 1153049062854688862) (lf 8781505959783715618958)) (node (lf 100949364644900102929465358) (lf 8486430111093989425198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 1022413883442593828) (lf 7584210991) (lf 7584210991))) (node (node (lf 51129237020685) (lf 94566925828124) (lf 8191291199919214952470) (lf 51129237020685)) (node (lf 1107989974287270054) (lf 1116994970222805020) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610110881943) (lf 9298086856935755857978) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980582645) (lf 5682236762817187397644) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 79791760605869320014184452) (lf 1153061708850118846) (lf 5682272792713718054926) (lf 79791760605869320014184452)) (node (lf 55528894308389) (lf 1144009971790233646) (lf 8191291205416773091360) (lf 55528894308389)) (node (lf 4362592289) (lf 9150503881753393463326) (lf 4362592289) (lf 4362592289)) (node (lf 843875) (lf 9298194958719975735382) (lf 843875) (lf 843875))) (node (node (lf 7600770206283894702214) (lf 3309863) (lf 8191246159524894654478) (lf 7600770206283894702214)) (node (lf 11745452171) (lf 1117004866700378188) (lf 1044936275599786040) (lf 11745452171)) (node (lf 14027399365) (lf 8412643133699505373228) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899561) (lf 1022418280415428628) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2214797335) (lf 3375461) (lf 5903651740395191353366) (lf 2214797335)) (node (lf 132503030849709) (lf 1035914782559158300) (lf 132503030849709) (lf 132503030849709)) (node (lf 8191291231262545068174) (lf 837768491032854580) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762097385646) (lf 1022418282294476848) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 52228882915351) (lf 113258757996572) (lf 7305631313796454940698) (lf 52228882915351)) (node (lf 12416622745) (lf 1080976068271767580) (lf 12416622745) (lf 12416622745)) (node (lf 12691900403601495359512) (lf 1035940071326974016) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986798679) (lf 8559955859918876213260) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 548875) (lf 141303956300009) (lf 6789122472035066576908) (lf 548875)) (node (lf 122608365609119) (lf 139646903238684) (lf 999883785980575770) (lf 122608365609119)) (node (lf 4362559517) (lf 1135032458745249820) (lf 4362559517) (lf 4362559517)) (node (lf 1826911) (lf 1117018059967332416) (lf 1826911) (lf 1826911))) (node (node (lf 5033271307) (lf 3260681) (lf 7674539167076483022862) (lf 5033271307)) (node (lf 88859811084653856798556166) (lf 1135006071070359604) (lf 6789194543922755797030) (lf 88859811084653856798556166)) (node (lf 11953940561512800755716) (lf 9298275992726942973982) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074083391570215076) (lf 9372081028500401651824) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879456909) (lf 3440961) (lf 7969669061156398088212) (lf 11879456909)) (node (lf 8707655931444491223180) (lf 1080981567373705302) (lf 999906875724759108) (lf 8707655931444491223180)) (node (lf 59929625501773) (lf 810743594733699118) (lf 59929625501773) (lf 59929625501773)) (node (lf 1859755) (lf 140752723296278) (lf 1859755) (lf 1859755))) (node (node (lf 1269787) (lf 3506545) (lf 8191075027137100775446) (lf 1269787)) (node (lf 3825639445) (lf 95661806960668) (lf 3825639445) (lf 3825639445)) (node (lf 14027432137) (lf 9150611980239078457396) (lf 14027432137) (lf 14027432137)) (node (lf 132506789224625) (lf 1044959920871243838) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1597587) (lf 9445854497302812229816) (lf 1153018271025725452) (lf 1597587)) (node (lf 1318945) (lf 1134993975837704199) (lf 8191147090228696973344) (lf 1318945)) (node (lf 8389042205) (lf 9150359766565317345310) (lf 8389042205) (lf 8389042205)) (node (lf 14966972575) (lf 9371873843126332932172) (lf 14966972575) (lf 14966972575))) (node (node (lf 81000834017446539126980612) (lf 3227925) (lf 8191093037137563779086) (lf 81000834017446539126980612)) (node (lf 7046766631) (lf 113258757996608) (lf 7305766433879904206896) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 8855247897879028072492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 124803965747212) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3391821) (lf 720657310414012436) (lf 12013723795)) (node (lf 97318524477583) (lf 1080990361923141637) (lf 8560262142076933308496) (lf 97318524477583)) (node (lf 1062963875027648652) (lf 9371783754641110941742) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175177933) (lf 1022418281220735008) (lf 16175177933) (lf 16175177933))) (node (node (lf 1946378261) (lf 3383707) (lf 1153022669743390742) (lf 1946378261)) (node (lf 12819308695) (lf 1035926877187244060) (lf 12819308695) (lf 12819308695)) (node (lf 1761367) (lf 1116994970222854202) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 140752723771472) (lf 2007219) (lf 2007219)))) (node (node (node (lf 581639) (lf 2089087) (lf 999876089399181324) (lf 581639)) (node (lf 1335331) (lf 1135001673158066220) (lf 1153025968949411872) (lf 1335331)) (node (lf 12819325087) (lf 8855274911780210950174) (lf 12819325087) (lf 12819325087)) (node (lf 14966988961) (lf 9150548944137946316878) (lf 14966988961) (lf 14966988961))) (node (node (lf 43433863667727) (lf 3244321) (lf 8191183109130111352846) (lf 43433863667727)) (node (lf 15637881001) (lf 139646432968709) (lf 1044931877553274928) (lf 15637881001)) (node (lf 5973286983) (lf 1026915279751872556) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205487591464) (lf 1022435872199081998) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 84023517438318590189256710) (lf 3277145) (lf 1153030366190682132) (lf 84023517438318590189256710)) (node (lf 35737416622125) (lf 1144052852273938437) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609573945543) (lf 8486529190285791756334) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523735087) (lf 1022435873675477028) (lf 8523735087) (lf 8523735087))) (node (node (lf 18144022454295) (lf 98959536390149) (lf 8191327228716233981974) (lf 18144022454295)) (node (lf 1107989973884518550) (lf 113254932676636) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122609976533143) (lf 9298122885732774887482) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 7674485122781442850828) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1646727) (lf 17249067261) (lf 6789077437138304417806) (lf 1646727)) (node (lf 88255274414891845003001860) (lf 98964972503092) (lf 8191327234213792120864) (lf 88255274414891845003001860)) (node (lf 4362543153) (lf 9150512888952648220702) (lf 4362543153) (lf 4362543153)) (node (lf 1859779) (lf 9372081014206750490710) (lf 1859779) (lf 1859779))) (node (node (lf 1187857) (lf 3457327) (lf 936826793993306126) (lf 1187857)) (node (lf 26941055131685) (lf 1144026464464650316) (lf 1153030369009254462) (lf 26941055131685)) (node (lf 15638077641) (lf 9371873825534146887724) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063144) (lf 1022431474555158548) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3825410069) (lf 3359079) (lf 7231817313704694988822) (lf 3825410069)) (node (lf 1080961229026328744) (lf 1144001175226662940) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8781650092016033906830) (lf 918833285130879028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992432) (lf 1022435874480783408) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 52228882882575) (lf 125353251864604) (lf 8191075029336124031002) (lf 52228882882575)) (node (lf 136901614280873) (lf 963883575726948380) (lf 136901614280873) (lf 136901614280873)) (node (lf 16711885015) (lf 1144026463994478656) (lf 16711885015) (lf 16711885015)) (node (lf 2040055) (lf 7010438364923710062604) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 1138821) (lf 136905775456441) (lf 7969714092754625363980) (lf 1138821)) (node (lf 105014032031887) (lf 86865713807365) (lf 1153049058291286042) (lf 105014032031887)) (node (lf 8389091381) (lf 1135033558256893980) (lf 8389091381) (lf 8389091381)) (node (lf 69825364353055) (lf 1117019159478976576) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 11476770955) (lf 3195149) (lf 1153006176531857422) (lf 11476770955)) (node (lf 11745435815) (lf 102263507386426) (lf 1153018272770555942) (lf 11745435815)) (node (lf 13758963909) (lf 783720897457799212) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798886) (lf 1022399588180606988) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027202705) (lf 3195205) (lf 5903651739295679725588) (lf 14027202705)) (node (lf 1433647) (lf 1135024762902249558) (lf 7969930297422576746566) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 8855247898978539700270) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194661) (lf 1022413882771505178) (lf 7584194661) (lf 7584194661))) (node (node (lf 10671579283) (lf 3408249) (lf 6789149499130388987926) (lf 10671579283)) (node (lf 101716973740181) (lf 1026916379263352860) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948553) (lf 9371981916323250487348) (lf 16174948553) (lf 16174948553)) (node (lf 8892402629997261095088) (lf 1044959921273897028) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 106501) (lf 1024123) (lf 855760901188861964) (lf 106501)) (node (lf 35736342749201) (lf 810742499852582956) (lf 7305739403486046912544) (lf 35736342749201)) (node (lf 1564735) (lf 783713200876404766) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 9150611993433217990732) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552835723) (lf 3162391) (lf 1153012773601722382) (lf 112711552835723)) (node (lf 3825606697) (lf 125353386082368) (lf 8191210149419573297200) (lf 3825606697)) (node (lf 118211393151171) (lf 837764092986343468) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273498665) (lf 1022398488803180558) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83417800140907063963435012) (lf 3457359) (lf 738671708923527188) (lf 83417800140907063963435012)) (node (lf 96218744414351) (lf 1135033558256893957) (lf 140751447752784) (lf 96218744414351)) (node (lf 44535523139599) (lf 1026916379263500334) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906676909) (lf 1022425977802244128) (lf 15906676909) (lf 15906676909))) (node (node (lf 6241361947) (lf 3506559) (lf 7674728322658879438870) (lf 6241361947)) (node (lf 16577405079) (lf 1144013269854748700) (lf 16577405079) (lf 16577405079)) (node (lf 52232775720983) (lf 7896125300132025040954) (lf 52232775720983) (lf 52232775720983)) (node (lf 135256306630834) (lf 140752723837016) (lf 135256306630834) (lf 135256306630834)))) (node (node (node (lf 1630343) (lf 14093884496544902398014) (lf 1153049057351761932) (lf 1630343)) (node (lf 11208532131) (lf 810743599498428462) (lf 7674737335355692335136) (lf 11208532131)) (node (lf 140200551866527) (lf 927828389891932190) (lf 140200551866527) (lf 140200551866527)) (node (lf 17248755873) (lf 9298194954321929224270) (lf 17248755873) (lf 17248755873))) (node (node (lf 81605370723245044590043142) (lf 3195173) (lf 855762000700489742) (lf 81605370723245044590043142)) (node (lf 3959808043) (lf 927853682350473292) (lf 8560145035292481929272) (lf 3959808043)) (node (lf 7047028805) (lf 1135001672419377196) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803303) (lf 1044959917650018318) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14429659287) (lf 3244381) (lf 972858889547218964) (lf 14429659287)) (node (lf 62126769446957) (lf 783713199668314140) (lf 62126769446957) (lf 62126769446957)) (node (lf 131405666967695) (lf 9371972905825460846638) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 1022413883576811558) (lf 16175194319) (lf 16175194319))) (node (node (lf 18144022421519) (lf 102263507337244) (lf 140747555438614) (lf 18144022421519)) (node (lf 66524816023593) (lf 131948912050204) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568621101206) (lf 9298239979323086733370) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16443547829) (lf 5682263784414951669772) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1646725) (lf 141304224751857) (lf 7674521152677973508110) (lf 1646725)) (node (lf 125905692565667) (lf 927840488345157684) (lf 1044923081460252704) (lf 125905692565667)) (node (lf 11806208975238511067168) (lf 8855401012569777553438) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 107598678076773038304280644) (lf 9371981942711529554020) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5435957263) (lf 3260721) (lf 972855591012335630) (lf 5435957263)) (node (lf 26941055082509) (lf 1080977169192976462) (lf 999903577189875774) (lf 26941055082509)) (node (lf 13893214411) (lf 9150611975841031946284) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052578913616040) (lf 1022401787874983958) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5973155865) (lf 3211625) (lf 8191048005539336503318) (lf 5973155865)) (node (lf 3959857203) (lf 94562295316508) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434513) (lf 1035926877187342388) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074417) (lf 140749300326448) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86441664369572614550798350) (lf 126450682527751) (lf 828747000005984282) (lf 86441664369572614550798350)) (node (lf 4228341811) (lf 1117005965339246620) (lf 4228341811) (lf 4228341811)) (node (lf 1777817) (lf 1080977167783411776) (lf 1777817) (lf 1777817)) (node (lf 16577781975) (lf 675616916093714444) (lf 16577781975) (lf 16577781975)))))) (node (node (node (node (node (lf 155653) (lf 66528306077785) (lf 6789095450437302304780) (lf 155653)) (node (lf 105014166282395) (lf 136347495137285) (lf 1153030366593335322) (lf 105014166282395)) (node (lf 105015911211163) (lf 1080981565829988380) (lf 105015911211163) (lf 105015911211163)) (node (lf 1818778) (lf 1035945568885194816) (lf 1818778) (lf 1818778))) (node (node (lf 1646745) (lf 3162371) (lf 1153003977508569102) (lf 1646745)) (node (lf 125906229502117) (lf 1026919677798285319) (lf 6789194542823244169252) (lf 125906229502117)) (node (lf 13624729795) (lf 8855464062964560855070) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132901) (lf 9372081021903331885156) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5436088337) (lf 3309881) (lf 140747018567694) (lf 5436088337)) (node (lf 97318390292621) (lf 1135020364855738446) (lf 8191246189211708604484) (lf 97318390292621)) (node (lf 1695947) (lf 9371981911925203976236) (lf 1695947) (lf 1695947)) (node (lf 1941731) (lf 1022424877619511318) (lf 1941731) (lf 1941731))) (node (node (lf 10805780629) (lf 3457387) (lf 6789122477532624715798) (lf 10805780629)) (node (lf 1532083) (lf 1035922479140667420) (lf 1532083) (lf 1532083)) (node (lf 12396716465226540187664) (lf 7896125296833490157620) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507057856721) (lf 1022431476971077688) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1204359) (lf 136905641238713) (lf 7010501415318493364236) (lf 1204359)) (node (lf 122608365592727) (lf 963857190736281630) (lf 747685505248051232) (lf 122608365592727)) (node (lf 4362510365) (lf 1135043453861691420) (lf 4362510365) (lf 4362510365)) (node (lf 1827023) (lf 1144046255204073536) (lf 1827023) (lf 1827023))) (node (node (lf 11476885643) (lf 3162383) (lf 7305631307199385174030) (lf 11476885643)) (node (lf 15503515811) (lf 1135009369000722437) (lf 7674674293757002055728) (lf 15503515811)) (node (lf 47834058006599) (lf 8855220876281263800364) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 1022413881831981068) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812127763) (lf 3162439) (lf 6125039689778361270292) (lf 1812127763)) (node (lf 34637770711055) (lf 1080989262411497479) (lf 8560262136579375169606) (lf 34637770711055)) (node (lf 114912724033677) (lf 7527109347266800336942) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 1022435873004388378) (lf 7315693645) (lf 7315693645))) (node (node (lf 12550627467) (lf 3219847) (lf 792716003963699222) (lf 12550627467)) (node (lf 1098979476296319124) (lf 1144009971319816220) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16443449493) (lf 9372080995515052818484) (lf 16443449493) (lf 16443449493)) (node (lf 958563) (lf 1022439174492110918) (lf 958563) (lf 958563)))) (node (node (node (lf 1220741) (lf 8389501021) (lf 1153030365653811212) (lf 1220741)) (node (lf 10625612834976808796184) (lf 1026915282100977708) (lf 8560118000500578123808) (lf 10625612834976808796184)) (node (lf 69823350956079) (lf 810734798640676894) (lf 69823350956079) (lf 69823350956079)) (node (lf 122609976598687) (lf 9298239989218691383372) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 918828891447050372) (lf 3326231) (lf 792711605917188110) (lf 918828891447050372)) (node (lf 12416524455) (lf 131950321729600) (lf 7674737344151785357360) (lf 12416524455)) (node (lf 8486430125394151096454) (lf 8855274919476792344620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227529) (lf 1022408384407977998) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12147925139) (lf 3260753) (lf 1153018271562596372) (lf 12147925139)) (node (lf 8781505959783715651750) (lf 1135039056419192944) (lf 1153043564893814872) (lf 8781505959783715651750)) (node (lf 52232104534031) (lf 1144009971319963694) (lf 52232104534031) (lf 52232104534031)) (node (lf 7584211047) (lf 1044959918857977888) (lf 7584211047) (lf 7584211047))) (node (node (lf 51129505521677) (lf 131950455947269) (lf 1153030366324899862) (lf 51129505521677)) (node (lf 16577454231) (lf 1026922976333217820) (lf 16577454231) (lf 16577454231)) (node (lf 103367511432038939215151174) (lf 9371864826031473524794) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566565) (lf 140753059471464) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 598033) (lf 141304358953151) (lf 8191020979543525720078) (lf 598033)) (node (lf 1351717) (lf 1135002771930857477) (lf 1153030366995988512) (lf 1351717)) (node (lf 1144019321196232862) (lf 1116979577060065310) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140752388227232) (lf 9372081009808703979598) (lf 140752388227232) (lf 140752388227232))) (node (node (lf 113811198697611) (lf 3162407) (lf 8191237152325639897102) (lf 113811198697611)) (node (lf 11611234443) (lf 1035940071326973957) (lf 1153030368606601272) (lf 11611234443)) (node (lf 14027399367) (lf 9150503889449974857772) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 1022407285298987028) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 8560289130689348747284) (lf 7895918115861830975622)) (node (lf 91882494649641645356941328) (lf 927828389891653660) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 122609439662223) (lf 9372026949020989390894) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718415) (lf 1022435873809694758) (lf 17114718415) (lf 17114718415))) (node (node (lf 52231030448159) (lf 112159246352412) (lf 6789122479731647971354) (lf 52231030448159)) (node (lf 11511308769138242289688) (lf 963882476215304220) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 66526426882073) (lf 927853678659469376) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 548871) (lf 13872496543863466033208) (lf 8191048000041778364428) (lf 548871)) (node (lf 122606352326807) (lf 138546786828293) (lf 1153035864151556122) (lf 122606352326807)) (node (lf 855786745484361882) (lf 1035953265466703900) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718491165) (lf 1144031961552699456) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 1006739467) (lf 3178761) (lf 7010456380421731205134) (lf 1006739467)) (node (lf 8412526040113757855876) (lf 1116991672560844852) (lf 1153022670682914852) (lf 8412526040113757855876)) (node (lf 11953832472922519257092) (lf 9298194927933650157598) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074085041039229092) (lf 9372063008604333998182) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11879456911) (lf 3309885) (lf 5903633724897170210836) (lf 11879456911)) (node (lf 130304007577741) (lf 1035945568885194757) (lf 8560226106682844512324) (lf 130304007577741)) (node (lf 1679437) (lf 9372062976718496792620) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 124804636835862) (lf 1958091) (lf 1958091))) (node (node (lf 14563942553) (lf 3441009) (lf 7674566193072293806102) (lf 14563942553)) (node (lf 12550824083) (lf 1144008871808172060) (lf 12550824083) (lf 12550824083)) (node (lf 14027448521) (lf 9298086853637220974644) (lf 14027448521) (lf 14027448521)) (node (lf 132507057660081) (lf 140752723574840) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1335435) (lf 136904835801273) (lf 7010555458514021908492) (lf 1335435)) (node (lf 8191210140627843104918) (lf 1080950781048127518) (lf 7674638256163890004000) (lf 8191210140627843104918)) (node (lf 8389140509) (lf 6862963501421172195358) (lf 8389140509) (lf 8389140509)) (node (lf 17114587351) (lf 8412643151291691417676) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217805837) (lf 3293455) (lf 8191075022739054264334) (lf 42334217805837)) (node (lf 2751782949) (lf 112159112134720) (lf 8560118009296671146032) (lf 2751782949)) (node (lf 56630687948871) (lf 6862999537914772619308) (lf 56630687948871) (lf 56630687948871)) (node (lf 8781695141208057757862) (lf 1022425976460066828) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10403094675) (lf 3293511) (lf 7305631310497920057364) (lf 10403094675)) (node (lf 105015240155307) (lf 1135032459349426276) (lf 1153043563685855302) (lf 105015240155307)) (node (lf 936861435992506508) (lf 8855274920576303972398) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315497005) (lf 1022408385615937568) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214830107) (lf 3441021) (lf 7969822184643240591382) (lf 2214830107)) (node (lf 12819308723) (lf 927840484519739420) (lf 12819308723) (lf 12819308723)) (node (lf 16376332436) (lf 1026922976333267002) (lf 16376332436) (lf 16376332436)) (node (lf 111830139851395718072385586) (lf 124808529150032) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 122887) (lf 17181942004) (lf 1153035863212032012) (lf 122887)) (node (lf 10805829785) (lf 1116987273641295877) (lf 7969849211738563002400) (lf 10805829785)) (node (lf 69823216705567) (lf 9371756724247253647390) (lf 69823216705567) (lf 69823216705567)) (node (lf 17248805081) (lf 8412679181188222074958) (lf 17248805081) (lf 17248805081))) (node (node (lf 43432789811215) (lf 3490079) (lf 7305739393590442262542) (lf 43432789811215)) (node (lf 15637749925) (lf 138546787123205) (lf 8191291214212866113584) (lf 15637749925)) (node (lf 1646665) (lf 918828887084367916) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 1022424877082640398) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 47830836387863) (lf 3178841) (lf 855765299235373076) (lf 47830836387863)) (node (lf 8781505959233624260750) (lf 1135043453861691397) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644899552838074382) (lf 9298086850338686091310) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735143) (lf 1022418281489170468) (lf 8523735143) (lf 8523735143))) (node (node (lf 6241361941) (lf 94567060045852) (lf 8560226081394077073430) (lf 6241361941)) (node (lf 1107989974287270038) (lf 1135009369000722460) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804250415303) (lf 9371873833230728282170) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114405) (lf 5903597691702104670220) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1187975) (lf 1153061708849987774) (lf 5903633721598635327502) (lf 1187975)) (node (lf 55528894341157) (lf 1144009971924451374) (lf 8560226086891635212320) (lf 55528894341157)) (node (lf 35738356228145) (lf 9298077834343338311710) (lf 35738356228145) (lf 35738356228145)) (node (lf 811075) (lf 9298239994716249522262) (lf 811075) (lf 811075))) (node (node (lf 7600842263877932630150) (lf 3326247) (lf 8560181040999756775438) (lf 7600842263877932630150)) (node (lf 12550758563) (lf 1135019264605519877) (lf 140749837140024) (lf 12550758563)) (node (lf 14564270277) (lf 8486430109994477797420) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803273) (lf 1022421578950361108) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3825410071) (lf 3391845) (lf 6493947550754970746902) (lf 3825410071)) (node (lf 132503030833321) (lf 1080950779503951900) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781587041621250719886) (lf 7527109350565335220276) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974385) (lf 1022424879364341808) (lf 1974385) (lf 1974385))) (node (node (lf 34636696870927) (lf 117656670355484) (lf 7674566195271317061658) (lf 34636696870927)) (node (lf 16711622837) (lf 1117004865827602460) (lf 16711622837) (lf 16711622837)) (node (lf 1549304248486395928) (lf 1080976068271767616) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17114800375) (lf 1153002877862707212) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 286739) (lf 141303956299993) (lf 7010483400919983849484) (lf 286739)) (node (lf 87421577519247) (lf 139647037456412) (lf 140747823874074) (lf 87421577519247)) (node (lf 8389140539) (lf 1144039658134208540) (lf 8389140539) (lf 8389140539)) (node (lf 69825364418639) (lf 1135032458745249856) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1812062219) (lf 3293449) (lf 693632414114856974) (lf 1812062219)) (node (lf 10847144904496058220550) (lf 1135006071204577332) (lf 7674638259462424887334) (lf 10847144904496058220550)) (node (lf 13758931139) (lf 9372080983420424912926) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 9372081032898448162936) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 3522881) (lf 675621314140225556) (lf 14026940557)) (node (lf 1062946280693907596) (lf 1117010364258517078) (lf 140750642446404) (lf 1062946280693907596)) (node (lf 51132727140365) (lf 7527082325669036064814) (lf 51132727140365) (lf 51132727140365)) (node (lf 1663147) (lf 1022405086678351898) (lf 1663147) (lf 1663147))) (node (node (lf 85231410240267290920763402) (lf 3424627) (lf 8560009908611962896406) (lf 85231410240267290920763402)) (node (lf 31339638464533) (lf 918829986595848220) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948557) (lf 9371972909123995729972) (lf 16174948557) (lf 16174948557)) (node (lf 141303419117745) (lf 1022425980218163268) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1597603) (lf 9187586568371679461560) (lf 7231952416195958210572) (lf 1597603)) (node (lf 18144022470681) (lf 1134993976576671774) (lf 8560081971703559094304) (lf 18144022470681)) (node (lf 8388976669) (lf 9297933719155262193694) (lf 8388976669) (lf 8388976669)) (node (lf 17114587295) (lf 9298122895628379537484) (lf 17114587295) (lf 17114587295))) (node (node (lf 81000834017453136196747268) (lf 3277077) (lf 1153011674090078222) (lf 81000834017453136196747268)) (node (lf 3288670245) (lf 117653516058629) (lf 7674701315354766327856) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 9150395803058917769260) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 1022439170599796748) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013756563) (lf 3457357) (lf 8191075026037589147668) (lf 12013756563)) (node (lf 105015240155279) (lf 1080990361923141639) (lf 1153040265822011472) (lf 105015240155279)) (node (lf 1695823) (lf 918829986595995694) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 828750300621242400) (lf 16175177901) (lf 16175177901))) (node (node (lf 51129237069845) (lf 3408255) (lf 855766398747000854) (lf 51129237069845)) (node (lf 16577454265) (lf 1080962874132037660) (lf 16577454265) (lf 16577454265)) (node (lf 48934106587207) (lf 1135009369000771642) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023651) (lf 124809066020952) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1171591) (lf 69826975096895) (lf 1044912086343974924) (lf 1171591)) (node (lf 2617548835) (lf 1144008872278605868) (lf 7674728328156437577760) (lf 2617548835)) (node (lf 17114325179) (lf 9297996769550045495326) (lf 17114325179) (lf 17114325179)) (node (lf 17248805025) (lf 9298122896727891165262) (lf 17248805025) (lf 17248805025))) (node (node (lf 81604190059559036492267526) (lf 3277089) (lf 1153022669206519822) (lf 81604190059559036492267526)) (node (lf 1400875) (lf 139646903238720) (lf 140749300269104) (lf 1400875)) (node (lf 7047028807) (lf 1035922479140831276) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404901) (lf 124804099964942) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10256777027746147745798) (lf 3293529) (lf 936830092528189460) (lf 10256777027746147745798)) (node (lf 62125695688749) (lf 1144052852743716988) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967751) (lf 8855464071760653877294) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 124805576359972) (lf 7449731119) (lf 7449731119))) (node (node (lf 18144022454287) (lf 98964972404764) (lf 1153040261929697302) (lf 18144022454287)) (node (lf 1515577) (lf 117653516058652) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 9371909862027747311674) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 8190993956846249820172) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1187973) (lf 141304358969585) (lf 7010438366023221690382) (lf 1187973)) (node (lf 95119098552483) (lf 98965106720820) (lf 8560262115688654241824) (lf 95119098552483)) (node (lf 4362543137) (lf 9298086841542593069086) (lf 4362543137) (lf 4362543137)) (node (lf 1859747) (lf 8855473108646722584676) (lf 1859747) (lf 1859747))) (node (node (lf 1140973581) (lf 3178801) (lf 8191291195521168441358) (lf 1140973581)) (node (lf 3020251173) (lf 963883579015348302) (lf 8191291221909447508030) (lf 3020251173)) (node (lf 15638143177) (lf 8486466138791496826924) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 124804502618132) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5972893717) (lf 3408231) (lf 7305604289999667413014) (lf 5972893717)) (node (lf 1080961229026328720) (lf 783720896249823260) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1712209) (lf 927840484519837748) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 124806381666352) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 52231030431767) (lf 125351036682247) (lf 8560009910810986151962) (lf 52231030431767)) (node (lf 136901614280857) (lf 1026933971449659420) (lf 136901614280857) (lf 136901614280857)) (node (lf 14564384921) (lf 963883575726948416) (lf 14564384921) (lf 14564384921)) (node (lf 17114783975) (lf 7231799293808627335180) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1204357) (lf 141303956283625) (lf 720652912367501324) (lf 1204357)) (node (lf 122606218076303) (lf 86870478815262) (lf 6493992592248802672672) (lf 122606218076303)) (node (lf 3959791645) (lf 1144040757645852700) (lf 3959791645) (lf 3959791645)) (node (lf 1576312102153994270) (lf 1135033558256894016) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 13624254603) (lf 3244301) (lf 6493974567954688507918) (lf 13624254603)) (node (lf 127005338443943) (lf 102263641604154) (lf 8560118003799113007142) (lf 127005338443943)) (node (lf 15369576645) (lf 7527055302971760164908) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563297027211302) (lf 1022401787203895308) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7674638256168252850316) (lf 3227973) (lf 693635712649740308) (lf 7674638256168252850316)) (node (lf 26941189349391) (lf 1035953265466703877) (lf 936857580318883910) (lf 26941189349391)) (node (lf 100344827939107644646129676) (lf 9150395804158429397038) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389533805) (lf 1022418280818081818) (lf 8389533805) (lf 8389533805))) (node (node (lf 102815008776331) (lf 3424633) (lf 7305658333195195957270) (lf 102815008776331)) (node (lf 99517816152213) (lf 1035923578652311580) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948497) (lf 9150666023434607001652) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107209818288) (lf 140752723673156) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 172037) (lf 1040507) (lf 8191210129628363997196) (lf 172037)) (node (lf 35736342732825) (lf 837764097751072812) (lf 7674674284960909033504) (lf 35736342732825)) (node (lf 35738356244527) (lf 7527055295275178770462) (lf 35738356244527) (lf 35738356244527)) (node (lf 17114587343) (lf 9298185946023162839116) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552868493) (lf 3211543) (lf 6789194530728616263694) (lf 112711552868493)) (node (lf 7046832169) (lf 126450682822661) (lf 8560145030894435418160) (lf 7046832169)) (node (lf 127007486173379) (lf 7527109346167288709164) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 1022399588314824718) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10182728842672787832836) (lf 3490127) (lf 747678908178284564) (lf 10182728842672787832836)) (node (lf 105015105904783) (lf 1144040757645852677) (lf 8560289163674697580624) (lf 105015105904783)) (node (lf 52232238784583) (lf 1035923578652459054) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484301) (lf 1022431475360464928) (lf 16980484301) (lf 16980484301))) (node (node (lf 18143888187405) (lf 3539327) (lf 882787996511272982) (lf 18143888187405)) (node (lf 12819259543) (lf 102258876825628) (lf 12819259543) (lf 12819259543)) (node (lf 48934106488855) (lf 8412634134196832010298) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 124809468690524) (lf 2007157) (lf 2007157)))) (node (node (node (lf 204805) (lf 14093884496544365527102) (lf 5534689832924518449166) (lf 204805)) (node (lf 11476967587) (lf 95661806960645) (lf 7969885240535582031904) (lf 11476967587)) (node (lf 12819226783) (lf 963857187447767070) (lf 12819226783) (lf 12819226783)) (node (lf 17248690337) (lf 9371981930616901648462) (lf 17248690337) (lf 17248690337))) (node (node (lf 81605370723245044522893318) (lf 3227941) (lf 8191210130727875624974) (lf 81605370723245044522893318)) (node (lf 90067113590792198824411146) (lf 927853682484691020) (lf 1153025970560024632) (lf 90067113590792198824411146)) (node (lf 5973352521) (lf 1144008871808335916) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404873) (lf 140752723230734) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671546515) (lf 3277149) (lf 1153040261795479572) (lf 10671546515)) (node (lf 91880723694654925561987088) (lf 810734797835190300) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609439695047) (lf 8855473078959908634670) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175194287) (lf 1022418281623388198) (lf 16175194287) (lf 16175194287))) (node (node (lf 34636831121431) (lf 102263641554972) (lf 8560289131788860375062) (lf 34636831121431)) (node (lf 66524816023577) (lf 136347495432220) (lf 66524816023577) (lf 66524816023577)) (node (lf 1108004270018969750) (lf 9372026955618059157562) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2007221) (lf 5903624713299868942348) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1253521) (lf 17249050873) (lf 7969669057857863204878) (lf 1253521)) (node (lf 125906229436579) (lf 963869285229969460) (lf 140748226527264) (lf 125906229436579)) (node (lf 1597507) (lf 9150548917749667250206) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 9298240002412830916708) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214731789) (lf 3309873) (lf 8191327224318187470862) (lf 2214731789)) (node (lf 3288702989) (lf 1080977169327194190) (lf 140750239793214) (lf 3288702989)) (node (lf 13758980291) (lf 9298185928430976794668) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 1022405086409916438) (lf 892971) (lf 892971))) (node (node (lf 10268893333) (lf 3309929) (lf 8559982887014198624278) (lf 10268893333)) (node (lf 1482931) (lf 918828887084204060) (lf 1482931) (lf 1482931)) (node (lf 12396716465226540220488) (lf 1080962874132135988) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 141303419363537) (lf 140752723509296) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 86441664369572614550765582) (lf 126452897726492) (lf 1153022670011826202) (lf 86441664369572614550765582)) (node (lf 4228341803) (lf 1135020364117164060) (lf 4228341803) (lf 4228341803)) (node (lf 16711885001) (lf 1117005965339246656) (lf 16711885001) (lf 16711885001)) (node (lf 2023655) (lf 8191029985643268849676) (lf 2023655) (lf 2023655)))))) (node (node (node (node (node (lf 286725) (lf 66527500640313) (lf 7010456379322219577356) (lf 286725)) (node (lf 122606352326811) (lf 136348368306204) (lf 936833391063072794) (lf 122606352326811)) (node (lf 104466155454634) (lf 1117010363385823260) (lf 104466155454634) (lf 104466155454634)) (node (lf 14899822746) (lf 1080981565829988416) (lf 14899822746) (lf 14899822746))) (node (node (lf 1646761) (lf 3416479) (lf 5903651735997144842254) (lf 1646761)) (node (lf 6641602578041397330052) (lf 1080962874132037637) (lf 7010555471708161441828) (lf 6641602578041397330052)) (node (lf 1017924579749298371) (lf 9150611968144450551838) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 134705812644005) (lf 9298240003512342544486) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5436219409) (lf 3359035) (lf 8560289127390813863950) (lf 5436219409)) (node (lf 95119232770189) (lf 1144027563976278094) (lf 8560181070686570725444) (lf 95119232770189)) (node (lf 13893197963) (lf 9150666019036560490540) (lf 13893197963) (lf 13893197963)) (node (lf 1941707) (lf 1022425977131155478) (lf 1941707) (lf 1941707))) (node (node (lf 12416393365) (lf 3285391) (lf 7010483406417541988374) (lf 12416393365)) (node (lf 1466531) (lf 1080958476085461020) (lf 1466531) (lf 1466531)) (node (lf 12396716465226405969936) (lf 9298077846437966217268) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057856689) (lf 1022435875017654328) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1335431) (lf 141303956185305) (lf 738667310877016076) (lf 1335431)) (node (lf 122608365592719) (lf 1026907585519583262) (lf 8560036935707285307424) (lf 122608365592719)) (node (lf 8389140533) (lf 1144050653250650140) (lf 8389140533) (lf 8389140533)) (node (lf 2089183) (lf 1135043453861691456) (lf 2089183) (lf 2089183))) (node (node (lf 13624369291) (lf 3211535) (lf 7674566188674247294990) (lf 13624369291)) (node (lf 15503581351) (lf 1135009369605242938) (lf 7969822198936891752496) (lf 15503581351)) (node (lf 56630151028807) (lf 9150368781461153497132) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 1022418279878557708) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3422740499) (lf 3211591) (lf 6493974571253223391252) (lf 3422740499)) (node (lf 91277957943850287122169894) (lf 1117018060839911524) (lf 1153040265150922822) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 7600896323561772761134) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 1044959918455324698) (lf 7315693613) (lf 7315693613))) (node (node (lf 837756402512576650) (lf 3375485) (lf 8191147084731138834454) (lf 837756402512576650)) (node (lf 9002839869819446395028) (lf 837768490630152220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443285653) (lf 918836583665762362) (lf 16443285653) (lf 16443285653)) (node (lf 958547) (lf 1044959921408114758) (lf 958547) (lf 958547)))) (node (node (node (lf 1351813) (lf 14020088513050675347548) (lf 936825694481678348) (lf 1351813)) (node (lf 10625612834976808796176) (lf 1035922479140667397) (lf 1153022670414479392) (lf 10625612834976808796176)) (node (lf 69823350956063) (lf 7600869293167915466782) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699579551) (lf 9372026965513663807564) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 918828891648401540) (lf 3162395) (lf 8191147080333092323342) (lf 918828891648401540)) (node (lf 15637749927) (lf 136347495432197) (lf 8191246178216592326704) (lf 15637749927)) (node (lf 8486466154191170060422) (lf 9150422824656682041388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 1022413881966198798) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12147957909) (lf 3293521) (lf 7674674278363839266836) (lf 12147957909)) (node (lf 8781442908838841073806) (lf 1135039056553410672) (lf 1153049062452035672) (lf 8781442908838841073806)) (node (lf 52232104501263) (lf 8855355985369596788782) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523751535) (lf 140752723378208) (lf 8523751535) (lf 8523751535))) (node (node (lf 6241394717) (lf 86870478536732) (lf 7969930271034297679894) (lf 6241394717)) (node (lf 16577257623) (lf 1035930175722176540) (lf 16577257623) (lf 16577257623)) (node (lf 122610110881991) (lf 7896134307331279798330) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 5460875833932270125068) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 335897) (lf 141304358756543) (lf 8559955861018387841038) (lf 335897)) (node (lf 55528357404707) (lf 1135002772535476270) (lf 7969930276531855818784) (lf 55528357404707)) (node (lf 4362592313) (lf 1134993975837982750) (lf 4362592313) (lf 4362592313)) (node (lf 140751985574048) (lf 9150611998930776129622) (lf 140751985574048) (lf 140751985574048))) (node (node (lf 113811198828687) (lf 3227943) (lf 1153029266276384782) (lf 113811198828687)) (node (lf 11745452195) (lf 1035940073541779532) (lf 8191291218610912624696) (lf 11745452195)) (node (lf 14564270279) (lf 9298077842039919706156) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388457) (lf 1022408384810631188) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1253401) (lf 3318163) (lf 1153043560330412052) (lf 1253401)) (node (lf 97318524526761) (lf 963857187447488540) (lf 97318524526761) (lf 97318524526761)) (node (lf 131406606491791) (lf 9298276001523035996206) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718383) (lf 124805710577702) (lf 17114718383) (lf 17114718383))) (node (node (lf 17044242358287) (lf 113254932381701) (lf 7010483408616565243930) (lf 17044242358287)) (node (lf 94300641436780481642561560) (lf 1026932871938015260) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1549287205854838808) (lf 963882476215304256) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8523800679) (lf 666609716838957068) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 155659) (lf 13872496543862660726840) (lf 1153006176397639692) (lf 155659)) (node (lf 105014166282383) (lf 138547391594524) (lf 972862188082102298) (lf 105014166282383)) (node (lf 4362559541) (lf 1080989262411497500) (lf 4362559541) (lf 4362559541)) (node (lf 191321264979996) (lf 1035953265466703936) (lf 191321264979996) (lf 191321264979996))) (node (node (lf 1812045835) (lf 3211529) (lf 7231817309306648477710) (lf 1812045835)) (node (lf 1368103) (lf 1116991671687872519) (lf 1153040262869221412) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 9298239963929923944478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8707908163813707907236) (lf 9372081023002843512934) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14026940559) (lf 3350935) (lf 6789077440436839301140) (lf 14026940559)) (node (lf 792728653582860428) (lf 1035945571099918422) (lf 1153035866970128452) (lf 792728653582860428)) (node (lf 51132727140421) (lf 9372080991117006307372) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958059) (lf 1022439171270885398) (lf 1958059) (lf 1958059))) (node (node (lf 14564139161) (lf 3457393) (lf 7969714098252183502870) (lf 14564139161)) (node (lf 1482805) (lf 810743593928343580) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 8486529193584326639668) (lf 16174948559) (lf 16174948559)) (node (lf 141303419314385) (lf 1022431477373730878) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1597579) (lf 9445854497302812360920) (lf 7674638245168773726220) (lf 1597579)) (node (lf 8191210140627843072142) (lf 1116979578067157022) (lf 7969786161343779700768) (lf 8191210140627843072142)) (node (lf 3557138461) (lf 774706001621647390) (lf 3557138461) (lf 3557138461)) (node (lf 14967038111) (lf 8486430127586663841868) (lf 14967038111) (lf 14967038111))) (node (node (lf 80999653353768227677749252) (lf 3178773) (lf 8560009904213916385294) (lf 80999653353768227677749252)) (node (lf 3288670247) (lf 113254932676613) (lf 1153022671488221232) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 810742495222071340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 1022431474018287628) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013707411) (lf 3342663) (lf 7674566191972782178324) (lf 12013707411)) (node (lf 97318524510351) (lf 1144039658604183652) (lf 1153049061244076102) (lf 97318524510351)) (node (lf 1062963875027697804) (lf 9150422825756193669166) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177957) (lf 1022413883174158368) (lf 16175177957) (lf 16175177957))) (node (node (lf 51129505521691) (lf 3473789) (lf 828744800982728726) (lf 51129505521691)) (node (lf 12416606359) (lf 963869282075574300) (lf 12416606359) (lf 12416606359)) (node (lf 134154915709076) (lf 1035930175722225722) (lf 134154915709076) (lf 134154915709076)) (node (lf 2023669) (lf 1022439175163199568) (lf 2023669) (lf 2023669)))) (node (node (node (lf 188423) (lf 17181941996) (lf 972854491500707852) (lf 188423)) (node (lf 10805829777) (lf 1116987274514333740) (lf 855771896305139744) (lf 10805829777)) (node (lf 69823216607263) (lf 837756396404949022) (lf 69823216607263) (lf 69823216607263)) (node (lf 14967054497) (lf 8486466157483194499150) (lf 14967054497) (lf 14967054497))) (node (node (lf 25840603750411) (lf 3178785) (lf 7674674275065304383502) (lf 25840603750411)) (node (lf 12416589993) (lf 138547391594560) (lf 1153035865627951152) (lf 12416589993)) (node (lf 4899528773) (lf 927836086473326636) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 1022425976594284558) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 47830836371475) (lf 3211609) (lf 8560172037099036901396) (lf 47830836371475)) (node (lf 1450033) (lf 1135043454465704056) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 9150548926545760272430) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449927759) (lf 1022425978070679588) (lf 7449927759) (lf 7449927759))) (node (node (lf 6241361933) (lf 95666437472284) (lf 1153035863883120662) (lf 6241361933)) (node (lf 1107986675349635222) (lf 1144016568389681180) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 119311441649815) (lf 8855401027962940342330) (lf 119311441649815) (lf 119311441649815)) (node (lf 2040053) (lf 7010402336126691033100) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1253511) (lf 1148553160883421374) (lf 6124994650483552600078) (lf 1253511)) (node (lf 88253503491431971867082756) (lf 837768495663366196) (lf 1153035864554209312) (lf 88253503491431971867082756)) (node (lf 35738356228129) (lf 8486430102297896402974) (lf 35738356228129) (lf 35738356228129)) (node (lf 1876195) (lf 9372026971011221946454) (lf 1876195) (lf 1876195))) (node (node (lf 7600842271574581174406) (lf 3309867) (lf 1153030365788028942) (lf 7600842271574581174406)) (node (lf 12550758539) (lf 1135019265209892940) (lf 7674737351848366751806) (lf 12550758539)) (node (lf 15638012101) (lf 9150512896649229615148) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803241) (lf 1022424877485293588) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5972893719) (lf 3424613) (lf 6789095455934860443670) (lf 5972893719)) (node (lf 132503030833297) (lf 1116979577059786780) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092566125297806) (lf 8855274923874838855732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454063665) (lf 1022425978875985968) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 52228882915343) (lf 117656804573212) (lf 7969714100451206758426) (lf 52228882915343)) (node (lf 16711622825) (lf 1135019264605519900) (lf 16711622825) (lf 16711622825)) (node (lf 1777879) (lf 1117004865827602496) (lf 1777879) (lf 1777879)) (node (lf 16712130791) (lf 5682272791614206427148) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 548883) (lf 141303956299961) (lf 7305631306099873546252) (lf 548883)) (node (lf 105014032031895) (lf 810734803271188510) (lf 8560289133987883630618) (lf 105014032031895)) (node (lf 3959857197) (lf 1080990361923141660) (lf 3959857197) (lf 3959857197)) (node (lf 52232641437727) (lf 1144039658134208576) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 9597722763) (lf 3326217) (lf 8191048001141289992206) (lf 9597722763)) (node (lf 10847144907794660253702) (lf 1144013270325116980) (lf 8191147093527231856678) (lf 10847144907794660253702)) (node (lf 125907840311491) (lf 6641611587432091074604) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 1022395190134030348) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879587985) (lf 3457347) (lf 8191029990041315360788) (lf 11879587985)) (node (lf 1062944631225090188) (lf 1117010364392734806) (lf 1153043563551637572) (lf 1062944631225090188)) (node (lf 51132458639373) (lf 7600869301964008489006) (lf 51132458639373) (lf 51132458639373)) (node (lf 1071986468854513834) (lf 1022407285701640218) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10404098780955983101962) (lf 3252619) (lf 1153009475603660822) (lf 10404098780955983101962)) (node (lf 3557072917) (lf 927837185984806940) (lf 3557072917) (lf 3557072917)) (node (lf 14027432081) (lf 8855473082258443518004) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014928) (lf 1022431477776384068) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 7158066364012550996100) (lf 9445854497302006923448) (lf 7674674273965792755724) (lf 7158066364012550996100)) (node (lf 35736342749213) (lf 1144001175697211422) (lf 1153018272367902752) (lf 35736342749213)) (node (lf 11658630516849915559964) (lf 9371720695450234617886) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 14967038159) (lf 8486529206778466173004) (lf 14967038159) (lf 14967038159))) (node (node (lf 81000834017453136398098436) (lf 3293461) (lf 6789149494732342476814) (lf 81000834017453136398098436)) (node (lf 3825541157) (lf 117656804573248) (lf 7969849220534656024624) (lf 3825541157)) (node (lf 127007486189767) (lf 9297969755648862617644) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755045) (lf 1044959917515800588) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 801725406134829203) (lf 3359055) (lf 8560009907512451268628) (lf 801725406134829203)) (node (lf 131404458762415) (lf 1117019159478976517) (lf 999913472794525776) (lf 131404458762415)) (node (lf 44535523139655) (lf 927837185984954414) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 1022421579755667488) (lf 16980484325) (lf 16980484325))) (node (node (lf 1946378253) (lf 3441023) (lf 8191210135125922136086) (lf 1946378253)) (node (lf 12416508055) (lf 1116991671687872540) (lf 12416508055) (lf 12416508055)) (node (lf 48934106587159) (lf 1144016568389730362) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023603) (lf 1022439175700070488) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1237127) (lf 14093884496544902529118) (lf 140746884349964) (lf 1237127)) (node (lf 2886000675) (lf 810743593928343557) (lf 7969876233336327274528) (lf 2886000675)) (node (lf 105015911243935) (lf 9371783745845017919518) (lf 105015911243935) (lf 105015911243935)) (node (lf 17248755921) (lf 8855464089352839921742) (lf 17248755921) (lf 17248755921))) (node (node (lf 81605370651179753903570950) (lf 3326241) (lf 7305766415188206534670) (lf 81605370651179753903570950)) (node (lf 3154485291) (lf 139646432968711) (lf 1153043562209460272) (lf 3154485291)) (node (lf 5436416069) (lf 1080958476085624876) (lf 5436416069) (lf 5436416069)) (node (lf 136904835916005) (lf 999877189246369806) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10256777031044749778950) (lf 3342681) (lf 8560226080294565445652) (lf 10256777031044749778950)) (node (lf 62125695688745) (lf 1144052852877934716) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858267791) (lf 9150611976940543574062) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 1044959919126413348) (lf 16175194343) (lf 16175194343))) (node (node (lf 34636831121435) (lf 98965106622492) (lf 999881586957320214) (lf 34636831121435)) (node (lf 66524816023605) (lf 125351036977180) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108007568621101254) (lf 9298185936127558189114) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16980549813) (lf 1152999579327774732) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1253509) (lf 17249067257) (lf 7231799294908138962958) (lf 1253509)) (node (lf 99517145063587) (lf 918833288956182580) (lf 1153040262600785952) (lf 99517145063587)) (node (lf 4362477601) (lf 8412679154799943008286) (lf 4362477601) (lf 4362477601)) (node (lf 1876069) (lf 9150621013826612281444) (lf 1876069) (lf 1876069))) (node (node (lf 2214731791) (lf 3211569) (lf 8560226076996030562318) (lf 2214731791)) (node (lf 3020251149) (lf 1026933973664432206) (lf 8560226103384309628990) (lf 3020251149)) (node (lf 1663051) (lf 9298122878036193493036) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 1044959918052671508) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3825475609) (lf 3424615) (lf 7674539171474529533974) (lf 3825475609)) (node (lf 1080961229026295952) (lf 810742494416699420) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62127843434573) (lf 963869282075672628) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363561) (lf 1022439173015715888) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 52231030431759) (lf 125353386082332) (lf 1153009475872096282) (lf 52231030431759)) (node (lf 1116994424494424216) (lf 1035941170838618140) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777865) (lf 1026933971449659456) (lf 1777865) (lf 1777865)) (node (lf 17114783959) (lf 7305586270103599759372) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 1335429) (lf 141303956283609) (lf 8191075021639542636556) (lf 1335429)) (node (lf 122608365592731) (lf 918821194462494750) (lf 6789140497428692369440) (lf 122608365592731)) (node (lf 8389091373) (lf 1117024657037197340) (lf 8389091373) (lf 8389091373)) (node (lf 1576329145188270110) (lf 1144040757645852736) (lf 1576329145188270110) (lf 1576329145188270110))) (node (node (lf 10403045515) (lf 3260685) (lf 6789122473134578204686) (lf 10403045515)) (node (lf 15503532199) (lf 918836587491065914) (lf 1153022670817132582) (lf 15503532199)) (node (lf 15369609413) (lf 7600842279266732589100) (lf 15369609413) (lf 15369609413)) (node (lf 131407277777095) (lf 1022405085738827788) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1204243) (lf 3260741) (lf 8191048004439824875540) (lf 1204243)) (node (lf 26941189316623) (lf 1035953267547095140) (lf 8560226107782356140102) (lf 26941189316623)) (node (lf 114912724082829) (lf 9297969756748374245422) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 1022424877887946778) (lf 7584194637) (lf 7584194637))) (node (node (lf 10671579275) (lf 3449251) (lf 747680007689912342) (lf 10671579275)) (node (lf 101716973625493) (lf 1080959575597105180) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855378520966094717072) (lf 9298239976024551850036) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818464106941382832) (lf 1022431477910601798) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 303109) (lf 1007675) (lf 8191237151226128269324) (lf 303109)) (node (lf 35736342732817) (lf 94562295316485) (lf 7969822190140798730272) (lf 35736342732817)) (node (lf 35738356244511) (lf 7600842271570151194654) (lf 35738356244511) (lf 35738356244511)) (node (lf 14966972575) (lf 8855473095452583051340) (lf 14966972575) (lf 14966972575))) (node (node (lf 774698310208405636) (lf 3227927) (lf 7010555459613533536270) (lf 774698310208405636)) (node (lf 7046897705) (lf 126452763508800) (lf 1153025970023153712) (lf 7046897705)) (node (lf 127008023044291) (lf 7600896322462261133356) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 1022401787338113038) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10182836929063844724740) (lf 3178833) (lf 1153012774004375572) (lf 10182836929063844724740)) (node (lf 105015105872015) (lf 1144040758115811430) (lf 1153043564356943952) (lf 105015105872015)) (node (lf 44535523106831) (lf 1080959575597252654) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484269) (lf 1022435873407041568) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214830101) (lf 113258757996549) (lf 7674737329858134196246) (lf 2214830101)) (node (lf 12013854871) (lf 918836583665713180) (lf 12013854871) (lf 12013854871)) (node (lf 65426915254295) (lf 8855355991966666555450) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389599349) (lf 127558583386204) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 598021) (lf 115457101795695841518534718) (lf 5903624714399380570126) (lf 598021)) (node (lf 12013838499) (lf 918829990555516974) (lf 891800693324169248) (lf 12013838499)) (node (lf 17114325167) (lf 1026907583170478110) (lf 17114325167) (lf 17114325167)) (node (lf 140752388292816) (lf 9298239990318203011150) (lf 140752388292816) (lf 140752388292816))) (node (node (lf 96216999387275) (lf 3260709) (lf 1153025967741452302) (lf 96216999387275)) (node (lf 11745468587) (lf 963882479369502796) (lf 7674728341350577111096) (lf 11745468587)) (node (lf 7047094345) (lf 7896125292435443646508) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404841) (lf 1022399588717477908) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 118208171532435) (lf 3342685) (lf 999880487445692436) (lf 118208171532435)) (node (lf 91882494649641645491191848) (lf 837756396002066460) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 113813078204559) (lf 9150620984139798331438) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 1022421580158320678) (lf 17114718439) (lf 17114718439))) (node (node (lf 52229017165847) (lf 4295196677) (lf 1153043560464629782) (lf 52229017165847)) (node (lf 11511056563710483300376) (lf 138546787123228) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1108007568553853078) (lf 9298276008120105762874) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1384593) (lf 17249050865) (lf 675618015605342222) (lf 1384593)) (node (lf 99517413531813) (lf 963869285364187188) (lf 8560289137286418513952) (lf 99517413531813)) (node (lf 4765294659) (lf 9298122870339612098590) (lf 4765294659) (lf 4765294659)) (node (lf 107598678058756990325784612) (lf 9372026978707803340900) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 3288473613) (lf 3211577) (lf 1153040261392826382) (lf 3288473613)) (node (lf 3020201997) (lf 1117005966212005966) (lf 1153043563148984382) (lf 3020201997)) (node (lf 1679563) (lf 9371972904725949218860) (lf 1679563) (lf 1679563)) (node (lf 614443) (lf 1022407285433204758) (lf 614443) (lf 614443))) (node (node (lf 10805780631) (lf 3359083) (lf 1153006177068728342) (lf 10805780631)) (node (lf 12550840499) (lf 927836086473162780) (lf 12550840499) (lf 12550840499)) (node (lf 12396576851988690042896) (lf 1116991671687970868) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303419363505) (lf 140749300523056) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86441664369572064459407374) (lf 131950321729564) (lf 855768597770256410) (lf 86441664369572064459407374)) (node (lf 4228341787) (lf 1144027563506122780) (lf 4228341787) (lf 4228341787)) (node (lf 16711884953) (lf 1135020364117164096) (lf 16711884953) (lf 16711884953)) (node (lf 2023639) (lf 8559964867118130970636) (lf 2023639) (lf 2023639)))))) (node (node (node (node (node (lf 90119) (lf 13872496543863466164312) (lf 7969687071156861091852) (lf 90119)) (node (lf 88521357582479) (lf 136347495137287) (lf 8191291202118238208026) (lf 88521357582479)) (node (lf 104466155454618) (lf 1135024762163740700) (lf 104466155454618) (lf 104466155454618)) (node (lf 1654938) (lf 1117010363385823296) (lf 1654938) (lf 1654938))) (node (node (lf 7379454317793767374980) (lf 3547567) (lf 6493947546356924235790) (lf 7379454317793767374980)) (node (lf 8412490009117514285188) (lf 1080962875541815348) (lf 1153018272636338212) (lf 8412490009117514285188)) (node (lf 1613893) (lf 9298185920734395400222) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 9372026979807314968678) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9731956877) (lf 3391803) (lf 1153043559927758862) (lf 9731956877)) (node (lf 97318390243469) (lf 1144027564110495822) (lf 7969930296323065118788) (lf 97318390243469)) (node (lf 1663171) (lf 9298239971626505338924) (lf 1663171) (lf 1663171)) (node (lf 1941675) (lf 1022431474689376278) (lf 1941675) (lf 1941675))) (node (node (lf 14563877013) (lf 3375473) (lf 7231844335302459260950) (lf 14563877013)) (node (lf 1466515) (lf 1116987273641295900) (lf 1466515) (lf 1466515)) (node (lf 14027448525) (lf 7896134304032744914996) (lf 14027448525) (lf 14027448525)) (node (lf 141303419347153) (lf 124806918537272) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1597575) (lf 141303956185273) (lf 1153011673955860492) (lf 1597575)) (node (lf 7010483411371519295630) (lf 1035914784774340638) (lf 6789194540624220913696) (lf 7010483411371519295630)) (node (lf 4362444829) (lf 1144052852273938460) (lf 4362444829) (lf 4362444829)) (node (lf 1826975) (lf 1144050653250650176) (lf 1826975) (lf 1826975))) (node (node (lf 7453250302387237781643) (lf 3244303) (lf 7969714093854136991758) (lf 7453250302387237781643)) (node (lf 8486285992611741450374) (lf 1135009369739460666) (lf 828759094633889840) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 9297942734051098345516) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 1022421578413490188) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5570224147) (lf 3227975) (lf 6789122476433113088020) (lf 5570224147)) (node (lf 91277957943850287122169870) (lf 1117018059967332359) (lf 999907975236386886) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 7896044228741662457902) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 140752723329050) (lf 8389501005) (lf 8389501005))) (node (node (lf 18143888236565) (lf 3391869) (lf 1153018271696814102) (lf 18143888236565)) (node (lf 1098977826827436180) (lf 98960341893148) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16376332484) (lf 927843783054721082) (lf 16376332484) (lf 16376332484)) (node (lf 974947) (lf 140752723689542) (lf 974947) (lf 974947)))) (node (node (node (lf 1613957) (lf 140754468897004) (lf 8191291194421656813580) (lf 1613957)) (node (lf 10625612834976808763408) (lf 1080958477495304236) (lf 7305766425083811184672) (lf 10625612834976808763408)) (node (lf 34638576082975) (lf 8855247890182446678046) (lf 34638576082975) (lf 34638576082975)) (node (lf 140202699514015) (lf 9298276018015710412876) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1171471) (lf 3244315) (lf 8560081961807954444302) (lf 1171471)) (node (lf 11879653541) (lf 136347495432199) (lf 1153030368069730352) (lf 11879653541)) (node (lf 8486466157489772093574) (lf 9297996777246626889772) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738633) (lf 1022418280012775438) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 810731505810817156) (lf 3342673) (lf 7969822183543728963604) (lf 810731505810817156)) (node (lf 8781505959783715651726) (lf 1144046255673950320) (lf 140753058463836) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 9298077843139431333934) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 1022408385884373028) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946329101) (lf 94560953008133) (lf 936831192039817238) (lf 1946329101)) (node (lf 855785096216887446) (lf 1080966172666970140) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804653084887) (lf 8855364999165921312826) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 5534662810227242549260) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 598041) (lf 1153061708850118878) (lf 1153002877996924942) (lf 598041)) (node (lf 55528357437477) (lf 1135002772669693998) (lf 936836689597956128) (lf 55528357437477)) (node (lf 4362592305) (lf 1144001175226941470) (lf 4362592305) (lf 4362592305)) (node (lf 827491) (lf 9150621006130030886998) (lf 827491) (lf 827491))) (node (node (lf 6420178585566483398790) (lf 3260711) (lf 891790797719519246) (lf 6420178585566483398790)) (node (lf 12550791339) (lf 1080976069681348684) (lf 1153035866164822072) (lf 12550791339)) (node (lf 15638012103) (lf 9371864818334892130348) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 1022413882368851988) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1677910037) (lf 3514795) (lf 1153049057888632852) (lf 1677910037)) (node (lf 97318524526737) (lf 1026907583170199580) (lf 97318524526737) (lf 97318524526737)) (node (lf 8781650092566125297862) (lf 9372080992216517935150) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 1044959919260631078) (lf 16040714415) (lf 16040714415))) (node (node (lf 34636696870935) (lf 113258623778844) (lf 7231844337501482516506) (lf 34636696870935)) (node (lf 12416622761) (lf 1035940071326973980) (lf 12416622761) (lf 12416622761)) (node (lf 12691900403601495359512) (lf 1026932871938015296) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800663) (lf 8191020978444014092300) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 286731) (lf 13872496542763149099064) (lf 6493974566855176880140) (lf 286731)) (node (lf 122606352326799) (lf 138547525812252) (lf 1153040262198132762) (lf 122606352326799)) (node (lf 4362559533) (lf 1117018059967332380) (lf 4362559533) (lf 4362559533)) (node (lf 1567320846287601692) (lf 1080989262411497536) (lf 1567320846287601692) (lf 1567320846287601692))) (node (node (lf 2885787659) (lf 3227913) (lf 7305604285601620901902) (lf 2885787659)) (node (lf 10846892702916925472774) (lf 1135006070465789957) (lf 1153049058962374692) (lf 10846892702916925472774)) (node (lf 11953940559313576148996) (lf 9372026940224896368670) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003056068993060733092) (lf 9298276037806919712880) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10805715085) (lf 3375425) (lf 7010438369321756573716) (lf 10805715085)) (node (lf 1062946280693907620) (lf 1080981567239487574) (lf 8560262135479863541828) (lf 1062946280693907620)) (node (lf 44535388872717) (lf 6862999539014284247086) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 1044959918186889238) (lf 1859787) (lf 1859787))) (node (node (lf 7969822190145161576596) (lf 3482023) (lf 720658409925640214) (lf 7969822190145161576596)) (node (lf 3825639461) (lf 837765192095219740) (lf 3825639461) (lf 3825639461)) (node (lf 14027448465) (lf 8855464075059188760628) (lf 14027448465) (lf 14027448465)) (node (lf 141303419314353) (lf 1022435875420307518) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1335443) (lf 9445854497302812360888) (lf 792710506405560332) (lf 1335443)) (node (lf 8191210140077751713934) (lf 1134993975837704197) (lf 792721501521838112) (lf 8191210140077751713934)) (node (lf 8389042221) (lf 8412490003615593103390) (lf 8389042221) (lf 8389042221)) (node (lf 17114587343) (lf 9150512914241415659596) (lf 17114587343) (lf 17114587343))) (node (node (lf 81000833945388945089052676) (lf 3195157) (lf 1153009475066789902) (lf 81000833945388945089052676)) (node (lf 3825541159) (lf 113258623778880) (lf 7231979457584931782704) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 8412526040109193527340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1022435872064864268) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 3375437) (lf 7969714097152671875092) (lf 10403111059)) (node (lf 105015240155303) (lf 1144039658738401380) (lf 972891874896052304) (lf 105015240155303)) (node (lf 1062962225558880396) (lf 9297996778346138517550) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980517101) (lf 828750299010629664) (lf 16980517101) (lf 16980517101))) (node (node (lf 15944730714125) (lf 3359103) (lf 8191183113528157863958) (lf 15944730714125)) (node (lf 12819308711) (lf 1026919677798285340) (lf 12819308711) (lf 12819308711)) (node (lf 16376168596) (lf 1080966172667019322) (lf 16376168596) (lf 16376168596)) (node (lf 2007267) (lf 1044959922079203408) (lf 2007267) (lf 2007267)))) (node (node (node (lf 319495) (lf 16980541676) (lf 1153040261258608652) (lf 319495)) (node (lf 88521290481808) (lf 1135001673023848492) (lf 8191210140623480274976) (lf 88521290481808)) (node (lf 12819325103) (lf 7527109338470707314718) (lf 12819325103) (lf 12819325103)) (node (lf 17248805073) (lf 8855401038958056620110) (lf 17248805073) (lf 17248805073))) (node (node (lf 43432789794827) (lf 3211553) (lf 828740402936217614) (lf 43432789794827)) (node (lf 15637815465) (lf 138547525812288) (lf 1153040263674527792) (lf 15637815465)) (node (lf 5436416071) (lf 963864884029161516) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 1022431474152505358) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10256524826167014998022) (lf 3227993) (lf 891794096254402580) (lf 10256524826167014998022)) (node (lf 26941189365801) (lf 1144050653720461432) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858300559) (lf 9298122879135705120814) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735119) (lf 1022431475628900388) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302559) (lf 95666571690012) (lf 972859989058846742) (lf 1302559)) (node (lf 1107989974287171734) (lf 112155286831132) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 135804250415255) (lf 9150548933142830039098) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114357) (lf 7305550241306580729868) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1384583) (lf 141304359002361) (lf 6493929531958414721038) (lf 1384583)) (node (lf 88255274378863047984037892) (lf 837768495797583924) (lf 972865486616985632) (lf 88255274378863047984037892)) (node (lf 35738356162593) (lf 8855364983772758523934) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892579) (lf 9298276023513268551766) (lf 1892579) (lf 1892579))) (node (node (lf 7600842271574514024582) (lf 3359023) (lf 7969930266636251168782) (lf 7600842271574514024582)) (node (lf 1417261) (lf 1135019265344110668) (lf 8191246185913173721150) (lf 1417261)) (node (lf 14564335817) (lf 9298086849239174463532) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052579048063176) (lf 1022425976996937748) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2214797333) (lf 3457381) (lf 7010456384819777716246) (lf 2214797333)) (node (lf 797232803100295312) (lf 1134993975837704220) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781650092566125265038) (lf 9297996781644673400884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992464) (lf 1022431476434206768) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 34636696838159) (lf 125351036682245) (lf 720660608948895770) (lf 34636696838159)) (node (lf 16711622809) (lf 1144026463994478620) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 1135019264605519936) (lf 16711885015) (lf 16711885015)) (node (lf 16712130775) (lf 5903633720499123699724) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905775456473) (lf 7674566187574735667212) (lf 77978150488493595035746308)) (node (lf 122606218076311) (lf 837756401169678366) (lf 1153043560733065242) (lf 122606218076311)) (node (lf 3959857181) (lf 1117019159478976540) (lf 3959857181) (lf 3959857181)) (node (lf 69825364418591) (lf 1080990361923141696) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 10403029131) (lf 3178765) (lf 8559982882616152113166) (lf 10403029131)) (node (lf 11342766243) (lf 1144013270459334708) (lf 8560081975002093977638) (lf 11342766243)) (node (lf 15369543875) (lf 6862972516317008347180) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798918) (lf 1022398488668962828) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14027071633) (lf 3178821) (lf 1153003977911222292) (lf 14027071633)) (node (lf 1062946280693858444) (lf 1135024762163740677) (lf 1153049061109858372) (lf 1062946280693858444)) (node (lf 100344827939109294114947140) (lf 8412526041208705155118) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1022408385213284378) (lf 1941613) (lf 1941613))) (node (node (lf 102815008776339) (lf 3375481) (lf 738672808435154966) (lf 102815008776339)) (node (lf 101716973740197) (lf 963865983540641820) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579089) (lf 9150620987438333214772) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464107210014896) (lf 124807723843652) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1089541) (lf 9445854496202495295672) (lf 828739303424589836) (lf 1089541)) (node (lf 35736342749209) (lf 1144001175831429150) (lf 7010591498306157215776) (lf 35736342749209)) (node (lf 11658900732827557789724) (lf 6862972508620426952734) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 17114587351) (lf 8855464088253328293964) (lf 17114587351) (lf 17114587351))) (node (node (lf 95117487743115) (lf 3326229) (lf 7305658328797149446158) (lf 95117487743115)) (node (lf 7046766629) (lf 125351036977157) (lf 855780692398161968) (lf 7046766629)) (node (lf 127008023060679) (lf 9371756731943835041836) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498697) (lf 140752723214348) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220629) (lf 3408207) (lf 1153009475469443092) (lf 1220629)) (node (lf 131403519221903) (lf 1117019160351539302) (lf 1044949469739319376) (lf 131403519221903)) (node (lf 52232238784587) (lf 963865983540789294) (lf 52232238784587) (lf 52232238784587)) (node (lf 15906676941) (lf 1022424878290599968) (lf 15906676941) (lf 15906676941))) (node (node (lf 51129237069837) (lf 3473791) (lf 1153025968278323222) (lf 51129237069837)) (node (lf 16577405095) (lf 1135006070465789980) (lf 16577405095) (lf 16577405095)) (node (lf 52232775721031) (lf 7600977394952135344186) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 1044959922616074328) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1368199) (lf 14093884496544902529086) (lf 1153043559793541132) (lf 1368199)) (node (lf 3422871587) (lf 810743599364210734) (lf 8560172043696106668064) (lf 3422871587)) (node (lf 140200551866543) (lf 918821190502973470) (lf 140200551866543) (lf 140200551866543)) (node (lf 14564335777) (lf 9150611994532729618510) (lf 14564335777) (lf 14564335777))) (node (node (lf 81605370723237347941498886) (lf 3178789) (lf 7674701296663068655630) (lf 81605370723237347941498886)) (node (lf 3959791659) (lf 139647037456448) (lf 1153049059767681072) (lf 3959791659)) (node (lf 5973286981) (lf 1116987273641459756) (lf 5973286981) (lf 5973286981)) (node (lf 128108608659625) (lf 1022439170734014478) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 118208171548823) (lf 3195229) (lf 1153035863748902932) (lf 118208171548823)) (node (lf 62126769446959) (lf 774706000279355420) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609573945487) (lf 9298185929530488422446) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114734831) (lf 140752723410980) (lf 17114734831) (lf 17114734831))) (node (node (lf 52229017165851) (lf 102258473926661) (lf 1044917583902113814) (lf 52229017165851)) (node (lf 66524279119913) (lf 126450682822684) (lf 66524279119913) (lf 66524279119913)) (node (lf 999917878962077846) (lf 9298194943326812946490) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2007269) (lf 5534689831825006821388) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1384581) (lf 17249067249) (lf 7305586271203111387150) (lf 1384581)) (node (lf 99517413499043) (lf 927840488210939956) (lf 999887084515459104) (lf 99517413499043)) (node (lf 35737953509409) (lf 8486466131094915432478) (lf 35737953509409) (lf 35737953509409)) (node (lf 57731139018789) (lf 9298194966416557129828) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473615) (lf 3244337) (lf 1153035863346249742) (lf 3288473615)) (node (lf 3288703013) (lf 1035941170838618117) (lf 1153035866567475262) (lf 3288703013)) (node (lf 5302231115) (lf 8855464070661142249516) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579047833768) (lf 140752723279892) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5972959257) (lf 3457383) (lf 693636812161368086) (lf 5972959257)) (node (lf 1080961228892078224) (lf 837764092583575580) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 44535523155985) (lf 1026919677798383668) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192074449) (lf 1044959919931719728) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86441664369572614550798358) (lf 126450682527749) (lf 1153018271965249562) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 1080977167783411740) (lf 1531963) (lf 1531963)) (node (lf 2040025) (lf 1035941170838618176) (lf 2040025) (lf 2040025)) (node (lf 2089207) (lf 7674521151578461880332) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 1597573) (lf 141303956283577) (lf 8560009903114404757516) (lf 1597573)) (node (lf 105014031999119) (lf 927828393717252126) (lf 6789149504627947126816) (lf 105014031999119)) (node (lf 8389091357) (lf 1135039055815114780) (lf 8389091357) (lf 8389091357)) (node (lf 1576329145188204574) (lf 1117024657037197376) (lf 1576329145188204574) (lf 1576329145188204574))) (node (node (lf 11476787339) (lf 3293453) (lf 7010483402019495477262) (lf 11476787339)) (node (lf 11745419427) (lf 1080966174076698682) (lf 1044926379995136038) (lf 11745419427)) (node (lf 8412634141899923931268) (lf 7895990184446622285868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288199) (lf 1022407284762116108) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1543675923) (lf 3293509) (lf 1153006176934510612) (lf 1543675923)) (node (lf 34637904994319) (lf 1035953267681312868) (lf 1153035867104346182) (lf 34637904994319)) (node (lf 112713566560397) (lf 9371756733043346669614) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 1022425977399590938) (lf 7584194605) (lf 7584194605))) (node (node (lf 12550660251) (lf 3473785) (lf 6789194535126662774806) (lf 12550660251)) (node (lf 828761849185206420) (lf 1116988373152940060) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16443449541) (lf 9372026952319524274228) (lf 16443449541) (lf 16443449541)) (node (lf 9445818463007429755056) (lf 1022435875957178438) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 565253) (lf 2072701) (lf 1153029266142167052) (lf 565253)) (node (lf 87045020344130017658339344) (lf 94566925991980) (lf 828750298540867616) (lf 87045020344130017658339344)) (node (lf 69823350956091) (lf 9297942726354516951070) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587295) (lf 9150621000632472748108) (lf 17114587295) (lf 17114587295))) (node (node (lf 918813498284261508) (lf 3277079) (lf 7305703364793423233038) (lf 918813498284261508)) (node (lf 11342766245) (lf 126452897726528) (lf 7674728336952530599984) (lf 11342766245)) (node (lf 127008023109831) (lf 8412553061706957799468) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500754985) (lf 1022405085873045518) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10182836931263069331460) (lf 3211601) (lf 7010555462912068419604) (lf 10182836931263069331460)) (node (lf 131404458745999) (lf 1144040758250029158) (lf 1153049061915164752) (lf 131404458745999)) (node (lf 52232238784527) (lf 1116988373153087534) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906480301) (lf 124805307924512) (lf 15906480301) (lf 15906480301))) (node (node (lf 51129505521685) (lf 125353386082309) (lf 891795195766030358) (lf 51129505521685)) (node (lf 12819161239) (lf 927843783054671900) (lf 12819161239) (lf 12819161239)) (node (lf 47834326425623) (lf 9150503897146556252218) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131109) (lf 17181728860) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 204817) (lf 141304358953199) (lf 7010429358823966933006) (lf 204817)) (node (lf 11476983971) (lf 1035923580867362862) (lf 8191246169420499304480) (lf 11476983971)) (node (lf 17114325151) (lf 1035914782559436830) (lf 17114325151) (lf 17114325151)) (node (lf 122060287901856) (lf 9372026966613175435342) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 96217938911371) (lf 3309861) (lf 7305793436785970806798) (lf 96217938911371)) (node (lf 11611234467) (lf 963882479503720524) (lf 7674737348549831868472) (lf 11611234467)) (node (lf 7047159881) (lf 8412634126500250615852) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915977) (lf 1022401787740766228) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14429642899) (lf 3162463) (lf 1044916484390486036) (lf 14429642899)) (node (lf 91882494582086001678942224) (lf 86865713807388) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609439694991) (lf 9298194936729743179822) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040911055) (lf 1022425978204897318) (lf 16040911055) (lf 16040911055))) (node (node (lf 34636831121423) (lf 9060220956) (lf 1153049058022850582) (lf 34636831121423)) (node (lf 11511308769138242388008) (lf 139646432968732) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1777753) (lf 9372062984415078187066) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 6789068428839538032652) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1646737) (lf 17249018097) (lf 8191029986742780477454) (lf 1646737)) (node (lf 125905692598437) (lf 1026919677798285317) (lf 1153043561135718432) (lf 125905692598437)) (node (lf 97322144410151951708749891) (lf 9371909846634584522782) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076771388835266596) (lf 9298276031209849946212) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5435957261) (lf 3227961) (lf 999877188910809102) (lf 5435957261)) (node (lf 7315234829) (lf 1135020364117164037) (lf 1153049060707205182) (lf 7315234829)) (node (lf 13758980235) (lf 8855473077860397006892) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 1022413882503069718) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12416393367) (lf 3391851) (lf 6125039690877872898070) (lf 12416393367)) (node (lf 12148170915) (lf 963864884028997660) (lf 12148170915) (lf 12148170915)) (node (lf 101553901283135817486237712) (lf 1135006070465888308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 1022421581366280248) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88521357615255) (lf 131948911755271) (lf 1153025968546758682) (lf 88521357615255)) (node (lf 94905178124557991190806554) (lf 1026938369496236060) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14966939803) (lf 1144027563506122816) (lf 14966939803) (lf 14966939803)) (node (lf 2039929) (lf 1153003977374351372) (lf 2039929) (lf 2039929)))))))
set_option maxRecDepth 524288 in
private def p38748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52de03494b704d953ae1d483cca9d325b44ce89aa929f26544a785ea865f0cbc15354e7a98252fc41854e5929622e64d088b8a97f0624a5f54e38a7a16ec57954e1a9be32e420c8caca9bf10742178d68a9bb0fbc04354c58482531445e54db929a22be4d188aea9b313dc28c54d789ae17aaa6ad4c31119534e4688248a7c3047c0a853d791fe23da44cd3d71131129e25393e0a9a3166c04354cf80aa015c1e849938846109c65a47ab933a264c3d554cd932a253aa65c8cd2993268445154c7929e53164ca88d0a987268c44c54c1831652fe08a808694df015402b83cc947710a4212841314760a0c53754bd89de20b2a5dc117010d52e62fe8830a96f236444654b58bd62246034889112a152ce0348585295b52b444754b189b605dc2f58585295f253ca56c995128152ae1b6808691b7265446d4b2f965a2cbc04354a9821a021aa53c18d010d52961b494a38eb60d1aa50c3d1079204bc0bf8162a93f0acc13654358eca50d24a4c99d1291504e31a860092fb1bfc3b7941312f924de3a385750dfe24dc2a3493b92ce24eaa4ec119010d25de4c78976a9370d4419354998c421802a4bc6390c01525631287050c01524e22f934aa923508c38a4935936224d2a00c6692801523e3828606a91b1f943a58854a917042c0745489a036076c7fc54878e1e181aa42c4ab0d2d520e3d883890b4e124c01a53e78e5e21f49f5445588aa0b9c9f35481859a0fd2a3fd14b037a4932a3ec5890ad551ee2768086a8f30b84a38c383081150aea3884090c0e0e241c5942a8327064ca3bc8cd118b2684462547591a651ce4488068a8e31c4c303546f91a223fe4ca88fe92ff067ca21493792fe26a449b546d92a6240e4b28902a8d717b42ec54698fee219aa33c74510a9260e4c186fea8cb1d5c43354638e66140c28254618fea219aa2ec8390fce21626d0c7130c1135f61c4838b196750ac3044bb58e2618024d3cbb5134e36846be842728a632ca4d3d45d1769221644289a6a8bf15d43b9545d885635f2a2dc2e70e295166072856ca8af1274294545585ce115c3b284050f6a21b2a29c73d26a5216e41d885aa8a30bb40d18408a89f12fc9a7544d8e9e216aa25c4fd0c0151263ac93b6a87f50fca23c4510e264f9aa10c451284151163e985aaa7ef0e0c9fb54438706114420343738ffa17721b8c37300fa0dc2a20c453269550fe0cf8608a87b114c436543b833e507aa1cc7fd02c20f42282c7590e29140628285010069215e41d87e50e96215a34dc6690d3550de337875f097e1fe4357543588ae21a2a19c45d10d150c616282bf0d1550be3378673054d2226444897d0dfd50ae284942aa85b02940d0942b8a0e00d2a14c4ff09f600d2426c73d1099509e1978374a84b25d44da54238ce219cc01a54218706102aa0fc6390c1150763f3861310a924ce4c78932a8371cec4265419934e26a44c45417a6aa261aa0ac71f28061dc447794139362261aa08c73f276d503e3a2940d9076215aa05c3590ee5502633687d10e6a1a2a9f2c66d0e724eda4d7d3e5135d4f9e1c193e6a80f21c443553fb90760b549fd4975933a25d2a02c2d90649500e16a835306494d669ac86fea80312ac34d53ff8ae61dca9fec11106e94fee221835127f321749f18324a7ef114420246fb8df61bf43b9831b0a914fd631b8600a7e71c2c30053f18ffa18e49f7c1610bb9215641d8854a7db15cc3b753eb8fa6211a9f4c18d07e94f9e0cf840aa7cb26c44d248f1931e23c2194c83b05b21124194885d27c723c44c789b6a7c30f8c03489011123261444853df870e1ee29eec48109850ea602282bf04b20a221cfc39f0f620ea29edc16f024204e412193d9915e4f5e4d188cea7ab04b43dc53d386fa10129e8c7fd02c54f3e1bd83caa79b010c1bd8387028d4d3e3fd934ea797138c2a9859ca793171c3dc53c7a78e489c15e9232a78f0ae415d9242a78b4f1493984dd24c94f1626f84db24d54f0e0218185010d1a8e33786a30e294f0612c8286a77f1f6c1d153bd80b2120c27c84c0a7770b0415f830ea4a7494c92b84d524d5156e2ad84830981494e26e84d924a54ee627084e30a514ede1708714a76b0044000848aa767015c1618086a76304ac0a353af857211c41ee53ad834a100c9d5c5ff0e294ea60958185028d4e9e16e873f274b13f438a53938566003c00082f704da4e4c1ad53a38312093a9d0c05909ce021a9cfd2810eda49b29cec66f0fe61ee29cdc12b073a051a9ccc0bd017e1cfc1875397821e093a9cac4f1104e1e3437b40bd808202f29c9c8f511b3268c46c49239342248a9c8c591010d4e3e39a87d110914e362788086a71717dc33053898c464dca9c3c7670ae14e160cc819d00694e0e28384c2920b26c4482538185060c429b2c6670f8e1c949b2537f82c217629bec37d074d1a263368688a6f71ff43dc491389fa181a443c88712254de61c187b8a6ef09f404353758c6a4dce2818600a6e30a0c9b7c66d093a1a429b6c38308094dae4d989079352241a9b4c38326cf0b9c202536584d619fa9b1c4ed0ded4d8645189a112794d7e1c18406a6bb140c304535b8dfe26cc9acc9a912fd4d5e3e083d510154d564d889aea6a71f4c42753518322181a9a7c66f0ec20a94357534d890613229a5c7f710d91bc603d808106ed1bbe37780850de1) (ReplayFast.packedGroup 6 0x1924294558f8bbe201aac6c7610d4d562e0868346ab131204260558781a2434aac2c75d0fe61abc35382c50df1037617480dd068d560e24f85a6ab034f54abfc399028d55f609793d0aaf7122c4908068a4eb259c4cb5263a4ea498c2dd9194aaf30f4c1d0555b8e6a556aabbc09d01cd55d63e685fb106155ce16886f2aae31efc35a8808aadf0ac4447556d830a051aab5c09d01dd55a69ea8146aacf224c47d8360aacb0a0c1d0556391da122aab0c49d0b4d557e3e783a2aabb22e4445555b8fa21a22aacc49d0bda1f5c2d355578b0e13e4a2bc73728ad555604e948aaa9b027407449498eca1fac43345c38fd226dc4da89771292260c2e186b10bbe20d2aa5c7271089552639b87d7093a1a22a9ec10d01d9541e39d8846a9e71d8c3178866a9bf42bc0ed9082a97f0b3c37954b1912623ec1b154a185b20ffaa4fc5bb23bd521616786f6a907042c076541585aa25922b4c70b0ad1500e24084c4829b1ad440340178296053400b888a87170e2ca4153ad843a4eb29fdc0512aad4fe601c9506926f13dc49b46fb8ea61bea9f0c83b27f14f6e0299554a73719b4a9e5399a99e52824d8c353282926a60d393da934701049cc49a1820652c24cec7e92909266e3a893fa86531d4419449958cd255324c7c7fd2a75263621494de930b01349f049838cd253ca197c057065d260616694be92f700f4a4f49718e92500a4b6c185273519e63338678827300ec09c46978cd21a5a137c03d04dd09c601e827084db00f4136448d807e1232245c03f0915123e01f848e816300e405840b3807202ca056c039015902be01c80ae816b00e405a4153809a054a0a8c04d02a105560268154829f01340a7413d807604f2069c04b01a5035e02580d681ab012c06a40db8096036a06cc04b01b10a4602782908527013c149428f809e0a3a09fc03b027d124601f8490852b013c14a413b807604ea257c051095d12c602884b0895b014425644b380a212ca42cc83b10b11a663348698926326a4498496b935225aa4b3c9b112e124764c2891c91cf261447348dd930a237244ec985113923e64c288f8915326144544943930a250a494c9851251246e4ca891a91cb265447248bd932a22f2458c9951161249e4ca89269197259c4654965931e260a23fc98f08fd257e4c7898c92bb26744cd4957933a25b2486c90d12b92486486892092ab24344aa4947921a251a496c90d12590b6e4b282da923325944bd490b92ca242a47dc96511f523a64b288e891bf259446f49159346255a476c9a31231005e4d0801691c726844af48959342238a37fc9810dfd11fe48a847e85b723b416d4069912a01a2449c89300d1223644680689117222c034544d907651321ffc83d07fd211641c884490bb20ec42e467b8cce19ea33ec6670cf919fe333867ea70701649c1554580b25522a92c0532a89522e029948aaa0319bca8054a58e6254929b9c2dd294918ee31d9372a7a301549e854318cda50c29eec05927b950763a7941c8ab701642ad53c1857e4f029d4c04327514ec602193b0a72b0b449ca42a780ae0a9a262c0590989132602c84c88987016426144c180b21302263c059098d4d3602c934c850f011414340c38082030a05fc041017d09863398260890b19c424241478086051a075c05301d503be02980ee8d5f19bc357416380aa058a076c05301d9039e02980e681d3014c07440c180820302062c04101891a2e336868a8d1f19b434746ad8cde1ab2355c66f0d551aa633786a88d4f19bc3534285808a0a12145c04505150a260228288893f011c24f468d8cda1a32348c66d0d215446029954aa5df0114977542f8e665442813c057285d220e17d82f7204d005e4418016aaaf133ca77555581ce027c0508714aaa744240e99218aaa35544aa98d4106a63362aa9c35706b2329aaa8ce211ac20d44683554f898a19c43dc40a78e221c3c0539422aa9b1d2c34c554b821a153caa255498a9a4e0aaa3c7af0f6620b2aa2c0a101d1550e029805706895506aa086130c3231f2aa0cc730c2e394aa9fc7cb0dc220b2a9ec6730e220a2418854b98f9a52e2a9dc62d26fd0fb61f783ecaa731fbc3e685ef106120de3f785d8906b20d43d68836aa6f06040bf883087db0fb404355359c3612ac7045533aa6606fc0e18fe6aa6745740dd9050aa631fc437683ed105d54be896905d0a7a44aa977c06f004a0a22924d0db25e614f497751e7a48e427c29e9248a30f1994102865ca14342848c381e523cd54b68f7918f03ca42a2a95c7cd0bf620b2a94d35512d1549e1708310aa4b010402385930a61548e02180470b5d54860d78f12aa3f1d642c6856eaa3b1d642c6879aaa371d543cb4939931e24e2a8cc62528c953d602180470f9a53d2a8bc7f1070654563e687b8aa2707fc9d15511808201141b482dd0621542e3e7950aa9ff0d44a7f550f8e1a1e6aa86c3ab0f71542e021804506f6542a477c9b111dd542e1f583a4aa130aac7b354d5a9aa01a2a83c06929aa02d2a82c75b05ce113c1a55503808601040238fe90cee3f82a80c7550d5153fe16a8324a9fb1fbc2f8882ca9f717dc41654f987060f22a7bc5ef0ba925be4c7896ea9eb17dc2d648a38096268445180d4a9e71d2c34b488f932a223c03454f1928e090448688d4a9df160ca56d4ad00d153b661c84491899)) (q (ReplayFast.packedGroup 6 0x17dc3d287bb106a54e441886d5172e1fac5cd84ab1746184c2e1941c90832e543dd87bd173e17dc2d385ab0f8a2e341cc87b90fde20543f68b972b122e6c255884126515b9e43f872d0dc21a2c1ce8834adcb1fdcb3956e38d620d343b856c190e24faa9b8c3592579346e3a287df0d825b04a064d178e7e4dc2689c4fd192b141c24f4a598e36345c3e1842b086610c420f88450c1634843b588512dc6296464c8d3305c24f4c21c837d0f861c6c3a2876b2896184442d89b712de34fc39f87db0bee169c243867f04c60e84187831507e202ec1ba4a5994b2295c64a8d131a364e24a1582e109fa1cfc2fb81a103460e2ca1187152a2a1fb43b456e38f861c6c3a286c11a221f7c1be87db2af2503442a84390c222ed49e95579936e26d44b7895d0cf6202413195789a2f345c215841f1a415b863da83a0adbf5b2c4db56dd8fde5b5e31085d4ab23189c3014d17adae182c21584311a2e34e469987d92b21345e68b8d132db71f5cac8d59128955b5e38d8845086210ac21987bb0f42344464c871b0e8a0b849e98439281a26dc4af96d70d621dc41a68d392db30a0c39c830eadaf5b5c1418d38adaf24b469c56d592d62622b23d64713695b4e36096d18cf6266440456cf8d8219e24ccc96b13315656aca899e8dd312745c946e78e6e14a4297868902261ba43738086ad9b0c5c189827705c600d2b65c95f0ee15b263f883eb279d5b1e9aa8854ad8b067c48956c3a82e2152ae2c7392b895b06a0b876e90431bb4a7a8086902f208440b87b8ad7f0e4c136413182621ee2b5ec095020e02f405f965101ce13e43b395daad7705ec0a387db27a24f343dc56b98ec20d0ab5bc68111155ad60c085cd02c5571e08f813c8a631bccae386f88a5714c4382852aa9e3040ca78857cad670e241758408ad63237c48f56af8d2a0a42b56c279125b1ce434548eb820623444a082410afa073c299965089671a5414884b3125a23aa340c8b9112a053c14781cf0632039a290c6810a42127ab55c7070e2614b23c1c1bb01691dde3c187770e295aa60dd813aad4f209c1fa56a5a98623b4058849105de19d414556a38242069c09d56a1925a230ab4fc47d09155a7603d80be8adf04dc2d645698ad215bab4dc75d10d90d7e44988fb06bd5a66245892111415a5e2dc8c7aac0f0204b034013829e004c147569586ea0b341678834ad271fdc435569189ce131ab47c7ad0b55576e39f95daad1b1db49a448a38126228ab45c4d3111d501e3fb9406a7df1ff49f756898ff61d8415286a8ad0f1c14389830ead0b1cf4b41c7d5109d149628e85250e290f3e29287330b390f1e1e787b5078d5a060b9811f0b76054ab3fc59f0f7159f645e8152acf704cc3dc56798ebe1fec3545677823e04eab3ac13b2c2e2612b39c37b0f71097612e8288ace30e6c0a3566f8d0a0a22b36c139001a02b2b35c3b9075a1ee2b34c3bd0f71599eb04813aaccb04840d7813aacc722a44b156618aa21744260565f812e02fab2ec08b01aa02bcb2dd4c31149596609c961702a1595e1c38034acab022c06b48c7824606540a888bd118d594e0ca88c5112d594604a810701d1593e3db87b3079959361638288a8f7011ca3d564b89b6040ca7756499afe336420a8db2ac8f25744045645883e10ac6d6564387660ebca80564181ee03d4915563f812603522c0c10301f2426a2bdc57b00c61602b1ec7fb0d5d58ee26d8faeac73094c14956379f3e3d8c34a8fb6ac6b237c44956338fca215ca128982ac6304d401a540389c2500ab17c7e510ae55c4b16c95d136958ae129826cac530c1c14356279dea0e547aa5625881e106c5d35623ac46103420a841716f1588eb118b77084632e2b11c42d08422eeaa70c33302160dba4c6d4e1131a104c2128caaac4310a45d3561f886210945bc537b87064deab02c3832c0958763f89514ac37043c06256198272585e45788baac2b1d7c38a5613820e0312b08c75110b9583e0f2909eac1b0adca39560b8706114c2035609913a22cab03c07b06e9581622782e70815580ea7285e6ac031f7c42c55ff8f9220b2afec2a507a157ee0978162abf31104afbc2d52b7d557e1f5955e90d31fdc2298868abeb1cf442455f38fb657863f895e0ab9f1f7cae755f18fb61ee29f0c75127c157be3af87f9097e1a9aaf6c26b0f8e19eaaf5c44d10b157a622695e78ea2216aaafc37b2abd57963ea8848a8671fdc3b29432abc71f843d555e187d620c2aefc2dd0625577616e8346abb70b7438a55d981a212ac2a555d78d6a19eaa7dc7eb29f5575614183a6aba7140438a55d191ee23fc1f255658fb25592ae7c845135e2162ae6c0d10a95572e3fc87b8ab3b1d7cace55c98fd621aaae3c7ed0d5d5716141868aab870df420354158ea65052ae0c6b10d514dc63eb9370ab7f03443a98326a8eb51d411f55bd8e260c4aaddc737050d52460d181a108065242adcc8630f7156de2d585a90fae127aadac4930b4d56ce9eb8362a3a30df41d150fba3a2076487d55b1915e2232ad7c2830e721a421c5c91303460e2aad6c2e1080956aea56857eab53111442c55a78e421f0c42255a5813e03baad1c2e127a5568604c80bcab3f09dc187559d897e159aacdc6010e0a4faaaccc7f30eba219aacbc927128156564b78678ab271ac425086a6ab2313f439b849d2ac2) (q (ReplayFast.packedGroup 6 0x5d84bbc978f8d761b04605578d90fa211abc5c6b31b355e269d8806d2e6d5cfe0bd973eaf0f5324069489991320902ba3c66d0ce65d1abc2c7af0b4d5e0e0b48150af03247445f577f80a20134782577d8f6619bc33885db0bb21544261577b89e61bd2bbcc66d0cde5dde60a86b518195dd6336867305960a22bb9c2cb06215dc62ab9650ad3b025cb4e576f86da1e6a9cdc07300fa044c08c939aaedb19b43379573297e3dea48cc91911255dae33786710b8a1312bb4c1130f35274e4e989d5010d5d9e274849e94df1ecc3db8a6eaecb181cb9bc0432e6d5d8e3d987b70cde19cc1e583cd08b60a9abb0c66d0cde5d7e6078c1d0d66305abaec06912421242badcbc50d662f0abacc66d0cde2ecc5d886b3175d5d5e336866f00e201bc37957559f7a3d0c0d681bf2e763c9477a806d27615d4eba98eb103763bcaba9c1bf03863a5a9a8c70f26a15d467c484771eed5d3e79f8f8708ee3dcab9dcfbd035a5ceaba6c9510bd5091e4478246ae93063404382cd2e915d2e1d48342ae930b2418854bd8f661ebc27894bcae8f0b2414457439e623ca41c98ee09ef73d147c584771ef53c367d18fb50b763c32ba0c7af0b555cee7928fbd037e070c77a8eb52e6f04acb34c0972845580e336866f2b8b020c04086f2aaeb01f408a810f273554e63e8884e8c8f1d8c323934a964f1d143ef940c951b1f64ae24a8387ea1ffcb0181528ba701342e99082912322442f246a58e021c1c1a345d3809e42e476d805121da174c352966900a243b402790b90ba61a8488486a52e6e3b6c3d887d7076a0ea486990b3151a43f4b3f85a321ca5cec83345d3ae6e013c85c805121da015476d83c5077a0ed48698a830b9a174ca9c90fd0fae0ea4aba90b3151a4422541d0d3009e42e402890ed2806439459387cd0fae0ea4859957522122a3433b90fd1506168cba05575858a5d0a593c05121da500c869804f2172553c04284e509ce55d487e8b2707525cd4ba2c7390d112c9e88490e521661a3c593574389ce1bd2546c7d70f9a2c9c40290e5151a1694ba0c39320cd5cfe0948146ae6f1f6c02790b91db65cda593c8050cee2c9ab9ec91d12a15cee1c9867715055ce6281856c8ba7174c3dc424791a2091ab9bc3c52cd14f469e89668ae6b09641425727822202f2b89c2c1059e1ab2b88c38905d61012b7cc69105961a221c5c38b12255b3e39f83148717007c1be87b10716124c2d7959d830e4ec29aec7bf2d9d35f640a881f0f712e8e3988597021e14b25d0c1092aed2e5e3c5877f0e292d6602a8053045d1ba63748b9092d7067c6be935c8dd35c143748ba32b3a2d642228ba1172e1f9c30b896b10b1578627e8604ab3b5c9ca1f543d87064d760cf8da108151ba6b9386e9173a1d5ca204ba1a87a2e8caf08ba12e4e1ba45ce96f9172a16345c8935d0a0625ac0cf959d16b22e6c2228856adf350f45d195e117425be44b59710ad4f0b440c496a6ae231d3cb89971110a95b1eb638996a87b5c9c3748b9d0eae1fd4a1e573386fa57c2b98c7c92be95cbe39086b52af15c9eb938621172d232645488c8ae5b1cbcaf2479f8fe20f2a3cec79f0e021e72b95c8772e495c9eb9386250c462e8c3a78b94ae531cc42c98794ae4f57845d086110c4a2e8c3f3896b10a92676334899cae4b1d5c434572382fa058ab86c7f32e195c8631b886cae3f1c3ca8a571da8464de2374c6e91746114c3748ba32e3718945c6d34b0c4a4fca374d3890dd112fe25f87f90ba925ae4d98b9112d610945c65713a91a50745cd971b172d534e44794d297271fc49bc46e9abc22e8438d9713172a5be43a2971d17361f94a4689b7136a25bc49c895f12ba5c7c2d585a70dd22e4c35886bb0d662e7c5cc88330cda1ee49ea837d2ad95c7e2e185df0bee2e7c35d880697271ba435d86b3173e2e643f7849d172e2e4c255857509ee151a374c4870b861dbc33c86e8ae3b1fecb8e46e9973215d4374571dae2619bc9bc571b8cde4deab7cc6110c325be2b8cd43b033e1c4c2055713abc25c4c5d057178d82201ab8ac38f0cf55c4e5c884250fb62e32b88c7df0f9a2e7ab87c73b26a55c36229969aae17121c33c536f8fae4dbab84c6210c055b463ed83a0abaf1c941ea826b2da12dce4cc867a939b1acc3a196f692d70df4a2889cf139a50ac0d0942312d6170c5c8842916e60b8420287db0f721fc43fd83b3173e2e6c1d0826305062e6439095d6ae0f1884a255705abc22e82b81c0fd06b602b4a6188f4ae03201cb7fd2750d2d5bd61c093d5074d57863e995e1173e212c438887d17462e445ce96f5109d5bf640496fb92ba262ab7cc603033e2d62b7ac73d2dea2dcc2078b8eadef1c7c1ac8770adeb1d143ef85c30e0e1c5c39e873516e62e641ac86c10ee2262c4c3895726aa19eca06826b08724f4c5c656f38da61d543ca56f18eae5182b77d62d28195bb6312886685170b2c14555e190f6212a2e1c7bb0b862e643e187bf0f8e2e845cf8b8d0bee21ecaf0484189da127a2e1c7bb0b862e4c4208ba10f7a2e7cb74c5f72ac1170e2e18ba110831cd43dd884e8b8719b43dd87bd0f8a2e7c5c685f7271216ac2d38b95093613dcb738b9d0e8e15d442085c310ea2e8cb748b9b0fda5bae36a8832add32e5434993dd0f4a5b745cb47a58956507430989b71272151a2e1c7bd173e) (ReplayFast.packedGroup 6 0xdd2c83c2212a796416026816d111d640e158867704a609bac80c7cb0d1563fe086855731fb086caa658fb824205cc0d9813ab1f30af4c7bc179111d63d63998798b12f05e4c4b400b807e246c447800b091563ce08898b0b1e3042cabb5361a6c215f22b8c70d0e2615c2c77c393027d63b644e895ab1d72394147566d83a65f9a145c68700ce22bcb3682ef05160e3409f566da9860b2c343806700c6132cb3680b5071a142c1448033305963a6380870d061d639e47c88d2a71b0b3c9c658e5814a028c38a58a78fae629a2a9c69d0aa6130ac46c1133119638e1bf8034b1c300cc14358df8c1263760d08034a97705f4a5d573dae7a122a439c87328c9636e196810b27b5145e27b8516b1b30d5c3b858d78f92541ac6ac6710cde1ecc2ea98d389c6130ac68c183049d633e2d485a7319b1f6c9d84349a99222e406a800d029d0d061a4870d0681632e3a48326aa731cd4a9c58c9a7a61f54c63c707109d6316068905eb187025ca439832b15b62b429458bbb1761802c60c27904c162fec5b81f8b17b0424aa658bb82fa62e6c098606b16f232c4dc58b5805a00c40d28606b167043cc58c097017962be39882cf0f2251ec29458ad8e7e02f429558ab8eaa1a9a435c63f10d55f0608f97c0acef059cb3b58a98ba2058ac53c72d0d1512ce07480e70a660c642595835898260d426258a58a260724c51c08b31454dbe39b936e903b0c8c40e58a381e602bac37c53b30dd6286129828eb13f149405f589d807e1354a394899913202bac4dc4e5010d626629985b109815dc61109770b12f20142f5589589c6155426058938ac662461079650b11f142c2be588d8a4602fac45c1cf049d6226a3988d30481207634a8294902720744098130ad33143cb4c9874862f165c24f430d861a1c1c18b5887ad4212c2bc0c7fb0de95a0623e96812f02123ac42c18b302d620e34385aeb1031a1c37a587f84025af2b9ed73d0bc92496492848eb0fb0634c26587b835e61cac3cc4e7098961de08780beacc7043c05e461f81f214fc06a96630c3d61d607f850f015d61ce04680aeb0e305bc0ee985c8c831fd43209814b0df133c25654c582d20744a628150afe70b4404357c182ce5fccbe0586d83fe57eac35c08b01e60352c34c13102c5619e0c693b2b0cb0eec1e187b8b0c713942605861919e0922c2fc21b2d79617608f97eeb0b714342455859812a041c05f58578426606ac2ac129043e058aa86c3b32a19614ea25965eb0a30b2c9d0584ba98623b4c25584f8afa250449e891b2992122c00880d4946f168cb354a35946e28d4043584d85a20fd2c25c5150386122c00880aeb093025c4d1584780a25a2ac22c01b0046021ac21c0190042021ac20c4cf0a7615f2c18c217306159b6a61966cb07f1454057583d89de15442e284c0b077051c3e693d4b073014423e957ab06f0b4437a58358ebe1aa2b51c16f2d4560ce04c809b0e2960c62e4981ab05f00ec12488cf11a222bca36c88f001204ea1f2c5eb28da0f92c16c687093d60ae29f81e101a960a619180d2ae6b0afcb9a582783ca58fabe8c03b2fa1609610396bcb0472f0c5d784191821608623e8695095d607e10c95768163022c28780b0aedf1cccbb7581d8fa6212ac0dc1812bf5606608380bcb02f010408780868a9f153c2ac8714924b23b449258158ec621b2196c32d066e1c52c09c2172bf560462dd8150b01f04841c98138b01b020404186a10ded602e0df94c78482531c2f258098d0a0ea2c03c1810b92058ac02c25311d2240c46f826d051e0d441ee5803809e134c34a8893300323a4149560d807a05b402684df2c195ffe0b4812303a253140a757fd824206cca6dc1730276536c2f257fb8abe5492138c2ab04a609c2bfcc2d105921a2abfbc5ef0f9a16b2bfac167023e07a40d99674afe7585c09d42478202091abf8c7310a5d5fbe0df97ed84824f6409d57eb89c2158cac4538d82324e32bf4c03f09ae51cabf3c09301a53f660de81ab1fb15f961878315022202fabf1c5bb1e1d1e0e07d8782afc311cc23a8f689eff11cc2348f7eafbf0274a1157db83563c92b34d7b12cd15f0e38897da9e975f0c7a583951dd15f7607a8eceafb70c54be28312afb31db479d57d787d65d1abeac1672f83047c0a74e3f8d7638326c8c6b31c7d3636336866f1b1a364435d8d8eaa135f047cc84d51f5d3d1e7a395091ea95f4e1ca962aafa351cc459813aaf9f041c04a80e6af9b01140208314af171c443db866d0ce61ebc189830f2e6e5e2abe5d473100a24041f257c9811a02b2be3c8ff275d5f1633686732c995e2e1d182889b2f5e2c6cb57c387220e3c7714f47856e0ac47a357c189ba13647ca54b784a652dabdfc1bd03563b7abdec0fb02063ab2b36c8af2cd95eee5f386b517c95ee639e97b78f5e213abdac10b06660dd2bd9c3af2bb95ec6010806b017d5ebe1ce9746af5b1ebc2d657ab809e5ea60258ec2af4f025407557a5868a0d0c22d9650adf75bec3b857a3af463ddc1568f66af470aec1588f58aed71394bb557a1917e0542bcfd7611f855e7603e807b07e9504e262941309855e6e041808507e95e663b68f72af2f06fc7854d1b8e32346abb0c66d0cde5d82bcac65b108d5e4e0be8209049d55d60399574af23194cbbcc70f0c0153960a894e50bc938663598e18aec3)))) (q (q (ReplayFast.packedGroup 6 0x1d0ccd05a13851a64f2d08d9c7173d149e0cf8526b41f500c2b35a0d84b20f32d05c259054d68263a186bb0fc21a62d03c7f50ba9681622995a28d1b1ce434654cba996090244cc08d01f606a444c5a03824204e2b0cd619029d680635d87e1101167fe5468bc28a4f0e0c29358b58d7662d2cb6c45332d964961709924b3fb1ac441959fb8e8e1dc2ca5c3853295181628186230c0967e6b3d81a4b3ef140ca2c59f58a12141cc71803504ee0e82cf9c45b2bf967c63928678b3df1f8434b59ed8eaa63d2cf5c6690e9a2592cf4c74733b1679e3b385030e296796b44995d269d678e1d78346b3c3080c12759df89fa14bc294864f022662c4af05033a06a143481959dd8106020437c59dbad7e189cca059d98aea1dbacebd35d2dab5b543b759d585860d02ae0c8f112be0c943b8828d2b81674e3588a8cb27b0dfcc9e59d18eba1fcc35458158c5e6052ce7d27d215a07c48c9593d85be64f2ce6c7050e260c52ce5c625338d672602280410619671e3b2845d26956716208840f1711670e0168031034938ee38e87191c7567062c395d589f214b23ecc7d92ba94e9639893a4b37f1d643cc59bd8ff25402cddd79d274566e691790c303b2468acdbc08100f60dba28dc4f70a3566d608880c0b3671cac4b259b1859a0dbacd7d18d03e2429acd6d0a9231e07c493b5927a35e49048c181f1213946bec9391af03c241c2cd5d10b226607c482e59a9a03a3f2c0f88feeb34f108c62459a585c20df4204545f8e8e517acd1c1e120dd668635d8770b33f109c619599d9d1e39ee73d86b51d0947e63608e888a4f114c205870d2881147e28f85270e2940de8fc923f035240daccdd60732f55b4e38c96d2a54360cc05f5237a54211d491b5999afca025c18a59978e321b049ae96d50ee16656380870b0a51664e9b48370b323121c9ae598fa6d232a2c63d8c7081166363a48770a6d3113c9b4598b80d266264a3857c9ac701fc041824e9953358c6548d08b30f016425e8034b30b0b0c1535983822662c2cb3d3c106860d2c1639966adff5bfc40449cd8e321acc4e696d52bd9259e4b38986b3031884300870f26f565fe0c08162b2fb1bc4cbdc115049d65e615296b89ac70d641a88d62abfb1fecafe4e798d7639e2cbbc0a5012e14b2cbac31330b25772cb9c05500a608b21bbc11906ed32a61ab8ca8a9170d0ca45834ab2e30a7c1a2596fadf21bdc344596da6da1c349a5596b8fc21d0c35d869924ea2022cb4c68b26c61a42cb3c10b06ed659634896f905095176222861728b951663b39458b2c7025c0615961adee657e4448986b2bb0b4427386f8b2b71ccc3cd56e18f5a5b82acfc2df2b3d65664b7895f0cf60bdc3b8595782fe058acaac2a50ff65a241e486b107a62022ca9c6b10ee1654617393d2b29f0d5cb6f409faad603bc04f8408b29b04a40b1594b85ca0a7c1305949ad124d3c273855b0c0d651e3ef96df08e264d2ca2c7210f8619ea659c381196562d63a498b4b287142401a59418a0e1802c9fc4fd282164f613b8260a72316549c8593b8eb2188c2b659398e6664de170830eb26b1b04c99d647164d5b7e3a28719164e1b04b6f486990d21c34c9259318be2263ac97c2e126d964b616e87330e2964ae9a79689317f139c26054498e66140ca2456cf8ea2186406898bf10b9593639f96cf2c9a0c4ab7ed6fd0ee1642e01582df2fc963e6b168b26a9a31664a684017809a005ac17c16f305d0f960bc83e490431bac41046e78f961b9a9adc83b26b55cf626b973cb00b0ad4c0257ed82de5fb2c05c177301561760b4985cb0731334c1c58038562600abc5c7032f155fbe0b797eeabaf1f1caeb564b82ee592aaa7c0592a9d24de38e8936b1df05e4c8558d989be63e2c5ac71b31b1531609194c4903b0ac440e461f8126187ab40c4d12d01612e07d984aadcf1f3cb7356bb82525aea3d2c74f0f4926c63a489b0935300ec4d4589789be625ac15c17131dd52ee02a94bab01f05c4c07582181f260aac08c4d930415f4e0b69810816303e405856bf8a0e62d2b57c2ab2fa559a60209668ad5305bcb54565d81e65972b12c2b12d5d587e15a96be882b1054b125571885e587a1e7c113079d53ee3f095708cd721d4a7d447f8cd611fac8ec111323962061659880b20f155cc83452189e214822a9c4e70aa559be165966eb0ab05ecc2a582d89da60b2b15c2ab2c5555d63819574a7371c0c9cd535d8e324d72be1c7032f8526763a6899cade71cb4b79566189c65982b2ac0f32ca958a61639628ac8303e4b204581820a1602ab0c7d72ac126563f28994930b059c4c249838fca260a197c2c1065d25b6021896caf0f5e1c4794b8f8dd22e3ac6bc87b31ad606604a98188ba7012c2e957a7820e5e9a323c45f0c8d5a6e3f9969aab5f1f64ad7558989c25622aa2c4e32a894f7627093dca78301149e059298ece03941a5535b8cd24d6c42b592783b20774868592588a64db2c71c38131c5648e1b495de90e71fac43959218fee59eaa53c2cd294d647e24f802d01816476163830706ed646e16786f8b233044c06259178fae1a3ab58c4d90cee02fc05e850b05de1244b589902b22b1cec427591391da25e2c88c4e30aa2131ac40c4ed3101643e2d287b8b21b084cc8687672aed6436109954cb21720141f146ad8ff21ab2c84c08500fe) (q (ReplayFast.packedGroup 6 0x2152d90c4e509896a2614f82e5068559161ab945ea83302740d24dd7890e169a6d6d6092ced3306a0c9a38978b36b4b228dd7178a109ca298cc0aa8b111430c944ca7eb189430093890bda6a249fa93dd2a8a01fc2d498d10cbd6c7e3eb849d0a565be49c857f389e25fcad8ed10703b24772d8dc3d50f822022d8cc35928bd6c5e3f88832b62b18cc9f99492a70f0394a2c93870b161312d3cc62728955916b228bc4a8631f7c42a5363a8624d8a321c7d70d1512e60b087fd0c86039422d822d34f212e414c85d90316021c27284ef0ad112e622d864327de50e4c9484b905d2595ad3cc0e50ece045c08a9a78b62717b44c75b11888a2f32a5bc2ab296d004e45e88e500256c3e04580d2b61b1f244235b0b89d6011c029810b294d5656a7d86b52b296c26301865f360f060c9d852db88de4b6ad82c7310b261e62d81c0c332c60bb42045b01805201ec0a354e9b28a53a4ad35aff91f60d6ad7ec411081e2e2ad79c73135e56bee08f97d0b5f310642098d80b50719b4d4159c588266712c9dc58d3275653e221994eb1df0af4c77461f83da187a1c5c0270715690e3969a42b54b1f9cd525a6b8fca69aad7bc621106d065e38881969c771c6c71d59f78c7a67daaf6c7252bd919ae3e6866aa92b21c4a4a56b7809e5adab97c7c32e5d2a0e0b68a82aaf31efcabc44b3856212cad7ac07d0df16b7635a9add29f566464b7999093332664a7d5a4f82de5f42a99cd4f1abe12ac6a55277b49e042c1165133aa6649dc89981c9203952563129495108e18043d6870b2dd968f63f99a3cb5e7164c3cd58af8e621e54c57879ab5e31894a255ae981066ba23eac7d52a0d6bbe35d86b51b1d4fd69fa937527056bb60558cf0b5d703949c35ae980f61672d73c6c11825231e04988c68c5721dc3155ae599161aec64656f19c2a1b04711462b8c565bc2b2cc11f2cb1517e38e945eb5c710442098c26b5c318043829352b5bf137c4485add93326adad6dc36931e96b66208840d176d6b5e240849eae8b1f5cba248c783ca231ad6ac7450edd32ce31c8cb2a74f19bc3b093a6b5a739643698e5cb4871d54d21570b8f3214a4358970aab1f1f5caa4849d0d62563c2d355d38eb2574aa72c16d29c968763b79a1d0a315b8e54696e32db16ae63ed85a70b561264d5c5ad18e3a6762d67c1bd22256b36187831304ee00d4b8e80970c0d6b2e2d585af0bea127ad0bc727342d6b26333872335896b1e24f85aeb58b20f43a882d912c96b0e3ea884ab58309dcc855abfa6ba5c5c24385df0b4d6af6d5e81cd038a404ad5ed24d038240e2b8bc7bf2e2d65663df9958b57713ac2d75ab9828a021ad5bc7bf0e4619ead5ac73d2bc96ace3b395dcb5634f742ed5aaf85ba1d6c1b48342b55b17643fc93dcb5571d6c1a25aa98d76267225fc5ed097d6a9e0c88602b54b1d3c309885cb53b1d44d4e5aa385ba0d12d50c30106121c52d4fc509017d6a763a78d4ab5371d5435544b78db61fe43aa84b70d4d6a660e29128abef0d4cafb44958e6e50a424a8034ab971fe42ec4cb38ff2572c65985d4b52f034430c90da892b12542945a9585c20dbaae5c66f2b95675e36099d6b2b31b04cac5a938e362112d48c2cd27856a3e02a8053044d6a3602380410a5d32ce1bf8cb3097a4e12ac9c02f0349091627b876f2b26151a121c24300be09124d7d54b135e5072d45d65131fe14b23a9c2d90ea56a2631b9a06b36720f416b84f733656a1e35d8696b50b1f7ca335a838cde1bbc7e15a298ff668a2c3bc09730ed6a0608094d2b4ff11245935a7db1ca0692d3dc0e50ece69e6a2c8713068d24164828968ae435c8438593f4b4ef1eb41e647538ea613dc4445a758ff662aad39c70d06251a263968688b4e3141c3045943b282650c3005a6f8e9e186442a5a6d8e660c4ad35c74b0d3569a69b49711054d699e39c8288b4cb1c644b25a2d821203a2b2bc3852cad51869fa870b28c15c7638985070a125f3401a409b8186658c04d8606ac170e0ca28960b0fee5c72a0fc6390bb20854d16941eb4c7011402183a6b4c31d24ccb57218fea5c82ca6c17b3299697e2219a58b4bb48a48d081d9217957e61a895f8b2eb0b74399836932e9696e3ac85890f31502e38f940ab4b31d44a065a57a6aa2c9ad2ac7fb2a01694e3ad93a6b4a31ad4a7d92751329693e116822b013a03aaa2dc75b28b564b63ad992cb49b0b041b75a4b83460684a115a498fee117c4355a47a4f645840dd9054a8c318dca305a458c7e524ad21c6d30f31575639885892ba94d2e86c91b303b24932322c45f0c8a4d2ad20c22710ca08a2b0cc11f02ce5862aaed55d02a168fe0e3900099ff33dc35a8cfeb47b1d743535a3b86ae6632d1cc3570e921dcad1bc047008a1a42230c76508c221b2620c43b188168d6a45829f285968ce2c99a318e62578e27e852c833719a4af141978f660e0c22894210336533c0cb9422b45f22c44a05a2d996668ae38787b899670dfc6595a298ebe1a9ad13d8e30f716526c9599493281689635887ce906f17c441b47cf8fe21f3c1f58832b2cb1f2ccb24c35986a08d45c55a23a9aa628ad10c4dd111d5c760d0971cb43f1d9c2b65a1d8d62121c3444d0399fa1acc6815a1b8fda1a9ad0cc7b10f6a20cad0bc4f712c914d629a8964b42b015c02c86ae91cf0a3c47388beb343) (ReplayFast.packedGroup 6 0x2d246cf88333743213c4404d9f8e061ebc4279bae96936e9c73e9bb11b3e6e946ed8b490cda19bc3399b8505966694379936932125e2adcdc7b30cda19bc3d79ba10dde0b2cdcd5ba79cfa6ec46cf87b70f5e0e8273edbb11b3e19b473e866f1d0e1c0c3d783eb183a1ad44279ba6b76755d49d15bb19c466ec42108d08b763388cbdc84251d216ebe2fb8880b75b17dc4195bab8ca61802dd0c66d1cfa19bc74387b30f5e6e826ebcdd70cf16e96dd28e22b75313ac2d556a9801a5aa2dd3c88135056e9620784131a125ee47485ba39f22077c0ea8ed91e4a5f7e09797deb74320bc60e9b9f8d6a3f0adcec7b30cda19bc3d786ef058a6e6e41884f30de56e66384871105320d129bdc66d26f5165e2789b2a8a5f244c27e87310a5214bc2cb98b0b72f309460986b5183557fe2f895feb7271c1c3868796b697306c61286bb18416c26d8491f5036e4082d84c1ad03864032d15da2b226e070c7f55a2b837e68aa9bdc7d726f56a3608a99b0a95313bca545a4ba91a5094d355a2b83924082d0dc6b32c6564ce217843313a563b639c86d53201614643d93eaae331bac3768086ad9706940159942aaa74cd487f853d264d4c7e87b8545263d526e99e932b0a7a441aa3ec7fd0bb913e63ac805900a613e4a3e544789ee1e920a6c7e1029950c63a79430a8770c849ac53638eba1fccd0a4e6daaa64a02727c1d924ba14f49334d6d8f7a1c6c3a287df1ada119423396fc9adb1ef438d87450fbe2c9cc9989b708e25b2a659d941270a180a647c6d9343531e63949b4a98df0114c284c51b1da18325dac2d529352e363e48b9296b3511ca1d4a298e7209e4c85415782ae2e343088b59176a314451486190ffa17749c4860132822be4d13854c8bbb015402c85dc95f72bec57c803494532d645148a2b18a2055c30883830ffa31bc9bd9a4b345531be3088c510fb61532628cb59171a055c5da938918a2185c3098c6e98a331e430c8e4e976b323c6288e6d176a1f6ccc04bb5991e314473686110a9b180c30085ed176a1c14387854d0b5616a43eb96d698a318549c48e5e96b3055c5c68611039e2d642289a8c96b3055c0cf861119662d644b58c51161e0e0cb8c4c518c22067c5ac896b0b624e246284cb388a2055a628cb0f0c262be2550d44b1b79055e5508a9f171a376c30893891b8e18643098c511b9a055cca09709270a525c284870f0e261c142f687d70b4e16ac2a69a2731c632cc13d87ef04c24d8c345454d8bda5c1cb9f93b13612175c03d854c82af5c24a4b8aa1153e17b46b696d70b4e055cc6756d78bda5c24b838c95010613849d896d70b5535b62f697092e0e525c3ed8cb30b4e32549ee84e90bae07fc32f4b8d971a117cdc98aa1153e314430894951bb24e246e386151b9a1fd46d786010a0e689c2128d6cb72b1fdca795b9388a62e32af8d4232be12e363088b8cb51b376c6478b49168e25aac4dc32d27b55b3e22696cea3bb16dc2dd91dcad5702fc062873330654f2e29f965c8a9b138c9e5859d0a9a1c52afec05931354d6e389870735193a3e08881192d55387e39e884e9b3705fcc094d058ec20a94afe821306951cae3a582d70e564d6a60edb931d1e514c6829b931d1e307470f842d1b35387e60e96851a0a109c70f5b93983a10ac70f5b91879208541e65b8f90ae50944ca5b8d89c61312dc5c7e70c2e2172a00c7e92801689e3ed870f0a12689ad15da2b0c116e264da9a5eb4cb199cd3259618e3e6582d95c66f0cda1bd2d75daeb365664a2dc3c6af0d52120cc5f5b8585960a1adc1c7d326f56e0624b85aea8031d34a0056e58fb65b92dbfc2e127ed6df64af96e2b6f7025c01a5b798ea2110c42e5b778896186442e5ae3b5c62f342158de0b66b4f043579b350d5152463ed837d34c65242dbac7db29261c24b7254658fee21dca325b73a14e14f492d5b718d821ad470b51b1a1a646c40ec9244b6df013ca5b5b6d8d6a2672db5c96f32896da63338753130e6762b80c7e309561d34b804da188063682a48d49133496d9e0358374b3b31d1ccec54158cce5052c91c73332451d4e41e8752b6cb13f4db0852f0b2a62c2db1c7310b266d8627e8528b6bf0c0cb935b5d883e2f7aa48d4912b4517ce9608677250d055e31687ad0be6055c2ec58bd840262f2c7cc7df31f16d6e35a8982a7db4fb4a2c58f9b1f25c5ab80c6b52e01676636099d8b6b31ad4b195b57b6ae195432b927eb6af4cf432c9268a82b1c94a0a5b558e9e1d4469256d78f5a5b5ada9c12b034951be0ba824928de0f72c9dc50332754f8616c93e0b6a31cfc294562d8fbe6a14b169716abcf110caf35b4f8fce3012da6c41317916d2e16a93588abb1c4c2ae834ab6930d341a35a458eae6912230c63f08c1546643b9518b68f26dcaf45b45b4f2189cb2f8608b6871cccc74879ab6831acc6445b3f8e8a216ad9ec6b313393306660954ab6771d6c9d25b39833e6692d9bc4392b456cd627382cb0df15ce63119738a923100ca48999904ee50b2d99c7850e296cc6028804f34d56cbed57873306d20a643cb879b09e21bd2d96c73128b56cae250828d34d56ca626e9b27a8e624041ee486b88b221aab23c7df2c8e6a12d92c7ad0c4a1804385886cb1d763ac47b4e7f8d761acc73f49198bee1f3441846d192321b423b1c7630acd6c8e3a286170fce))) (q (ReplayFast.packedGroup 6 0x19b433787af0dda0b140c588310de92b5653787b30f6e0f2c1e4817d0ddb1c2433687030cde1e6c3cb84f1022e0b1441086f489130ad415c8f4886bb248c256434794de0f7c07183472f8a5dd40228488868f011453780e30f661edc33686730f5e0e8c1a38b3d058e04a4143942306d2409c1e48e8102c2514423143478f6e0d740228a6f07be038c388866d0ce61224dc282cb2f1610243758347375d1bae71485fbb6ba36d2244c7090cda1c0c3388f890f2e1e647bb9b050b320ae4238849f0bf6195470a8ad515a237c47cc8f431f6e5cec2448177350116b627985ac868f19bc3399ba7054e0d1c2fd8d63365517ee38487030f2e196c3cc435d81c61ecc3d7835d10fe20c21aec35d14de038c38487030dd61e6459e81810bf63c42375c04514de1ecc384866d0e0619cc3d786eb0dda6e14412976f0f36021ca9b8b3c86bb038c253865706b9129e3d987af10661e34418435d81c60f7c1ae84ef0ffe29bc3d987b70cde1ebc6c98f89105e1e4cba88f7715a20ae42f784a72a9e3e926c9c66d0ce65dd43c89b8509de1edc3d783a3030e52f25a4c2b902020d8a1aec7ff008a29bc3b5866d0ce63d0c79897750f221e343769b85071a3cb47bd82ef05720d74a6e8319204e593a1efc0e30f661ebc3588d93169221fc417435d9e623cb41ef93d706b9537627781812976021c7988f2d01e256cc1ef54bd808a1c44381831304fa044c04354ab8e221c0c1879baf1b024e6e2178cdaa6ef148c24f4f9b8f5e16ba788c66d0ce6011416394ab050d3a0e33786710b9a1312740c66f0ce60cbc59e8a6f0f661edc33687af2f8a58a41d18129329a6154dc880a69cb7192c3004dd782fa093a05bd4230e0619c4b6680b726ed366602383178cda19c4274831707d9364e358870301c61c246c987970f3219b433887af360a166432a95829b27364c5a4cb490cda366470a8d9f8cda10ac6094d998cde366470e86b51c4d3666336866f08566e5a6c9cb4907d63664a7a8d929b332b5c2128a969b27038c358887f0e121c0c3ca94bd02320fb25a4c6b101c61ecc384866d0e0619bc3d78e8316aa2d4c74686b51d262d243ca87972a6220bca5e811929b92d26071866d1d0619bc74686b510fe3a4a59ec7b30f6e19bc33983cb065e593a541c03d056a534a3e3c7430e8e396a071c66d0cde038c3e386ef2c0655cc41582d1104e0fac26584e709da1ebc2d6973f028e04747dc8fa71e2216ec54147c781c6367c1f58e8116921ecc33787af1b262cf4416887b0f8e1acc6cc47c78f5e1ecc6c98b3d105a21ec1f5866f0f8e36666cc84251d191f1e3a187af0f66364c59e882d10f61c641f58f9b0ee2262c4ab939b1b461f1c6eb539b9316255c3d787c31bad3e6ebeb87af0f66364c59e882d10f60fac3888703069a0d647cd8425061e32da7cdd7d70e221c0c1878d0c9eaf041c0434b3d90522cf47e14d938cda0fac6c9870330a210947414d9f9692367cddc4e8181c60f4c5a4866d0cde19ccddb8e8107d60f9c3779bb51c4e5ee41438f552f72336c3378e1d0fc219b470a87bf0e861c64ddb87090e2265acb7e828d069a0d4c17c8d431d6a60641a24e8196926edc5688ad515ae2b4c3368e1501c65d1c6c08e812f726ed41f78f57104e20a47aa8fb704d255d44c78c67368a5e641f6939b2c763e6ada2c7b3375a176c7a183b137455e662709784aaeb6edc7db866f2aea3e94a019784aaeb382c3378e1d0b7616dc2558f0f1f8237fc1d898130ca618c47c88f251e8607546334f9b81e255d47a181772eaa534a7abcb49376e3f0c5a480e31d025ee4dda866d0cde55cc41583e109e25d1c38787110e060c543329b4537653a066c09747376e19b470a866f19b609ac7aa86ef104e3d5a73ccb3f1b01340ebcc8fbc967f09ac7aa4b3d9cf25f5c7ab83eb0e1e19b4381866f0ce21acc33b8b3f167a36647cd826b09d6127c68183ed273602ec29640e39d02038cdcc5bbb9eae3e2c1c98ef6b73319bc33686ef0f6624624e6c2c5204d038e74080e30cde19b443d86ee87c319b4337807f00fa1bca071c66d1d026eec5a487b70ce61ebcdde9b85139a038c66d842f07423602071c66f0cda1bbc41287af0b4e19b433786ef104a1ffc53787b30e1e1edc38186710f5e011c276849f0b561bcc15482c507920f34094942307c232a4dcc809501c66154296864f31a90f867b88f6902f26f042f58953120610941f05bc18cde136c2688f6f1eda6efe2c393dc939b1edc336866f0f5e3a0c7468e291a1a27341d08da2b77b3a04ddd866f0cda1bbc41287110e061ebc2d384ed0de60b2c1875bbb8cde19b474087af297e13b427985a6b7736a0c73cc66f1cf13a065a48e812f6f1c0cbdb4d038cda19bc6815bb78cda19bc70a86b31c396e6e6a1835319b5129e7bb80511f1219bcba88175020238742538e0a9d175d447a14e81b7361ecc33787af105e3f0c73cce790d821acc7454e798cda19bc73c8e80b76b2204336866f1c2a38743599a82b76317c44195b9bb7362202dd7d7e11e6211c47965bad8f66194c32c85d4aec70b1c14343478e121c4422d9763040e0d1add3c7b30f6e0f241e6817d04121c243888463068a6e96084824eb74360c430357d99e865f647965b9b8f661ebcdd64e7d877e0d1a6cfc7030f5e6e825a4c7b30e061ebc73e9ba73736) (q (ReplayFast.packedGroup 6 0x14cb278eed1ace521acd8c5bb298965aeab98918afaf17944a588b902a95f0e3d9805500b2176aba6d60d2e99091e23b824698e3322463d84ab18e15eee0949422af5b19b433797baaf330e34b9f578b9d06169abc4c1c302d20902bb7c0531acd5da6337867137195d56339867100826deaba8c2c10662409ab8cc09303295b3646888ff02e20ad41c983dcac9f04dc7cd564b8576611ab1dc08b0159589e199981eac07144c05a5575821e558e0c499e0aa63080c08493a2a9d30624cbd459785a220ac2cb54dd82060902a10c04f056222321d1c7b70f5e0e8cbe253d7859e1e3c379539b85fa58aa73ec7090e2239f44e64f9981ea04047624f918a7a592a7b5c2c50b2d20be3d987af373a20ba788c6b50d6630726cfcd9f03a2074c75d4e8180a6015c1a54e798102093a6cfcefb03ca3afa6b3c0430ce619c404e812b006935662fb9546995332a4dcd8e2294d729ac7ce4a5394a63ce268fc53327b930d6166870f0e061ebc29685ab02224f0a59fcb3f09be13747d44b3fac763eda54bc4d309a23eda535cfaf0d2a3d82529cf2b0d2a3d0a4ccc2cd06ed1baed7186ea8f2f209c16887b30cda19bc3d7957329ce2662376d843017917ee27983de8b5b53740dd81a91dbd0f7e1679b2a868f19b43399762862f3aa42898f9481c70c5c9f380e2862f16b45698e2915ae0f7c1a380e30bf60fac1f797191b020c5c1b6939a862f16b41a385fb07be209c4158ad315ae038c38487030f360c5cbc245fb8cda19bc1a38a9707bf16b471486ed0b5a0d1c1ef866d1c2a336c2fd97471cf117ee33686ed0bf60d1c3db86730f5e0f9c14383a68ddb0f7c2fd8ef50b5a19b43d78e1515a61bb40cb8bdf0f2e4df413181cb29d11e5e2d6834717be2b4c1ef9bb32ea91bb62fd85ad068e0f4c1ef87b70cda19bc3d78e151c3a1bb41f58e2729f6267c4b7994504c60e9a376c5ad0f2d17ee2d687110f6e17ec3769789081238a43cbdaf91b691bb61ef83472e8e3d542d687110e061bb22fdc3df0b5a0d1c3888703073a38a47aa85fb0ddb3ad418a82fd19b517ee56b87110f6e5cdc20485fa8b5b1c443db86ed0b5a2d543cb8a530b5a2d543768041068e0f7c07187090f6e19b438186730f5e29ac1f383e9074e5344b14879894d75d1cb138da294a7294c1a382d10cde19b45354a538b5a2d54376834701c61c243818a53104e5084088976894a716b41a383eb1b465f5c1ef96270b5a0d1c1f58da316aa1bb4b9b87110f6e10242068de08b5b1bb452985ac952f0b44535c6f514d213ccbc24a538856284c38887b70f2f5cdc2049ae28b5b0d1c2d68a530f2e29a6336866f05a22a5a529c3470f5e1e5c41585aa93331c243818799104e1e6a2d6c5ad0f2f1bb41ef80e30e121edc33687030ce61ebc212842b17720e9cb1487970f323ddc32d84751e8516b61a385ad10565eb22d6c34705a216b2376ca69068e1bb45298a6b04c60f4c1ef866f0826367c5e289991bbd16b6336866f0f5e16b437a4a698ce619b41a386ed14a629a41f38a6b050e038cc91839d071a0f7c3378de11ace10ec2088c3531022cfa61acef51f220ec42318f0f039e586259fc6ed0ce619b41a38a6907ce29ac14380e30e061c4418983e916aa3c441ce87af0b5929ae3768a6b1d02104c2148cc8952f13b437a4a6b8e221c0c18a4a69868e1c443819747062a4f5a529c6ed14a61bb41a387030e225f5c18a834707d626346864a5385de10a47cc46ed868e0f7c07186ed14d201cc0cb8a6b07d654c45294a6b80fe1c4433687030cde60dc75a8a6b186a0db41894a6b80fa19b433982ef050e0bf47aa4a69a6d21bb41a383df14a60bbccd88a69152e0d445354a978cda19bc3398f771d460b444e69b850dea139c27684f3007203ec7ac8f49099613c47b68f6b1ee2013c1558f6f08fa05dc446850f2ac529ae2148d6694d30d1c17799b107be038c33697d707d60fbc54b8a6914d6356468f9719167d2a5e1a383eb07be038c2108351152e50847bb55318e221edc20493a92ea610845dc4a538e221c0ca988045062a294aa98c6ed032e30d4376834707a60f7c388866d0e0619bcbe183eb062a098c1ce9753184e304c60d8c2513332664ca25521a85e294a376d3690dd950861f788208ddb0d1c1ef80e30cda19bc33986ed05de508403f807d050e5484c1b88272a623a7417e8f28aa631c243819a8d022e1e6aa90c7090e063d0cd4681170f31508617799b1284152ae74e8f2d05f23ca2a10c71127ee4e8c74e8f1b85f63cb2376cf1b068e1c44381942117161bb4189542187be3d0c07187110e062e2ca9883129e370d1c38887030856108c6868da3062a0c4c1ce86ed1dc2071c74e46ed83121ecc38887b7059a65ec8138451284207fc1e84347868e1bb4a9094aa9e333c6478d84771e25553e16282a6a9571edc3d783a1375e52ac7145521868e548459e55318f1e3d127c5c4731f121e3c7c555218f5e1edc1d0973f1e9636045dc842b1b455376a908ee0a97b0b048134d9383fe093a376c0e30dda364c337867305820a9c1b48b3d077e0d1c38887b70f5e0e849b693d7931a3e667148e819a1a103c6f04d938dda2cf40be87b30f6e0f24104997a95ab01fc12746ed8e1e6eac53780e30f661c243db87030f36045c56a86ed2f260f32376c7030e121e5c3cd84f10f66) (ReplayFast.packedGroup 6 0x3ccc51889b116253342bf85a11e7a134440e8efb0bb616ecc82816d18020aa42f386bf0ffe6cac7a1481d91ca3a7407980390096031c40e8f4326ee39f47968f2b063a0ab4147966904a63cc4bd78f288aff1c3c3d78ee10b5659dcdd08efa81af2b5418b80d70afe3ce45ca866d0ce2138424f850b0cde4f7402c80c70e121c3c3d78f3b0ada5dac79e84db1e0616acb9b88a31e252e563368671172a3ce22bfc3170cda1c0c33786710afe13a47cb849f1746670432d85932cb62fd45f98d591e223e925d1c66d0ce22e56274849f114b19bcddf457f818e0c5c384870f0cde15fc3878709018e15ac18b88a5172a538c18b84ed0cda19bc37989e90ce2127c3878ba328f52e5606387090e220b3c1628f6d1ebe0d1418e8b94914b031c384870f114a15ac7d287090cda1c0c3378bf69e071c3c381852c98db1e54aa3979e914b1c24387866f0aff4f742b686292805035e56a80c7062e1c24387866d0e0619bc250857f26a2229406b856b1f5e2fde5fa8bf717e5035e3d789cd0306035c336867109d2127c285965d039e082608b824e81b73e4c3d98f0281af3e5c250804b0f663ad426980db1d4603dc15d80d704123e4c6368e971e07168432885d498db1ebc09b89cd8cae16aa104cf971d32082474b86b982ce6bea104cf971d3219b433884e9093e1684757977d0b76161c5f840d781ee13a47cb80471d36035c74c81e5304e229c45888bd1399035e74d8093057603dc26981170096031c02a94bb02fa029c08e81291d2e5f440b88ea527660b247508e9f063a094c06b962511d222aa06dcf971d6a13a406380470d723a6c0498f0301b6017c06a88a7116222f44e68e9900aa029c4c081291d4a05c474b40db9f2e3a6c78184d309d219b4338849f0e0619bc06d8319297a3a8434a83231d4e3d2410499c118d93d2674d84a11d32048c32886571e1a593a35cc4a10d71036e7cb80c7008e3a6c781809301b6229c45888bd139a3a6402a80a7023a04a409d8e969e0707b43288eb28d7319b433884e9093e3e5c38199c10ca2195c35c48a5894213b445280f301ee3c0c7cb93771d452296336867109da127c28584a1114a226cc51965b1e0713b406387090e1e3d22452c66d0ce213b424f850b0942012c06387090e1e22940e7965d1e063d262b58ead29c627a4c0b82cf058a3d247b7831d1ec13c0e7cb98450f1a3ada4e6d67702463a5cbe99754914b19c433684ed093e128406389cd1e062294045986c914b031c2508f03139a19b433884ed093e142c06b88a5298602bcc36d65b1e916116458866d09da19bc379957305520b2c7528e9f007a60acb348e972eab1684757565b8f6619b433787af0cb6164c32b86ef2ae620c27a4c4ed0e121c3c388856b1d5a27a4a718b952cb6605a781c4ed008e3c0a4e6c4ed008e0c644e68f491ec20c747818f6e9e930c644e684ed1f2e4ddc7a480391d420c7475153778cda19bc9bb4f499e920c644e686710cda13b424f804b1eb25d547ad82b92cd2195c7b157558e1219b4337939535e655ca7a4c8b10cda19c4276849f063a164c7a4566989a263da7a4c66d09da1ecc33787af0de61bbcab994bf05963da47a4982b1dce168432d8830a6a319b433786711e7613a47cb849f1d3a142c01c808b01e602bc44d88972992035c18c9351139a3cac18e8f2d26ef1e44a5f53519162012c7a184d3103a3cf42d08ee12cee3bec9a88f3102e20af44475351876a3cac19183b11e69207626988e500961ebc2ef98d90b563cc4bd78f29056e641477d83b1076a3cd440e8f2a8aff15fc79f857f26ee5de235cc7b30baa3e4c7868bf08aff12842678ad5062e4d4435c857e9e3b19b433887af3752127a35cc70f09421c2406385730ad60c5c33687030cde19c45f98bf50d7214b424f8be109da144c75a8bf78d661ad45fb8bf910fe1e5235cc70f0ae6181c38784a10e12031c2b589e92e6e1c3c78e86008aff1c3c38480c70ae615ac07c804b0cda19bc3388f132cd23cdc77d8bf317ea27a4b9b97551dc204740b3974109d6127c28596772fa222cc15486b912863d0c2bf876b0de559a607c8e9d0116144c05799891141596e16283449b3f043cc6848a381f2031c384870f0cde4f74a0185330ada15f42e8893d1b3e228ab27ce991d5e0794a7254e3808e19b43388083010201b403d818b29c6127a56acad5290d538ed5c94e2a9cf043cc689740a9c71ebc24c85ab030661140a353778ca63efa7cbc66d0ce213a49bb4f959f5a14f47d14f0d9e1a3e542db85b91e093e567cf85c11e113e4e0be986c95ab2b54bbc4f3780aa04bcbaa4eed8cda19c4274849f1e7e148c0e48e9c95ab2b547768f1d8f5e19342d54f038f6619b433787af059e52fc1ef878f29ce01b4cbd4eed95aa3b840e58f3e9d9720943774ad5862e16847658eed2ef22b5479f8f032e6e073474e4f039e763cf406387090e1e015402c97c31df615aca718f3895ab1c3c33687030ce2060c1028ad5093e4e5c2964ad58306081456a4eed8cda19c4274849f0a463bb47dd81cd1d653bb6328864f1e893b2e30897789d5314fc2a28f9c862f1c3c18b86009acf596c0564317ac9e3bb49a88f1d0256359c76597851f2e1c3c381864d0c9260c479b85291e0607140ec96691d52359c76597851f2e1924bb58f95062e3e4c29e965c9acf))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce274810d1f2e1b4479487af29560c4477085ab1dda02ca188c70f2ede181a108cf430da23ca415b803d00a6011c79d84dd0422168479e83111e5a5f6472681050816236cc828efb0252508c04a94ab076a3cacbcc962a881704144a08f3f0b0a142c28998591d390c461088f3b00a6011c3398671062203fc74e8095006a04a459e821100a619c433980471e760c4407f8e9d012a00d40948efb0b423cf43688f292ea23cac129810b2ede3d0c26e87b30e221edc33782cd2786138479c8a530bb616ec70184b30cbe18cc11280e31e6a102c21f8bc486231b4479497511e56094c08582110b423cf4bb78f431e76137415b803d00a6011c339867106223a7404a8035023a04a477d816d2d6d0c46795804f0b423cf47a18f3b09ba3ca415b803d062251cc4a885ad312e3cc22d6cf431e523cac01e831104a60b349e184e130063ce2188c5a11e7a05e479882cd2786138452984991e2619bc79f8513036e2f9a108cf431e76137477082111d3a03fc18885ad02e205cc7989b0b1e7916b63688f292ea23cac129804f1e860adc01e8047111a22bc2d696651e2516b6ba88f2b0216014c3398671013a5f7c01a8efb023a5ada188cf3b04223a7407f8ee11e8613743688f29056e014c02387090e221c0cbec879929560c4452485ad2fbe3bec35c81c91e7d16b674e85ad170908467708053008e1c2433687030ce619c40838095006a0474591817102ce05cc7988efb1e7a5f7c2759b0b1e26127c79697d90f32365c1084b2380a619c43398047012a00d408e8ee11e763d0c3688f290f5e2ccc0828f2d2ea23cac1298ba306320ccc6ac97df1e26365c7258139115a2254b128b231e71392e77083951e51365e0d98f3e9ab35d443d987b707a12e8eba880530ce219cc0238095006a041c3d987b72f4e039c5d18135303e0f425d1c7090e1e19bc110815d341d2ccec2c8f430da23ca415b803d1e761374599888f1282223445780530ce219cc0238095006a0474770850b2e8204f4ba19b0b2fb21612599c7af00a2013479c8efb1647138474185aa8da33d0c02980470e121c3c33687030cde19cc3388ba31e7613746ac8f31057a3cfc7258ee107463c7401d81711e5a5f643cc852d020a041c04a8035023a393479e86d10ffe072cbe88b331e222c8a368c4eb1e763cb408297d91e861374023866f1b2e17bc2fe9403010e3ce415f805114a61b42726cf311e861ecc3d785df100a20cc6cb4e4b9e7e35647988f4317463cec3d9870f0cda1c0c33987af0b423cf441988051b2e58a474e852d039a144c5f54d978e121c0cbec8799183935667a18ba305925ebcba08c6d80a6011c387866d0e0619c4275818d093e3d5c2964ba380a6011c336867109d2043424f8ba305925d1c043818d35712e8e7cb8e9d17460bbc1a38f1a97473cc415e866f09f23ce426980510cda19c4274849f0a163e5c74e8ba30b423b841d18eed02e23cb45fbc0fd27f12e8e336867109d2127c3d785ab2ede244a06dc0d701b63d12059c5a11dc219b4338849f0a163a740238ba31166227446e80b5016603f40078f2d2c3e6c2c7984ba39dc2014c38887030cde59dcc158efb1e623a0c0c097492766294c5c14ad585a24f0a451cf9709d24ddc3cb8e9d1e5a03f43368671093e142c2d085971dc23cc47768171016a226c458813f071a5dd4ba147978cda19cc1779b85295508462858f3b1e86137433781050b0a2504458813b2cee05940b88efb010e3cc474182c314a6305206dc31701b608443cb865d041e3b6a3cbcedb29c66e9206dc31701b608443d785ab1f2e3b6cbb78fbf1d6e06dc79340db862e036c108c657042113e62aa93dc8423168478e80470e121c3c381866f0ce619c4296864d0bda500c2b38edb00a60254b2880350f6e081c100813481b70c5c06d82110ce219b427c84ed114513e6336867109da127c02387b30cde1ebc1ef88312ae61e5c27c89e884232b541084b958cde365c6c64ad5aa8e0c5c06d866d0e0619bc33887af09d23e5c24f85ab338219449ee98d51db615fc7868e4b1c9a6e7c728457f840e653206dc66d0ce2036c274849f0afe2b54aa385932f3d2b5606d84e90cda19c4451d65b093d15fe32b80db8a66011c38787b70e0619cc33880db0b423c742968edb00a6594404a8207040258c21efc7090cda1c0c33786ef07be1e6a108c7090e0631b206dc7090e06036c2768c6c81b714cc387866d0e0619bc338849f0cba538c296821117461bbcbb098911db1035e18b8ad501ae036c2bf48678e32675a06dc31701b62e5445181830b4219bc29993dd1d523e5433686530422219c5d1c7b30cda19bccb58d588423194c381870f0cda19c424f852d021e1ecc38487b7315e539c02a805704220f425cac66f0a664f747548f950e121c0c276881d172a5d843298794972b1ecc329952a91471ebc45185aa939b0ab417d831d2e05228e337853327ba3aa43268f9490cf1bbcbb0881d9f5e14f47d240db81b61ebc4e645e782ce596206dc3171f2e19bc29993dd018e011c2f380550252036c05345e7862e1684337853327ba1ecc2ed866d0ce213a424f85730e121c0c3d786511e1a196cbca85932cb6356443380e30e9e2ffc6038c03180a1c84ceb457f8cde14cc9ee87b30cda19c479c853d0a8a3cec7a084e91f2e127c74e850b0072) (ReplayFast.packedGroup 6 0x504757881d152e3edc7cf8051016603ec01c866d0ce20c5c274849f0a161ebc2d5804700ae26f4768810d2ede5d447918f71011a0aec0578e4d11365cfc4a89ab8937b03ec01c866f0ce6628c44d8897299225441538319361e077c0ec8f8f077e3c224a8c2a905862cccc23481d8cda19c418b84e9093e142c059866f27ba13e42a885331da23ed4244c1e12cb90f9638487110cde19cc16182a727660ebc08c958a814f05040598231062e1c3c33687030cde19c4296849f09da029c1f28fb71f663abc28981c317ce2f94bd686650d662fac43f8be887cb02cc05383170cda19c438181410e1e14b424f84e109da132c78e817707ca17944a68951299a530c48a88d1137a12240e281c11d6112264a18103049226fc24480390a263e840289473057a0adc7c397af1ea5122675580510912098c239881c937f19b43378be717ca1acc2c249bd8166040c18b866d0ce21c0c387852d093e13b403880472e763ef475a824917ee02d4205c4290c1d0f960598177014e0c5c33686710e060504387852d093e138427684cb010a020c0388f1d008e19bc2d883e52e763ef47d2840b17ee65345f381cf095653c21f2c7030e1e14b43d987af07ca0af415b881d137a20cc7c381c30a265eb45f549bdaf5e3d1c7a685bb076a3bf240ece9f2f5e3a921f2c7030e1e14b44de866d0ce6207401c8b232f5e0a24752838d100a11cc1f249bd80a25dfc7d08eab137a5cfc0e187cf140d20760bb81030e1e2234a61881d0c0d26f67d08eab0386144cbd6481daede26f47d08eab103a3b324dec5b10b765de4c098e991e163aec40ec1c31729029e18b866d0ce21c0c0a0870f0a5a127c27084ed0996020c0388f1d0166011c7d58fa91d5a3ebc7ce81770072070c07d8051103a26fc44885b10b7616dc4de8f071f5a604c05349bf857a0adc7c197af1e9d26f62d885bb0b6e3c1c7d682213299207609581291d523c820a0c0b3062e011c3d78f97103a03c4081810111b63eac7b78053012a508c0e289bd0b563e5c7d78053008e0254a1198591f2e1ecc3d7814109323bec61a88332ec126f6ba082cf028251ea40ec7af103a16aa4d0cfab037e3bc240ecebf062e3e5c05987090e1e521cbb78f372e6e0164be197b10ad6142c4d089bd1db2102c40e8af2937b016479b8e51167e26f44e189bf128e25542c28fa91f3a3c1c4e0c5bb0bc926fe024866d13821ad435f89bf00d12706024866d0cde2c7c4e086c900d1270e336866f0d821aec58f49bd80b23cdc7288b3f137a251c4aa85eb1f523b447cf853d0af926f6387870900b215ac02b80491e6e394459f87030cde3bb43cc97a300d226f44e189c11b1a29aa776cf371ca219b43399629038a3bb24d0d7c300b2015c336866f13f627d44f6963714d6102c35a86b313413c0602a97ba9df700a47cb80470e121c4433687030ce61e6477d96292e4e1264bf24efb8052008c38487030f325c9c088836b010d3bb67d98f532e9a3c2a770c4db0afa52bc2f24ebf862e13b4ba080b31f2e08c4387976500de5d5cd958eb790fe1992754d9b11e0d3666276866d0cde55cc6cc8a68969319b43378f5105f23aa47c2847716920f8c3b587ff0ddd3aa633793951f713a7612498e706b5294e23b94d289132c8c75a8eaf1d3e05dc24440dd816603d4337831709d25df4a018a971ca25dfc7cb8b2301ba3ad47578e991d563a7c2dd8489856e224206ec3171f2e2c8c05980f50cda19c4274849f0a16011c38486730116628c44d8897111e53241548f4714a6015c18c8035010e034c08c80dd03b212241d78f0081af074406b4e4b8cde0c5c274977d28062a5cbbf866d0ce2127c28587af0b563e5c05980470ce65ebc5918e4b00a60434bb780352786022415482cd1c9a39f608080fb1d4539367288e4c952f2a5c7cf84df1f4939460bb81691e113936a39888d11a6530c12080af1d32074474d4e4b96465dfc76c8ed11d823a5475d8ecd09be05dc15b80fb1b2f16ec4484d8d8eda3b1429e8f6c9ab301440278f5e97ef3ebc2898eb497471efcaca4b958a26628a599c17702ea3e12591c03d00723a7a529c2a9204e3d1a524c1d3299659b246dc1032fb9228e467866f0ce622341248f471efe0cbcbf047979d723bbc778853d29e11b4601d803d1dc512ce384870f2f4e039c112856688173edcbf18fa484233c3c2698f0481b719bc6c68b951e221b046ca40b381b65e4405940d782465392059c0db01ae0c5c3d78ebf016613b410884b30b5a102c45185aa8b5b209c53444b38cda19bc9eb440b862e036c06b8ebf042202cc27687af08166cac41285aa88173cc47968ee102e219c433684ed093e014c023870f0e0619cc16282cb1e563ca4ba1852d012a00d408e813d300a22d2108c66d0ce202cc276849f00a6011c38787030ce6168479e82111e7614b426d8107012a00d408e81290282050c77d947b2eea05b415482c5059e3ca47958f2d007a094c08296b6842319c433680b31e7e5dbc78985a11e7a13b424f850b0cde3e5c3c684f9272a4ddc74e86f31e723cc47968797036e0aa402884d102f22fda059c053042213a408680b308166a447cb8e9d1e7e5dbc78981b70b423cf433784f901665d445298f430f661ebc7988833100a305a205c6d1042202cc3c98f430f6e1ebc77085ab1dda6c2cba183a52eb1)) (q (ReplayFast.packedGroup 6 0x530c4589847119e5084b3b82bd04923c2c1f78f868da30c5c05385891d621c0c2d08f1d0e1e14b4253850b09d619bc9ee84f92ed63a0c2998ed31f763c2c0f8965c8b8703ecb5196090281162608886730cda58a418b8f97094e029c27585a10166011c384870f0f6e1ebc1d385890b866c2ca5388db00aa015c02c856b0da21e5c7828ebb1dfa14f41ca8a788f2f02cc0b78317014e168478e850b023e59dcbf688b3116e22bc0ec88dd121a233c7698ec11d865abc307842904911b4605988db1f563b3c78381d930b9170e18b80a70b12129c059816f0ce619b4b1485a11e9604fc45a89031f2e170c03081031f061b441ee45c3862e029c2c484a7016605bc339866d2c5216847a5813f115e233c4588f9709d619bc1248f7f065e1b442e186b11f1652fa368c4731f05170e05988cf0492170c18b80a70b421b4478e850b09ba508445188eb2f51170e2398f888b130c5c05385a10ce619b4b1486d102223e5c25384eb0166011c77881030b1201540c08e83294e021c7778ee905520144267817508e6534a2c4c317014e168476e8b3d016605a418b80a70b423e5c7788111094e3c7428584eb008e6c2ca538eb900b2076477784cf0f2d129e18b80a70b4202cc25381c51de5129e0de80b289130c5c05385a12f7e02ca1f7c3b508d20ec47ae43ed8216589a188c88d2986050212bc10b31f9057eb5480ae828306a4c3940dd9ab20ed4bbf40b7834e0484be840a7814e02cc0e080a7028202cc0e28eb0814f1ebc18b80a709d216ac3368671093e050405980470f661edc337867304ae0c4406e859507da254407d80b702be0cbc16093c3010e05ec1e5415f920a3dda05bc317008e029c274866d0ce2127c12b85c301ba02cc05b8177028219bc1f6895100720fbc27c858902be1224a6a43ef81660504053866d0ce20c5c274849f016e095c02380dd07da254401c85c302ee2a5c6ac83ef111e226c0af40dd84ae1ebc05385ab00aa008c0368a6f1c965ebc06e415f84ae02cc05b81770cda19c418b80a709d2127c2858141008e19bc1f68951094e02bca0180892efa057ca1145c38f5e16ac336867305523d1cbd197af05122cf402a81193571129e01c80af3146003c76c8ec330063b321f7c257016602dc0bb866d0ce20c5c05384e9093e142c3d785ab0282011c3398053021a0fb44a880fb0b860aa47a39ab905110fb63d987af07d90c4612b80b3016e05dc3368671062e029c274849f0a161ebc2d58141008e1ecc3378101094e0c44029810d09f22a5c1f78d590b8625441f6c3ed1065170ebb78039111e222c44d80af01120034007808d1e023c5c3408ef887df095c3378317014e0c4427c8a970f5e13a42d5976f094e02cc08080b702ee19b4338849f0a16050402383ef12a2170c02889f313f2281c35a8fa48b8700e433693f9111e0bbc17c889b278261cc78a43118f5e0c5c05384e90b56095c25380b3020202dc0bb866d0ce2127c2858141008e0c442c483ef12a212242e149519d6a24162c9976087df1ecc3d7883307de0f9240ec70333811626336867109d2127c3378051009627cc4fc8ecd1db21acc9ee858913fd122626f84891db1170e01c866d111e4fe444d82ef05f2628c9e08ec0894f0aec15982b91eaa5ebc7c444898cda19c418b84e9093e142c059866f152e137c9ee85510a6612247e04311816604041a68257016e05dc3368671062e029c274849f0a160504bd197ab062200e42538f671d86137cd1144a781660504053866d0ce20c5c274849f016e095c18880392f560d34bd1810102ee142c2538ed909be50849fc888b29a6530c1a88895015e003c14744a7807219bcc51831d1136225c44794c9152e347cb2a43118e221c241a683450cda19bc75a8e951d420c745cc8b9b0d66164c5ce4257816602dc0bb87af062e029c27485ab0cda19c424f8141008e1ecc38487110f6e19bc9bb8e7d094e0c441a282571d423a54751831d139e1ba45248d991d36164c1e683c902560854b6586ef0c9e20c212bd7ab062e13a49bb80b302ee19b4338849f0a1619bc01c82571eb23b14c51881d1136530c6cc88cf1ed20904157966903c23db47ba855127b90c463d783110b55129e02b84a684af02cc0bb866d0ce20c5c274849f0a16095c76198a3103a530c6cc88cf1eb60ffe23b824884af1c44384831709d24ddc1a286b10cda19c424f850b01660ab44a898a3063a226c44b8b99171e170c47294c9051e6c3cb36825304aa095c0ef83ff120a19f24a8c66d0ce20c5c274849f01661ecc3db881d1b323b1c1e684772e7e0e34a37481d8b265d5a05bc66d0ce20c5c05384e9093e142c3d785ab028202cc38487111d5e03ec4df889b113e23fc47d881d26ee3dc44a88ed1016e015caa189cf063a3d8a4a8c0a7062e13a440e87af0b5619b4338849f0a16050475780b301f626fc44f88fb113623fc02980b685a30b44a3d40b7814e0c5c27493771ee2129c7b182ad0166050475787af0b56011c3d987b70cda19cc6cc8b33079a2d24b9f812902f602dcdc244a789d219b43378f6b058a366425386f2903b1ebc18b80a709d216ac3368671093e142c0a08eaf016603ec4df94c3103a00e47db8951152e58dc7b189bd284126fe05798a3011a3b44bb78f22937b3abc38887030cde2cccbd783151ea20bf45c14951814e) (q (ReplayFast.packedGroup 6 0xd8405b8faf1eee0ffc15c8f88816f0d8402480db016e0af415d8f6881b70d8418b866f09ba134c1a38f9d11a2016406d93dc816f0f841b087090e0601241218317014e168478e870f0a5a019405982310cde60bcba78f7b016e014402580092fde17b432581cf2806159cb288ecc816f0f840328317014e090c059982f06c21c0c2d08f1d0e1e14b40b780490a1608c41d280b70d720fbc2538f1887c305041218703062e029c2d08f1d0e1e14b4059806502de00ec024850b091226840df8f3709ba3dcc6818f0b0576161402694ac86c31c0c024814104860c5c05385a11e3a1c3c29680b300ca05bc01d850b0cde0f842c483ff09ba0d842f681bf2806340c06e94b287ff01940598fbd07fe06fc02884cf0ad9162602480a7062e1c24388866f0ce60aa4bd18c6d33c60a9a2b6c0b300ca05bc05b86b91e4a3cdc787436186c21c24381804902821e64bb044a79e6e3bfa1ffc065062e029c27580b31f7a3e94bb58e830f050fbe01d84dd0eda16144a088b128d90f861b080a70e121c0c02481410f320c5c2d080b313425d847d743a581660c5c05385a11342090c3818f1d0e1e14b4032816f016e1ae47908f371e0d0d862fb80a68283029c18b8141105629a20a0c2430e060c5c05385a11e3a1c3c29680b300ca05bc01d84eb046219b433781410dde0f8437988250bde20bc15482cb2eda500c6ac8361074a12240df98b11f0e3d4c7b28fa105de0e4c26794b6874b02cc032816f049260bc46784cf115e0e921b0c0651f063d3cb6683468283090c059806502de00ec0248317014e13ac2d087090cda1c0c337876b0f362094c4086f500de0aa4162814127ba35641b088b1111e0e9426789a11f0660ac7a743a580ca02cc7d08f4d1f0206fcc154361848602cc032816f00920c5c05385a11e3a142c4688941068e16142678f6d1f423e0423b81bf04910d1e12180b300ca05bc0248317014e16844d08f6f07fe3e0a121c0490166040c0808f6e828302cc032816f00920c5c05385a11e3a142c299814111a225042bd89a11f063dbc23b8211820209220a0c0a70e1e1c2406d864b0acd036e4588703062e029c2d08f1d0e1e14b4059806502de13ac02387090cde500cbb58e830b6215b404a9423023a04ecbcb80b300ca05bcb3e4065862e029c33780650bda500a032c0b3062e029c2d08ef3038a0c5c05385a11e3a142c05980491dce040477780db1de2133c0a08585128e23544a288fb0e061c3c296821104860924032816906c23b7418c8f371dbe074c0ea8eb91dd6041c04a84b284230c5c05385a101663bbc06d80491dce1c0c38484771dd23bdc2d688290f325d8477a414180920c5c05385a11dce19b4337876b0eda3bdc7658ef481b702cc0248317014e168477381011e3a142c33686731f2e5d4c74b80db1dea165c774817508ee092446794c3016a0bbc17c9b851dc5036e18b80a70b423c740a08ee90b2a036a0a0c4d300920c5c05385a11dce0aec7cb8e97007202ccba98051020205d452940db80920c5c05385a11dce3e5c74b80b32ea613ac02387110e0619bc0c693b31dca1a5406d8eb900a652a4ba482c91dc60be45c140db862e029c2d084eb031a011c9d98ee50d2a3a5c059975300923b9c78e850b0e121c4433780c731460c741a2889b14be239404396250592094c7714049862e029c2d08f1d09d6011c38787030b1214b408c937701b63bd41a38eef00920af41588ee930ce3b92024c0b301b60c5c05385a100923ba40ba85891d2e03ec01c84eb0e063c74387852d26ee3bd408c84a70a160144269984729a6226c23698a302823bac75c96271dbd01260598589062e029c2d080db1d2e03ec01c84eb0e063c74387852d26ee3bd408c84a70a16011cd8594a71d720154024805931463b74777889b02d25a2a06dc317014e13ac38185a11e3a1c3c2c4852d26ee02cc3db87af042203ec07a8eb51d2a6c2c1d183a51d4a3a7c1c985930bee036a108c4a70422226c45880b302de04fc1c697c50e060c5c05385a11e3a1c3c2c4852d0caa17e42fb948137750d1e18b80a70e06168478e870f0b1222942964211862e029c2d08f1d0b1219bc3cb86d104223aac40e93dc84231e5c3688347016605bc1f78317014e13ac38185a11e3a1c3c2c4852d26ee129c28580470b86628c0578089000e0034be888a330e2084402a8e83284604bc78f42118cde084427c8eba9147029c18b866f11d613e44518f1e91d73b34bb58ed6914719bc27c98ff1f451e5e1f78317014e13ac38185a11e3a1c3c2c4852d26ee129c28580b3008e3ad42e198a31e4a3b6402998ff2fbe1e0e7e098711e1d1b4602880b302de00ec3818317014e168478e870f0b1214b408c84a70a1613ac02384d3068e1ae444697d1115e003409f80af071a3a64be280551d3e529cc158ea4868f1c0c18b80a70b423c7438785890a5a04642758047057a0adc15883471d4a619c7504347862e029c27587030b423c7438785890a5a4ddc253850b0166628c3c182ef068e3d1cba88ec087df0c5c05384eb0e06168478e870f0b1214b49bb84a70a1602cc7798eb11f7a1b440b780fb1f42014426983ef314602bc3c18ed3001a0bbcba897d1068e3d1a1f7c317014e13ac38185a11e3a1c3c2c4852d26ee3ef43688fa109a602cc75880fb1de605bc01d84a71136) (ReplayFast.packedGroup 6 0x2cb23d9c045008e1f5c39686908f5f4d6c9d2426bb3961e5c5a995210086011c2d787db152a09ac5088041008a182c05590248f2f1f4ca91478383da07948c846d1a15607a48354681872a4872339c41335b1170e02180470b5b1eb42d74597a3ca583c8c245898c4e06922b8c175228d15be0728571325115b632a85a889d71aec6b644b390f26c32258c7fd26fd129e597861315e912263fe83ff8fb659ca1f7c043008e17b42d443e58fb60decd3143e190f657fa1d2c05700a61c4c385834a87470e8c5118613143d0e8e30b861915e50e862709ad686c30c741ad43478eda1374ab3433383d65f9a18bc26f1a8610f4698426f88961114690424381f26272113c5a30f710896af78bc4843f1eb431293f32dd9057e36087210fbe519c4db964712de5c520aec6c11ad905065dd87db174a1f4c09ac4251795038607093090a7a4c0a070c5450a7e4c0206ec023028d036e02484871f3502de02484872f09029e2dc812303d25392032c063009203ec07a80a700ca5ef474a80b72ea23ad475081411d5611f434a80db1d32037474d812303a2038425896a12f0503860a08eab0b8216ec75986491d5d037602481411d5611f4bb798ff1d2e3acc0ee85c1310e261206dc0fb00ca029cbde80b71d6a03d474a97511d420504755869501ba014cbef80da81bb0124336866f008a037458e40db80ca03ec05380f51d2a5d4475097bd016e3ad40a08eab0d2a014c02487b30e221edc336866f1d36036c021817b08122f141fe8ea70666087cc2a99070baa3acca5481d7058e320406ec6771d3d036e07d8065014e03d474a97bd01e23a6c74b81a72ea23a8405b8eb50e221edc3d7840901b603747538333043e641c1d88eb307460e847a581d716b5037633783fd03aa2f145ae869501c2037475540dbaea23a8405b8eb500a619bc06d8ea707fa07544ec8bc516ba508c34a815d2ed23aaa032c0a7020603c43368673008258a403288db1e9e014c04a97511ec2089c0af8f21026a3c0406d8ef11f1a0e5423481d51351057e339866d2c523d3cb9b8ef12d5e0bbcc7941358206019405380490ce619b4b148f4f02be19dc7d788db2ea2014c0208095284603c43d987b7026a0f44167809500821ecc33786710666039c259822530f24e840c385d8844f040c0328673014e19b4b148f4f11b65d447b0825300a6010404a9423023a017c03080f111ae237445982270d023c1a113c0410485057e0818673014e19b4b1480651e9e236cba88f6104a6014c02080952846047402f815f11ae237445982271e0e090e79b8f012f7e3bc41ca8138844f017c03080f10d01057e129806104de0bbcb93414f91b223f41ee40658ce6029c336962901ea01243d9866f0f5e02dc0328ed91d8219dc0af8ecd062e053c768834700ae0cbc76482271e6e0ed475e88331d8e090c0ea88051cae321425581611cc9089e7648ed11d9a08c402487b30cda3aec2ed85bb2d02076c75c8c752e6e089a1a3c0f500ca053c0af8ecd0092029c05b8ed90ce619b4b148ec10cee018c03080f10f6619bc3d78ec30d2a090c1a38e750d9e20b44bc879311b226641779902868f0b3438487110ffe3b6c3c9899906ea5ee41a5845d1101090e7688ed90f6619b433787af10663b1c4028e74829f03d4032815f1d9a012405380b71db219cc33696291d8219dc02080f10cde13bc1a382431d861a5458f814e868f13bc02480f500ca057c766847d014e02dc76c86730cda58a476086770082018c07880550302021c1608ec30d2a0d1c48f848e868f094c0309800862f012407a806502be3b3423e80a7016e3b64339866d2c523b0433b804100c603c4299831700aa0d1c2778181010e123c16089171d86248cc0843478082019433980a70cda58a407a8ec102be0c5c02a85331d9a012405b8ed900c603c424387af0b160d1c76182c1010e05ec2b78eb8868f012423e8677124a604218bc53301ea3b342c580f51d76012423e80a7016e3b6433b8063062e3b442dd892509590c5e07a8049014e018407882431d86604434a892b11d258e2121c057029d057e05380f12ed2138c06e855100b2012424387af2f1601043d985d9029f529c59e41418aaa0376337867131a5036e10f833301cd02de27893768167239c0a740a79cfa3e64032c0530092121c38787af2eca16ba024c0b300ca05bc01d8049062e029c2d08f1d0a1602dc7cb8e7d2ea605041a380dd119e234406d8ea32c963aaa06ec0b3062e029c2d080b71f2e5d4c0248e7d00ca05bc78e850b0492037445780db2cee3a8c0af8e9908de0ec475340dd816601940b78317014e02dc7cb80491cfa0d1c0a086b1007613ac0238243031a0f94bd180dd111a134c32a8fa6868f02dc18b80a70b42229478e4243816601940b78317014e168405b8f972ea6012473e8249016e029c0598231009219547bd415f809202cc75184771d4905060598317014e168405b8f972ea6012473e806502de08c4336866f0282057c12188cf04923dec3c68eca848702cc18b80a70b425d4c0248e7d00ca05bc78e850b115e036c09f8ea5071a0e4cbba8e9e82bf05040598317014e168405b8f972ea6012473e806502de3c7428582311d6a3a2c06d98608283029c05b85970caa3f0a06dd4c3115e057a05bc049062e029c2d08f1d0e1e1c0c29682430282)))) (q (q (ReplayFast.packedGroup 6 0x26dc3f682451266257c380870d28be68741a6835301520c4c61646e19872318438d883f0e8e1ffc44086252db6315c2ba945f0ede0d4c35886bb185a2a3462f8c432d3610642298c4c848b1d1c4af89390aea0912347c4f70e8e151a323c65d0c8b045cc6846418c82494423592448c8311dc96d462f8fb60e041d3456d85ce0d0a1f7d09d243e0c7491343e5a476427429e9238865f1cb4370990082bb0f2c19783cc80f306bcc0740778db61e5203ac03f0a1e1354abd40738e021c3418a401987ca0062023c87510d501167f681d91f91010e3fb9518803b42b418e9224803300643cb8043159a0074322404380321e5c212801d0842293a020d0c725760c8c94b40378a8a4b0a00ec073006e007403b83753391007e0ef81ef2301006e3f5887529e500660ae8a950036191c53b801900e600dc075801b003a2a1c52b8a7106ae01dc1ba815d152a007c03c863300824324acc92d50a8a130c96340418f2e2a440ae8a950086010402388750f8a01142b6852a808b29dc00e8a87006e295c538835700e601dc1ba879715221c6c020804700f229d42ce8575257e40b428a8cc080370074543803714ae29c41ab807300ee0dd40ae8a95003201e40738a1500364e2453b80d121922194862861514f65c1c022401b94e200dc52b8a150882006403980e7003a2a1c1ab807706ea057454a8075003642f40688a770c82058c8d081f10c5e4ae2022ca750b3a15d4860401d803a057454a87f7003a0574a8c8a94803b1e5c0ae801d16a61094569401d80ee01d4a7a83f507de1a3c00e841915325c943c78781008a19162178a3e808b01040229526803b007420c8a98803b1fdc3ab80750036007455e86a70c8a114ca20838331520f2a00ec037003a01dc34982a70fee114ca7c468f884a0fbe3cb8acd2e560fba322c7f30eae007c03c86a70c8a191c26044a7a0620bf4943426b8e326da2070c0e121c2438c29d90de82bb1e5c34784a7006e01cc022807702ba0dd43d9928682bb05742538b43103a09aa347c15d094e2d0c135868f103b0d5c566468f8f660574253803700e6010c03b868f06ea450ca85839515211a3e0ae8b4d103a67245278acd0fbe05742538b4304d61d44ca7842134be2cac54889b70fb6257c347481d894e00dc039807706e91a3e0228047346e1a3c38b99528f67129c42894f51101129e3cb84a702ba2b32253c7b3094e01d4039807700f2109c1f289d28f671084253c15d0f2e293c39997cd159a0f941708a9107df1034552426b806e05743cb8a6482bb548c3eb87cd0f6605740218047271216a41f785df103a26941359355094d207603b876b00f21f343eb86f90fb61eec0218041008a6a4c40e8431039a072c4178a80903b010c02385a913c22074a2547b382ba01d4039807700f21ecca9187bb0fb61f343eb9a930c160fbc9c489d313ce27ac4f88a050c26057a3d9c9a526aa010c02394f52a461f5c9c485a907de177c13584a79626507457e426b934a4d544d5895d02ba214403a807300ee01e43ef9a852e2e129a0aec15d04d60fbc587426b806e057453088791076548c9c487d715f22c843d984f7283a291ca0a89b682bb22941f2815d04d628e20aec3e502b922961f288a50832104c53848a58e665f341708a99084a29b243cc3e510f2529453a84251555228e3aa8c8e90f30f9443c8ae7150e291c39f8419153e0b84be648798086011443c87db114610749be8a9e91471f6c021804526fa0bbc20e8a9d008e14ba43cc879294a229243cca87084a2b0a3e2c7bd0f8a2a2a417d5031fb92076020804713c2192429547af8e8a1dc2259c72f09651b663a296f68d73013435c44a7894e2c222e1c7ed0db220b201bd4f5006d161e3e685f710fe20b2135c431139100de01b952304d620743cb842d141909aea9187db006e0576039807500ee01e4c9940378b0e1e5c2e1803704d6214400d8019003a007c03b80790f5e50bc44086f9105e4e245578af515f60574580482f8a1601cc03c85330b3a20bc1f788790f662c243608b0e90f32cac3608b428f6750744d98885136e257ca9187bb2a96182cce4834d28be27f23d7ca4f147e548c3ed842514711b3631386008b87010c02385c30f662c922e1c5c30f2e2d322e1c0370cea142c2e1942f149a010c00f9acb0fb610bc54545c387de2c4c2e1803704d6007c03b8079183a1be49c48afd098213dc2ba87a52b1a2cda01bc0430082011c01b87af15d100de1358879006e2b842c3c7d72a4500de428807500e6010c0208037003e0114023807700f24dbc2d4852b294a0fbc2b986550c92161c37c8b2116121304253905736ae4d248b29315265605bc07d86cd307121e60218041008e1ebc13587df10f2177c2f688a3132e5c5c573942f27ce290457688a5885e0f9453a48a395ba09ac9aa941d27122b6243cc043008e16a2417c041008e209682c93170a1e4cfa40ec7db0fa62a423dbc2e72c0a0e0ca2782a50ff664a49cc426bb39609ac57880430082011c3d7c5a90a561924a25426b8f2e672c13594f50086011c3d787b38fae16ba3d7cb4f16a61ef45a387af352626b44af871d165a67649c48b048f5f142c5a38b4f00e6010c020804700ee01e42d787d727122cb437c8b050b3a1b042ba930b0a2a4122135d9cb0eb6038c13587af15e109aece587b304d6) (q (ReplayFast.packedGroup 6 0xab400988a701a6003400780b289772bb4cea415b8ebe58f425d80e508b60d2c17482e5163e00d40ad99f294971124b084a19858e5b424fbcc1717f23014a278b9e93af32245ac8e6692a705e4d93418f828a063a36ec2bf34150306c1980c0853b0a7436e9a54925f0d4ccc64889892e050c01a47e9835606e492e451b8256025c9d8806d00f600d4b2f84fb09090b6e01e803f0e422d1a02ec7cd0bee21d43f5883080b70fc49e1400194961f342fb89f712d200e49c485a727ba5b744eb89dd155a2acc25580011582016c5549af12ac22b4455b86b31545016e285860b0aea410498d800589d2044c2ce400192d2292c2fb87cd0b4e4e249ee96dd13ee275c55987e9155a12ac3a689dd0f6620e433480050002016c02e887f15762b443098aff15521c9c30584f70a364c84993892f0bd6189c20f843326aa22244a98a192bd60b6a57fda7909fa164c398852d1b3e19924ebc7cd007e0124209842b1726275a57bcfff209e16ec8214aeb812e0692571c4e90b391f163e685f70f8a4e2a55dc7eb2a31292e4fb8ac50856280a4fbc9f7151e2b14501842728a6292a547c87b3039291639a985093ef2d2c2fb8b4b27122bfc4b48acb13ee2a3c58b8a450fe22aec3e5882d10ea21fc5a88b41283a26dc4998ae32a922baa55dc7f116521acc2c38b40951f291455d8b4110fe53f43ed8a8f0846282a55dca4512d22bfc3598b290f9653f443a8b51157626dc4998ae32ab22baa571c039007e13dc38e85750a3127de4fb8aca95775514c988a2e8497092c1268086948b1ac44fbcaff12d21fc44fb8b51148a28bca9d8b1715472674a12941c948b27dc5a884452c66128425596dd162d27de43a95f3151e1894ae48453081a2a8a4b4cb43167227dc4b48b3510f66c3439e8a45084e2aea4b4c969169e2b8a4b4cb43167254e458d87bf007e00f4391867f12ae262c4b48b0b0c424dd4acd8af710fa2a1c59849698f7e00fc01e87230cfe25a49aa8b4d167650749c48af6969f2d0cb878b38969b2d0ca4a8b3896872d0c55d4b498e720b84cd282831a2e666228dc039007e146a5a3c7c30cfd2d0e21589f6967f2cfc21284131ad52cfe6d284191ae12cf6b57839511ba22cc03a4019803257c259bc019344d2cce00c95fc965f0064b654b2d803232ca595c019363d2c9600c9ab896470064d664b218032574a24ac019092925ae00c896a963f0064b2b4b1d80324e12589c01932852c3e00c941e96130064b0541978032065a582c01933e92c0600c998695fb00649c84afb8032534257cc01929752bd600c98e295e30064c6f4aed8032529a574c01927192b9e00c973a8dcf0064373498180322602570c0192855140600c850095bb0064a164ad9803250a2569c01927652b3600c93a0806b006401a40878032021a561c16d1b2d2af62878ff8955f0c4c17182e103492aae31086030bda180438787fd26f61224a3596d702b2633a552d401284a6a9225cc01909712a7e00c84ef29392a76a6f81ef03be465254cc16d0b7614f47704a978e4a65621b0c0f706c12a5607d9788952320e463c454d8c421532545c03d36dd2a1e38c99d892f31efcb8040a3814625e2347c5750d1d090e025824284df11341374a818e166e1a53dc74f36ed15763b3855c948f1efc523407582ce01d246ac10d11a929e61be96d08f6f113c3db4a7785566282023c7eb008d29d60799b0e94e31f6c8e843a78fb60e9a537c201174129b63ed966e94d706140c3883494d31cc4b854a658fb65cba530c7db2af1297ec7293ac8437086cd454a579072685a529c44d352d293e382971c949b1efcb694a498f7e651a523c7df3269290601f9838947f1f6cb7a4a39803213cc16794c0848f0ae41234a1583fe5aea03ac11f0271001e287800b113602bc003801100e928463ed9808941b0c1cc794a0783e2059c08f85c1095a5e82502ca0524a249fc0fa90ae940b281497e81df220d28160f181e121b927fe219842f177123ae4758433085610c465649fda6f267e222ec45d0eca57724fcc7c9109527ce00c81a30e16140cd1a49f1a79a089a4f5d1d92206076493d49e7a3b2079488149e183a641f24ecda852a524d724e9c5ef0f6527261ea83e493871ef44dfc60b2a9526f60bb8175101515de27b8577019615224d5cff30a2646e24d4d1c10a7a47224d0c1df03b641fa4ccc05900a6265e93490ab0a7a497a4c8c4ed093a1bd24bcc01905d663724a8c37b2c3924ee2b2855f0e2924ae1118162925324ec4c849258dba546a48bc0192fe5241607d81c301690c4601c831091fb03d452448ebaae258845ba44ad915224a406a80110959239e0c2957e91b7078412048d7b11a16a246ac55501d1229611a83d5027d21e60b6889090d7646405f830b30652116a0184c709ca169a417c7ef29ed207603f807d0ded1f163019b070b551ece3e685aa8f4b135426e93048eaf00ec01c8fda8df7184cb1646e198b631843a38c5709ee15d438e86e118ce20ec30987a5283a317c4db893912be1ecc3f682450ec230e437d9a650eae31723d9cc6118ae1c74633941d136e257c631888133b21e5ea9c8c5c8dc3318438e879712be21c443a8c6518c6676462e99cb0dc11e5e630871d135a21c443a8c6518c61ef4422860b16bd1d5e38e857509ee1f2c3a3887518ce184c3d2941d18be) (ReplayFast.packedGroup 6 0x21a340c3910d011d5e76e91310eae41748858fdb224e3b4489a4edd81f2040c82e4e4b8ae63b647259677116622747798edd247e40445ca909c9de749e48568b95203d392e2b98ed91c9641aa778c473235d3bbe025907c9ddb43248fb81e5234d3baec0991f69dd348d486481d9234d3b9e91a81d1234d2a7654e90dd24a207648db40078a1e61d4003889b0d8a246c2484ee5809641aa764c0ff01e643da72bc2bd1cad15c663c85708327024c0c94e8182063a02760c4d52d312fa60b8816f02ce460a432cec110ca2fa24fcd12d202e3b244fc918a973b014c5ce4ee381e23b6402980869ccb3b1c7ef8fe11fae3fa47e282bd007e136402684731cc9347e0f38d1f03be076c8344edf89ba133c9964edd89ba0af435c4edb858e0b341cf4ed99db23b6c07f80f91f953b6e80b80f321493b6607d810301ea3f42115c88110c621841154ed7a3ea42bc0f291949c97012c01d8fef2326463c8c198a502e2392a768cb9509ba01340b582bd29a93b3e0ec81dd21893b36955846d25753b2e87b81d923993b2601d909d214a41ac8568171009a01d415e84dd2b613b1e0ba81692219352634a8d489d8b014c083808697d31e0c5f44e8181ea43da2c0d6410b024302728ce811ca2416a761d09b230207c491846e18dc23162760c1e717d13afe63186c118b93af65e28da7133a36a236ac4ed09020e8436a84c2994b0d5c6524c9d86b20d5c64e4c9b99360d5c6654ebb86a634fa75cd145206a43344fc91a89d6b1d84d0a4eb388ea11c49224e8b82de3a2a758d5d106b53abe07b90a49d5b1bdc9b18086851f09441474eab899e4c8a270c05909c2021a754c1d922e93a9e7fe960323ad3a968aa9337267661c48e54ea3809641da6b3cd6730d53a8608f81529d3f56242d74ac3809a2b0a733c1011ccd3a6e8ef81d9221127e604589f89d3307840ec91da9d2f07840ec91149d2b07647fd4e8b82e6059c8c64e8382d205dc8884e8183b2077c8874e7da0ca022c7f44e6781ee42ba732c1d928e908460b7813f27b208420f6c1ed2e31395e26f97ca9027204c0b14e5183b6417a726c6cb29a5392e6ac889a9bd7585cb3b4dad807e55ea6ccc7db07361ee26cbcd971b320aec156929a9b33365c94882b12555365e15782bd05724a5a6c6d29d055a4ab2541c1751505356615e9a209a8b07047ec4d43ac462e945ba840f174d34ce0d881b51fb5347e8b791e503b2422a0f3cd1f03d607540f3906a9a3f165c0e981d120e5003e18e800e8f071b443c181d103ae41fa368cd1f0f061b4268fd08522d207c48f84a07899e14ec50349f99b5a02b2437c86f13f1340e6818d1f20aa143481f4d1f8a1e144c9894d03a61a412c28a933899fb432429e92c699f7526c29f853b21d933e615a82b9250d129e44184a699ef124c01a4cf3890a00d2674d9a9039a66b266fd27b039a4082668d27b036644da660c7db0cde1fecb394cbf8cc21974659c189022e245a657c2dd194319b439c87148bd305b42dd85e8827b05ac08f83910279323e28684d501fe15f44a0893f1236530c9da983e991311f4c2d4c7982e605dc0bc912698ef1a1cc70982c98eb05dca634c6d821a014c0c68916987304bccab4c35b16604ac0c193b12b462baa617c7df2b511e0e0e9878297ef23c4afb4be9a10e47840ec916a97cf0524a9681d103b2424a5d0d0a524420c749154b9fa91e4faa2f5c4db0bd52e76085808697372e6c8288fe70366402a5cdcb9b2422072488e4b9b835e06dc8ae4b9980aa015c1e34b8180ae0b14043424782ea091a2c7c7490e8e1d0c6a4458b8b1e162c0434b4fa3ee482c3b69218969b1c1c3808e80968345e40ec909486770ceca8887149673164c3324a439702290c5cc8cfa94872d345a78cbf1486064421c8b4119fa2e6c65787db166a645467b8cdf0e3a3344425884f10f61c0467c87df164e26dc4dc895f1196067c5c08c2f046a2ce40fc80c7089e3284d1c96cf0ae65ce46744b9b99a2108c5c04a43969e32fc5218ae0973310ac6684b538fbe6c6a5a8c7f107d624625a7cb81082233425a6cb8119a22d342088cbe969b2e046688b4d085633ea5a6d36d0e0e4d4a5a5c5070a1200d25a0c625168233425a3c4532d252d0e9a987050d992cde2838b36968365b465f841117012cee3dc85a7090e012259cc619271233a24b5c63d12d52cd643e972c83371f8c4ba895d03361a5c2d9880696631efc4ab895d0cf6202413183d32da12ca63b082e7089e0a94b0287b7291602741a54501a70e116c3898501053e64a20adc2a502b50ff6d5d85aa847f0b7cc6041938356048c0b4846907fa064c11f4b1b85ee03dc1598b0b863e0d6c9c9978695ff0b34164830c95a3127c3eb85aa9583044c1829833313d2ace07f987a926f19a42558936955752546a187df15561f4c5598d33150e262c4ab895d357d2ace55994951a862aacb83873b09fa512c69b864f283a14a4cc889b6956752546a18aab2b36506c3088d33350a2ab6a0b8a8695574e2469a49f3824607940ca49d793ae0d641a98d3293af37ac1a88d44868f0b9cb02844f074a27ca0cbc7e5032e0d1c5ac8c5e868f065c3f387e51c05065e3ef87e70fca275c1a38b59032e2aac5c68e6895571f943f3834716b21144214992f19e50d1e3f287e7155631da059c37b2da1004e15d8346801f))) (q (ReplayFast.packedGroup 6 0x38417093d310c65cca070ced9163902e63b586ef0cb2195411d8483030e320442885df047a690430f87a50d9628944bc8ae70172218c4f840b990a2196432a8483030e32043b586ef0b4608ec2fa823d3482187c3d285810d96064c2d084c50bbe289477a8e1f15ce1fa46388477010e038405c8e3b0dc211bc23984bb0f42163c61d96fa81c30aa436580bf1656142c385968710da098c13e87dd01c22dcc62e4477b48216b405d8476898b1dac377830d0a5639d413186e116c22da45b38b6d08e66b7211ed3b102562c7404b8ed905c24f4c43184591cf908ee24181870b4608ec9e6939c847721c432c848319021dac2628b65020e1dac24186590caa13142fa8b653236320442885df3482187c75188510cb21954241818719021dac2fa991b098a04447688b653482187c77a8871069a177c34588652fb628940438aed06ca163c3f48c71047602e471d86e10ee2262c4ae84730f4108ee0c386550b42168c05f8b2b09f60f1c43193d5044e051c1bf803481c3289c11e823b148203823f4c7e924012d960889852898b17d432a86590906061c6408b65098a2e741b2845f24ed2d963b585f53236195432c8483030e32042d088510bbe2d946749a410c3e39d4751cec710ca25e2674c1870bea19649d8812b1e0633a44318e7d0042610c5768b2f058e29e273ec1a50c021c3cb994ce9ab4633a4732c02103492d96438852b1c760d34640885100d60d9c2c78e653482187c73a8ec70ee221944c58b6716d22d945b18975367939d6728868b8d161d8a732d3b102563994c928b2e9ccb117c6744e519ca207040e290529ca3407c0e6927899d308b4ad18b2e99035cfcdba994c8907120c3014b2bb15a02fa4bccb6916ce2d945b1897916d91a2e11a86ca890717d42fc80db0d16025c24187d71d3e2cac3f99363347a1b5cb3d80871cfe02ec5144b2b8e721f5c04b85f501b61daccb7849d2f6228a4c908e7e89071a2c9f98f070906036c300944b1d465a1cb2f87ad0f621f6c2d694ea90bf2cac0de81c522bd16b6b72979c89071a2c2fa85f901b61dac088991d06060c2c7688ead2cbe120c42f8f070a3e3c142d683a704c252040ae4b2ba26a072c93c485f8222597c04b86550e16217c3b298ad27fa59fc2498ef88d171a2c58ec60113f31c14ade47578e0269ca345c5f50bf2036c3b5868b0fe64d8c3ae86bd0fae1ce4b3d98e51cfe2cac51446bdab0a6504260468b8cb232142fa86550bf2036c177876b290a1af454687d70e7265bcaa4868b2902125c51482c7173a3b8c9f98f07354263945f487571cea233446794c9298622bc58e89f91d4a3a9cb3b91631cfa608483249f9a9022fa45ce89f9034a0474b3d813b10c639447328b6c963b5154db38adc93f325fc58e8e6514111d5e6428c810eae3ae41c889f8990b33a46428fdb039a44c2732c6bb178a2f5c2068bb09a732f6cda68c2299d307040de81c51fc932160e581c720351af6a2586550cb217d42fc8ebb058e3b8c5ce8ef50ed6521443880db05de33a476393f31e0e6a8464a86bd1d461f6ca408be9190a39d475288cf298622bc75396771cca457cc25914c99d317d42fc82c7173a1daca4299410c02127c3858f071e1234e46744f098d8610ac3b14ebbb39a180269ccebb0382414a674cce91a713c1ea49981a9c6b1b0435d8e349d8f1dac7834be99d8e2fa2783d78f2ebd3bd627284c68c3f1b4436591f324d642b430f927c9de7061cab44ed982866dd4575446f90ca11ba766c2dd2b4911de3b586ef08ee079c237c6e108de3b32351d7792dc9120ece89a3d09061a8a407c50d1481203639f852c8f4320343d0880e9d7706fc0e18fe89a73495c93c901f24fa42b489a926b0a1a07249e54b738e321efc5b9971695572aac69c4ea3a8966504d654ca5994a0d6475d4ca5994a335a3e3c7450f8d39fe3eb9b81006924b63eb892c993b327469a8353199934ee910926b1742496434a8d3a9cef54d46fe46818d0244841c791269c9705c4be84e3fa4d242942a292588d8739fc8fc8e7680970144027804b216d1af635e86c3263a13349854e1980a23a8a5f4cbe9221605ac8934477b482079c365446f88de11dc96c47639c3238fc70844c582162e741b280e701da00b405084c50ec51d5e72587569ceb09247788240990b3b646408e4b24d648ec15e8ef499031d5c896486590ca07440eb91da90cb45ec0ee92148f4b1e0c4328ef30eda08aa365cf07190a1aec6404193a412472c87a819325e91b0e26787a48d7b1b0c36586bd1ce9347e885912903de417233bd1bb23ae19dc8cb41e79a3e079a783c6c136813c163d885ae9e07117c1164e198d823862779ce99212d118623b8e9c84573bcc0e881d72391041e08380952ca203ac1158460987b5cd4ba283a898771dac3708357187a15d461d4ee5809a3b92780d08d03b245c277fc1e120d13bf6239847525453bee915847124753bce90381dd22e931160268ef2945b151496f4a2798e610946224a25944e288c5168a1f12f228922cbc747332d1606080858083cf165c0f3908503de45a277cc06f163d3abe75785809d3b040474e4ec782de3b1a757c1051d5d3ab61678eac952b077454a44838906130277bc03d0cee1364bae4ef5a4a61ae48c54ef380a2013c8cd4ee5809e012c8364edd809a3b92768c0570582) (q (ReplayFast.packedGroup 6 0x32e64168aed95da3ae2416c82d1de632e42198db2905b2eec5bc841d17b92086410882c9c6b38d49184f8388522dea02dc05b2ad93e0616f80349eff59acd8b4f7b825669f2232cf7b08ce11949134f7ba46e11c49144f778f9a56d27bad9a5043a568a7b8d0ab03de4642282c7330a093dbe382870b0f353db6833831d22790f7e384870307be1e527b5d16d211207648f141db9ed6076c0ec90d89ed746cc0ef907c9ed347240ed92f29ecf13cc277879c9ec7014c02c85689ec306940f3436b86d60db40434f5f887e110c61b4f5d8e62696a1f8c3f1010d3d6e3908a429eb300acac94f578e325bf2196d52506591826974816b23ad02860508608866f0cdca414f558a7e14ec851432b86560cd438a4f53b35a19048ea81d921fd3d46835831d22fd3b2e76591429e9f2d048518effa31207948f44b419682423c0ec91729683074c0e890768da31e0c3688b4103ba3bfa7a6dae519213d2e4c284ad117d3c6615b82bd1b2e0ea49414f0b9e163c64d8e48db81ea236a7a4c0ff2c0524be16094268ae305bc2b8478383221e0a2f4c4d10bd1239e38f892e825b04b44734361855a0d827a3c1672b8d3b5e10c8ed69d43059c7504e83905661f263bc16f1d0518fe1658c7687c31fbc1f045278c7e149a7a2c71d34393cf63a495c09e6f1004adc4879809a21e2754c75b365d29963f08a64862303ec1884013820a004a0afc7c102bd2c3e3ed8b0e960b1f6c582401fb4ba007c83781db213519060ee81e120f90c5e75492f684df0c5c1378447088236d221ec43d362111b6320846d257927ce04989f29e6b180c9c498bc9e634cf4b4692d49e535b5433d4f1f9e524cd4828850f262111be2378f1e9c6b11c49204d919c6a3642796d40f282e1eba36bc3a10dae500a795d0330a26145496e4f299e5240f428690469e53144c28a93089e4f1c043838342925b05bc09d427f84fe24b264fc35706b2327a77ac11b1de93c961b38365010d21964328f25226206ac88d4f25838a06e488c4865839606f44324f2382ea05a48d64e75944e28943b68e50944f289c0e28e749e4345241c7913896972d2c3034f1f9fc6070c8a74773ad861dca5b0c7190e3e290a4d1cb611485097e015825f13453c760869576808b070c0224f1bb61249ec82a81a9242538e64c696489b23364471c4e65acbe180a597ce65165d2d3e6998e3b036e2d3a780cf0126353c660f081dd21053136626923499f733ec98f949a9e2f072c0e291369e2b03e408290c89e27386469981b3169d3c3e39e96c09e1b68acd2346e18dc2673a785d19524fe07c485740b981721894300870b28d13c2607e80ff25993c1e018849e9e0b1c6c38e8bec9e070864ab54ec39d863b3ccd191a4897744cc78199ad03ba12ea781cf0303c207740df905a9e0766a40e499aa9e0315148784efd979e3bee2ba8bd09df3484c8b081af20a93bd6bb980869de7106c20f99c519b13b9e57a83a69cff0e8464a856a81b7036c3eb967b125a09e473f47378e6e578a74dce9b25013b8e8d381db25793b6661d8e9b1dd21db46684ed7867a55aa768c0f501f63f52765c1bb20613aee1c4803499a33b2c93641a7834e33448b081ad223d3ae6ce28b7708522f2a756cead25ad11b691a846d2559069e66881a7037e484a668ccd123e93ace39f83129d5f477c8d3876d23993ab694c8695258d3aa63b692fe8b0316047574ea79a8619cc752d623084e32aa346c3070d192f9e5f38ea503a63aa2752d09103a241e2751d0ad23e607948c94e99a1ee482c0f291cc9cdb3b1c73649e793ce484a73eceb3246a11cc9564e75839a405a262c4fb098938ee81890590eda412a70cce192285157e2af989a9c33459c3b691569a8b074c86e4d33a6724b4c3b6934699ef428478081d303a241d2638ced718e242640ec917c8be717cc96b4ce9a8ee0652640c70b0c0d31c60e981d121052f9e8c590a503ca47aa4f0cee723ed1af635e8be713c254b2626d143034e47da622d153208a06bc9024c3ba73e48d2198c331078d2e76b998ef296e7463c0f790a8944b2dcc0e28a2496e7403c0e6922e96c31acc5c146e19d321b8484046a3842a606a05ccb610c9602e435199630c0521861be9b028d47218432586a296cb06e40e6900089f706ac0e284fa95db10442158427198d218657685a3030e4ec4301818727622184a438ef296c3192ca254aed8cb202e4642864b32da350a01bc03721812b9e381870f0a512b664758b8908422eda520cad919ee33ca513d26703824112512c1c1205d27c659b860692f30d5c1a98b7890db0dec9df4865836247ba3f4d00f08e240423d2d22f08e248fa3d0c47320511c460268e188dc3077488246cb9b2e311444746bd97ce45da345c4310846105c6d9461f9a8a34ccd1f91188b5b16b4208842b18a516b6626841f18c9163e5469aca89f7070480444c5a03606d48f744bb9ff206ec88940b98c7602e2241cc5f0d66317205cc5f7017111de77e8efa88df06ec0df904084bb6504a259ac6847b557c11dc25d29d502e632580b8820f6a7c30340e186060c2c38a40b98ed6120c2d185a1017219b439c97452df21a4427986f70fe6064a05cc76b0bea1af432c823b0906168c70f818719021dac05c80e1020e0c3411e87f7032508f638187110625064e0c393d52ce2089a070d3b12ede) (ReplayFast.packedGroup 6 0x60cc1d4dc78eb665d26b7c411085635ba6e2c1af22b12e66037806d07ea2e626dcc6112879368e5e2968936a9362e26795aa9aff18f4a254ce19ad2107c6bf49ad935a27fc2188cb696871c647944ad3968638a227fc0c33602031205ed5890a5213fc9de807f01790f4681b83d1038606b480143d1a3c606dc80843cb87a20f2cbcd8ad2998f275c6704b45888669649f194fe968710c42158d808a5b164c398852c95571c9c6654aa58c4e50f2550c97f01d52a6e71484231b45293e3e696e8935b368c2168d0c934b0d4c69b4831955634fa3e3c72f2f190e96385871308b61f1ccb383a481d72d0c07543a588b6652c1d2482da4ea680220ac41108291f1e22d8aa107490a8617282a085471f6c151469ba0aa071c8b046978d86667225ac6db09690e263de880685470fc4418415b8ff6056a14fc7430d76682434b819d851a12842b740eba71203aa0adceb502b503ae1c49a4501d60e220ccc7f1123103ae075829f033237846e88dc91a5e36cc3f3861308866de44db89770f8e37742138cc71b922a9c6e886272b220a8c0ce9941165a2f1458f8aa536da0a3411f8dd483330a7c3758199082238220ccc9a5105a50744db89770fce6a7431395910d9a0a8c0cc89ad14ce3504a998d5f165a1034207869b1a3a684c65349ad8e0a50744db84f70a16105cd6484111de6384c5678d7f149e0a0cc8549a58c4e512c2088dee905b10446fe429f883e189cac886cd28961c14389842b086220b4ccc8a9b1ad209dc59640ebb4f2564436687130332116c1d2875b08b603ac14f994b355e0d2c4b69963040232123e3c87f0c4e56442fb944b230e65043d98f850f8a1b66b73976687136c5436c83891ce2107c6e943898db20a8c3e38e691ba239ac1c48e6f0d76189c7358e53289638cc38e857535aa261c9aa8857087e38223e3c6d905460e24313841f1b9a37145e28dcf0f8e1c6c3de86bb134a26fca258db8934b26949aa948d135a257c4bb87e50d2e14ecd6a46d985461b645a28e8d1cc63a443a683891d261aecd5489751316189c748944b35a239225a2c2a30db22d141c48e5f1d0e12ac31386cd28964d34722860b11024ca25a2c41f1b962f1431383891bbe1ef4d548973110a512c4df8dc2954309ecca546d985462a8436c83891bb2307472e86271d0a12ac33486130e9e2d14a0e8aa3349626dc73d828d2b22512c0ce9941165a390c58f823f3366341a36ccaa105460e2436c8dc9178a417c6ee46d985462a841c486270db2184c6c584ab11024cac9a686cc9b17104470d46d98c4e1f9c5818e611cb21aec6fe843f164e6e3c4db89b5051a257c4ae86d9363633bc6c5993d165903ae14f834301d60d2a550c3890546189c20f90811b8e3074a0e87bd136622144df8aa0a1032f1431390810c2650742558aa3136e1aec49c868f289636fa840c42b1b4d0e263f886272b2217dc0ce80b732820e243d98951163e01b4c1d42a38d9a1c2c3fd9a150c4e1fecac886cd03320a8c5894539887e257c47882d906ae68e4d628539319541e614198eca0ef098cb6842a385462a0283ac28d2c7941be532941ca0db1f4c2d3506981f24d84b1f50658d8257b21d2c5090a0e0e9401a5063b44a68ea122c71d048914060ad8500a0bf1aec55150598eaa1fec36d98f509c662aa25ac4b53451415e3f687cb2dd5414e237925ca03f0b9cd4a4eb18eb60da4cad429b85365ae2373c2b91d61127624e86e69f834dac7e04e35a03e38d2828c71304c10e26b8f860086630bac1c4826081d702740858213066203aa732d44b1cc9413e18f832325291e7e1c1879ea0971c143858794862f0c5c95e50498e0a1c2c27e92a0939b022c4e6504798ee3a2c8975045855e0ae494c4ed19da203cc857425b84b629b2273c4e7301a2e0278cc2bb1e31410e3b18e0f36e2307213fc3a104fe1382820c2c9050940fe1ce83f4a07b32bc16e974a8dc71b943718086a06b096cbb1503395a660d2817c7050e161e62816c5a909d256da814d589277a5fc2813c4ed1701409646a802d3129407e23a84732551406e41188190f71402e383870d0f3107ae8fa90af03d64942800c47508d24af23d0c4750f4123264f988c9304d030608880e101813ff613982609acf022c6b34ff39d2e418a7f6d5b500693a5680e8e951fa53fa686d91b503b2493a46bc09711ad3f9e08f94e488c30ae42304fe382562cba7f0c9b512ba26dc4b79abe9fbf1b045304b7383b62dcc9a54fdd9cae475a7edc277016521ae08c886a9fb305b47ec4fd182263f44c8c4fd982f2460a7ebc17502d246aa435c86b01c23f46ad085249f934d048ec85bb26513f161d09a4328053f0622494a09f73244c04d4cdf99be07040e290549e2f3c5c93d81bd22c13ede39d95e29f6b0274da98c849f67309c4ff8b8a9f5f206c40887b89f5b044cb2f4fa980fe6bd27d3c6bb17893e8e15283c69f3f1ac4b194f9d89a64c6272bc1791cad3e6e0b5918c9f330764867400fa4f24b4494f910123ae07640074f5ba6d21ba213ac2752da127c63948f5a868b5b844f842a185420d127cbc7bd2b9d3e5638383449f1f1f7cb6388089f1b1efc404484190825d9c3cc4f8ba31e49742dd926e882b588c20a8cac9f1307648774f858f9a169a1f9c75b06d2648cb28997087e30fcc1f84eb991d62f7466c842d1afd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcea851c0492d752b060248ac08a3f012428f50a1809261fa50ac049142924ee024893aa12f0124d96509580926a82849c0492cd527f602489fc844f0124113448980921222848c0492d5528de0248a36a11f0124b0e508d8092636a845c04937052c860248b20a1130124a2d50878092694a83dc04931c9415602499e6a09301249d25035809264b2814c04928913fce024993e9f870124c874fbf80925cca2a7c0490a9d3ef6024985e9f770124c1d4fb1809260927d5c0492cf53e96024950c972f01245cb4131809204c27d0c04927a13e1e0249378947f012451f4f7f80925af27b9c0492bb53d9602496e4902f012440b4525809214927a1c04927b53d0602495149e7f01249ea4f3b80924f7a79cc04928213cde02493c89e3301249db4a5f8092297a38ac0490e291ee602487b89da71c6cd6a4ed1853a2bea744cb491b21396e42a948d0fce300272ac7070e1a1e5271ec0491e6d38de74484ab1cdd38be3ad9ada92a301244a84e2d97b62d7c5e887df34dd1ba63db86e89c576dac4db4343a0160d0a6c8cd910856667a6c8cc2d086631926b7c44d1a7d229642c95e92c02229243cc87910b1359e1bd83cc905b20b43f08c8e9a9b0124a8b4d4380920614ac0901a99ef3fcccd54ca1a86a1ba2196d4830092042c1964c9f83de42c2647c743350d2e4e5c999af03c2077483d4b93a1f649c25a2c503343d2c6e5e9861317a12b6656c8eb895cf2d6c5b7842516bd2b4e0248f7e958710ac56949a5993e26946674a998fbe6d3a493c761194122963f38d4c90f31f7c3f38c7a8f371e6c21e844b17751e6e5af843f16b91c3e02498648e1301245c947038c32185c5f846958d2a669c6324695886210ac6214671888611245dd41eb887207aa337c6111add19b63a88b448bf75754814456781523b42279c0f31acd11f63588f1888c310546a142a18ec20a82180c3012069001e26a800680330df400c423d8fe208f21efc5b910f10b160b788a4848f03e454c40e389a22b0a06cc17508c102de0e48c8e80cb119c58d404981b20194024848715ce195c05b40d9848e019402487090e0602dc32c865701c61e5482a80d8848f02dc03286591f7d038e824866f0cda1bbc03286590cae13cc1ef4065af6e019206cd049058a6a0a032c065016e1924bbc4065816e19bc33880e3048e0364024848715ce02dc82487090e1e19b4381866f00ca3d0c79d8f390a1a0b143ca864b0ace3d0429d8e2d1c561ad471742c5a09219bc3368d911c6e3c4471e40658e1e1804032824701b2012405b864b20aa1c2438187950092121ca848ae7209219b43378fc31f62364482480490cda19bc28690811c6e38f44a08f1112365a7c7d24247816e4124384870f0cda1c0c33785fb0dde396c3cd40d9816e19bc3388f3f00ca091c162866301b2038e2f69b2081b33eec3878fbd00923eac26a87090e063e842b3847d0a7639543b588770f32160c67b80e3128224f434a892729923d94c3794bd2ea2185c18c80d91da539567d5853b1f7a395482485ed0172220272ac04908fa41243368c1d19ee1ad472a42c58c963efa123c0491f5613540329049007e1c2433687030cde17ec37784f30f363dcc3b58877306e6cac32580e31f0e0aa41628fbb02ea3d9402782470c3253ba840c50d0b0941c64da895d1f19417e5e28b83083a30622d6c5ad16de2d742098b5ea0ab14347d840dd80da0372753cc111786104c5ea4e399d4e38e2829c443089a2d7a826c2cb2da141262fb80b69b173a1c12747e981f2362a3d0c7a10fd12ae655c8ac90d6a2afa823c2c507994116111994c9b1714f46c547798ef26cca81bc72d278140460ba817924593dee38687071ef537168268dc524192c2e07a8b0aa00f118c1e09aa29b1b41146c641eb83d6077c0ea9098a007445c0ec90669fb362045954f6b8eae0c344fc93e5051107467b581d1213a07948c141d183a607448384f298aae54f267bc4cf095e565c2c14be78d7a33dc2868be68f0b1de43c298e49de7506c79441a99de648340d4926e9faf1e6c7cdc79d0eaa1bd2237d05308de44ac0e490149eab56dc27685a89d57137426d8eaa9e531f4c9c795829bbf377c7eb8f9b24793c0633785032c293bde0958aea9de73bcc80381c323d93bce0d681b720313ad69dc84c290171f7cb77880a8dab5fdc36a882e84bf097c1534ea5856a0af49474e8d84060f1a34dc69b039a072c7f54e7b9cf606e40e5911e9d170b84ad04e87b6262a8273dd1610362484a472d143246a06fc9694291855a0c741b0829111ca23da738c751064d397e383950e835306a482644ffa83613fa729c5db0742169a350c6a12a9d392615b8ef69c8b18e45504ce18bae17643fc84c298ef31dc6704ca58e1e41225b2cca5183913ee3d685d8898b131427d8b648b97172c3dc4de19bc23c0271fc1c5359d378629d853f21cd35be7aa8e3e99c33a2c823816d221513666b78ce12662136498344e789ce1a8440e4d6f89b635ba6e7d22d18f3201491945718ae231e46e74ddf82ee3f626e7cdcf2479374e29f853b217d373e0b88175225d35be26a84dd261d338626b84df261524bec8e892f04c11056b11841493273ae4475899284bf096412f468b8d1635bc6704d518d761b046a84d6989b6224220ac4151d4a35a26c3c53d1b0d37360c195689b97) (ReplayFast.packedGroup 6 0x78c86491f7257a428c03c812f076202741189143255a06945388e7d07222e9a03cd0a31efe3b2a014c1cf05164b3c03c85b10ba24b1c8519143007604742688051146e00a4448411d820603ec07a92cd20625dc48644029839e01e4014811d255a363415e8cf925ae28440ac8fa0823b05fc84983b5075a1f6c94c82b125ae039e80d984c80f300a402a81cf02c601ec03c92cd01ce155cc7f80e900562d2a073c28b259e01e49668131039e6534014816301ce05fc8a185d3219203d40ef92bd077e363408e413189ae134496092c70902598208ed2ad007628dca3994d311660b14a5a40e78462239203cc1cf329a450c01d802902c605fc14592cf146e08c408184db00f200b401980e70ba643240ef92bd077e363473e88e529a5039e96784db020605fc956994d228600ec03d8081010628dc11897fb01ce03a43b385330ac64b1c9a78051023a0efc19c83c508da24ec09882bd19f24b5c5088683215a1bd2098c103228600eccc594d30a166164765411da58e01449a78319259e136c04080832532363444993fb11d21dac14a8a771d5a4a1cae286f70d0e1a0c65795f332c901e60e7802902c601ec02a8079257a07540ef91f721920274c869577351200d203cc28b259e136c08181cf0052058c0bf92ad329a450c01d807b0102015451b8231077e4a646c6804f1126223ca3988e911a2226c45980792192047473e88e509cd047608191430076223c44d90311d962e549694079a28628dc08e802b012a02748188ecb23ee5f2403c9a0305de4a1c1c68284823b039c01a8319051d00a614592cf039e28dc1188029025204bc62691f703a6075486492bd09a60c442ab8563259a4b1c26d805107620f0c956812922860474017813107fe1f5cbe882a9051233e2188c12f23ee074c864823100520a2c0e780e9021a1992145c1cf146e08c47a5901105164af49569831300e17248fb80310052047409483bf03a6450c62692991b1a432402784d31c96594407498632062043496392cd099e0c4428992d29c97155c2b192cd258e133c72544d381e2040c074855725990a2e7a592bd202206040e792d503c2075c86491f7025e55f4b5a83bb077e089c7bf903101f6450c6c692ad046240c47658e7d00764b1c0288a370492534c46796cd09a6133494392d705164b02808cf4b07624af27a5c1d503c647dcc1892d4946f05dc0ba816902de4b3c95691a7130b28dc8a144e7839e139c7bf90c88bd7073c7bf44e78462031c0e981e103be3ba48fb92d5257a0ec4c1892ad2022092209ec189255a05f48d3818b259e060c8a190c909ce4b3432892d503e216e44c288bb115e04f2273c17d234e062c9678183228606240b2810f21923c5426d84e7258e33f42dd8f4b1dda61dc285824689cf4b3c8a18f1500764ab48d385d3027a22b427388b90a16597c77697d489cf136c95688b3116e250ca3989550b0a363415e85eb0ed64b5c3ff84e6923b08149cb46b982ce047c35c813b055222cc45b8acd09c224744aa92d72582124436494d6a0ff08146cf4c89a206439487b84d5191128b651690d125ca14f49704a2d945a432c29d90cc945b14fc51649a9935241fa7cccf9923593e267c491c486a70b541a98f3ca2533a1c5d3482b9d72109c21088eb176d208e894912f226220ac41183eb0fe2372c2d551318fe221fc48c512f90fe17dc59c512d8bee1992894c7f10b0d447688e86738ce62f72893c41f2243104c4ef511d882610645d344498ce22f3421dc44908762f7a44cc5131131149639f85250629446605c8660a22f17c405c50b5a43e42d40ec9198a15b54dc85646d5842a428a2dfc5ed0f9a2b4c85186d48b6716fc2d991d28b6b4c942da91c2a22b152449c9b46a2231c74cf450bba71e57d45214e33aa72379670f8a429b0711cc85d4be397c633768858e331bca109c66e84232d0a360a885d10b17c5443e3ef910d9fbe2c9a885c42b1bc9441610199a4a2031fbc7a0497d8cce1b044be4fe38c4a180c10f8b919fc616aa5c7cb91171e104cb8250fb8efa1c52425c7d31096192cd7050f5b1f22f92878ca9918121f8c61250efad0a2df286fc45131913c4630087050c065a0cace4d5d839a0714cd440ff9e2a03fcbe790309ab71fb4cfe4d519aa23c446ad86c11ab93556d8980ea9aa335546a88d529f030b8c7c044ad81f214f42564aab82da047cb3a48a580fa55da43cc8a510f11ca63948aaa96372c6c5ef50dba1be436a78cc7331e31331e07d8c7499373ac481a951126e5089635886bb0449275e4eb8c9b198d34f6a079a591a79438eaf284609da3695c4c34447888e63122ecd9c334e1130e2c685990ffa17542ec84c302b23b42870d01f172d0f8e15c95b307c5437e30b86191be50cfea9e833f0675437642d8b2716da18645fc50db9c1618546ff50c7821a5532860cb59177d012602493aa8eef01243bb477980921de23c2c0490f093dee0248f7a8b9701242e54dcb8092372a6e6c0491b9942fe0249568973b01245ce40c18092030280dc049203536660248d98a17b0124d9d486b809221aa7d7c0491f5d038602480e09fa301247e850b78092518a282c0490a090ffe02483fe9afb01246be4b8d80922e32858c04934f90cae024832aa15b0124c3450a580924a822afc0490abd064e024819290270124409433b8092)) (q (ReplayFast.packedGroup 6 0x29c9668011258202dc8648f1525a64e2406a914302ce047c1309031027a247496a865d140e4b1c2f6958881ab4e2496980b72192004496080a7259a1684967865d20fe40c42898247258e1884ac440b7814e4b340848201214262f4818853331a23c248a18167023e02dc96384cf25a6144c0e4857d345e04ea05bd8bd0ac63cd2008c2172286047c0b380a7259a0a3c00890a1206202dc9694011814e4b3410b914302ce047c147821309aa00fc02690c91e2a15f4cc58941127a24fc15488b1123653247a3849109160e341348011250e0354b5281f120620a2c96a428f8a6662f4864853f25aa4b4c1309031051704f448e42618392599cc524217890e060c10b92d50c9a633a10bc0a7259a084c26a86111e6a432478a81f10a7e613a109c50b0a1e0a12053c651022e195c96a92cf25a605b42dc82612582135c10980a7228647dc10b94e5002a5cf42858515050b61dc81842618ca24b5432b92cf0b724b4c142848104c2450cbfa821323ee137c14592d7206214842a981c920f62aac0e781f111aa4322130c285090219440a4826109f262543fc946a84c3045c32892d50306195c96785b902da432413091f71b16231a130c285022e060c27082a9090201642748657259e194496a812b360e0a2c818803901e60f7c26f92d70a4231bc813855320f600d457a8fc304c21a7c38994128517148cc3b42858ca24b5432b92cf0b7205b49698117258e13441099143042e3cd486494e50bca151400a835d1295085e0e798d0842716e408f97fd1fce536c8fb81f103924324850903081af48d4142828b0c92035c96792c1042e084a06bc285246a024432492cf09ae035c86480f502b25ffc8fb40d7850a1924967923531fe155c8fb81d501ae40c42d885bb2f4e4b1cc8884e30ec2156cc2c8f7330310a1691a80290cc2198c0ac8284851748d40eb923501224b3408197fe850b47dc091923501224b4c32492d5050a40c454a808d19d10a1632495e1246a02448fb97ff246a03d4c2c90c8845b3c240db808d0a26594c05742178c5a18a42d88651246a024410b80630262469ca6281d6842f194491a822d042e40c2116c651246a02440148cc6842f02440149651042d084e0ac91f704264b1c26885bb01ad075e0ac91f683ab4b4c0bb8029012203ec12088cf03aa4b0445788cd117263ec046914303ae469c09194c52fa616c496382138aa256220ebc0290262075c0efc5b118e9075e0bd812902ee00a412088cd299241140b192bd04424324c149299078a0ef47e141d589ae612a0acc15903aa024401481d716b61f6c7d2802920022d7a0ebc6270122056410982310cc6075c8a185a312da16842f681df1f4a08c4116900118da645c2f98bd483af08c404881590426198c96a828503ae469c0b081de850b05bc09b821302b2075404880290fb60a140ef91a70bce01d42e088af258e233c46d90c90aaa3a7a142c7db0b62179c8d385cf06f61ee2109c2310cc2189c10991a7259e05dc0ea8159012200a411889c50cc21994c7f90c901ea090446788d3298622bc03a9143030a25b4943960d25ae245c0899031094e58ea109c1d502b202440148231042609263ed9092842f432407a8c748427084c5ad41df87620ed4c2b8249257907561c68159012200a40ea92bd03ae469c0ef8217076a615c124d29921920d0410cc323171d085e74185cd076a3ab435683ad28722da20efc15903ae469c0bf93a9228605bc01d8231259e077c2d889d3076a0fd4c26929905524b5c0279adf023a1982109c2170cc1077e6cd866083af05649d481d683ab05641c693a9228602441d891a71bd600a41c681590762469c9d481d483af450c04880292f810756bea914282b308c473e8159255a05d4048802904622d7c10c8215043a43248d392d501ea236c46686610bda117c1a48533163505669568091005208c42368b5f02b2075410b821325aa432407a86610cc606044ef8161349251bc58d82a90b150756048823108da05645d393cf078e5b243fd80b335860afc36e9a6919720a0c75486ef20864b5a0acc23108da02441c6981d1d722f74c9780b588322eea048c1c525a5023e24480ea80f33a1c7bf40298462073c0148ee900f23dfc81881c325a501e60e782310052278477481d5234e077496a98ff259a01e404e84d3009a3b8c51b8f7d1ef2056405a92d329a6075c12482852062233c46985132986250c48280af0afa161438f8091011e67ec3a3995e816b075c0ac81cf046200a44f08ee9234e077496a98ff259a01e404e84d3009a3b8c51b92d303be450c08f9a4f25a600a477182311dd2056414291a7039e28dc4f0804d03ba4b5404e84d303ae077c8a1811f206263fc966851300f23df47bc80b5116624b20efd03131fe4b3428981d500f225b494381df111e4fe44ac840a83bf0aac0ef40b5913a250c05a857d0b0a02bc17a874701226582142c2b103bf0ebc94c41d7805208c42f58ee882b300a41188ee9039e075473e815883ab00e40e9cf7f206105660e78029234e077496a82311dd2278404e84d3146e09244668923255a63fc9668079009a2a0c94388d100a63b8ca698d590552363496b8259067a3b5c50882a70d4214cc1e08693258e3eac257847b006901e626d84cf09aa4b3c96392c10ac61714ac44029839e00a496a81e103ae) (q (ReplayFast.packedGroup 6 0x1ac1278657039e5f5c87e409382d651cc45f988b02a9024601c808900ae015485c82af210605ac2e990af0ace11ccd93408d899a134487285a121f90226044839120cd02261c680dc810b0154841805921da170488385bb21fa015c85c82af02d6174c04290f7099e193488190af1d02022483385a1101e4392044c11f037e693a042c0552106016487685c1220e16ec32490fc80c70dd4003406189b605e4449405f8ac25622027c04f2add00fe0c3957d0776089a019c69d0ac25a42014c925098d0026186875713f240f2003c007234e00240b28029259e05dc0b98179246a450c956812907624af40198163076a15fc94c90c906822a8410c4033800e469c0b0800900524b3c0b98061228500a60048029246a05d49568007234e05bc4c240298c9a180c01992350012001c8d38a15228605cc96785ed005100ce51b80088053001c8d38f9302b248d2004c03f246a075c00492cf00521924d534029807e48d4048802900124b3c9698007234e4b343318103113253742e49031119a233c46994c911da250c02f853300c6088c11092bd219233f419998632b120c64191803308f64b0494c850d0486135424686a10b0a1b1496b40638a6606040b196510062618c67e405f807e48d4048802925a64b34a6e88cd2992226481881030cc6001c8d3963f219208847bf403f80124b3c2f68009259e193400391a71f26180a004c007234e00248a1803f142a017c3014061800e428c8d3405f800e469c0049143007e082c851403f8bbe001c8d392350cc219940148091023a04c40ef92350122001c8d385df0cc20474014824111a223fc00491430cca05ec094994d302624ac11091f7257a43240ea88fd20620c8c0899299076a4ab423698ef25ae00462788b808013177c9698007234e04dc004817f007e48d4330866511ca00a408e81312fda602c0908010807f002496985df000e469c02a803f25aa197465f811725ae137c02f85b12ffa544c8fb405fa5ae137c08b92d3000e469c7c991f7036663ec09097fd115a16dc46292c709c6017c0e78207032a024c864405f82fe5c8c01883b9206500fe00391a700124b4c01d86510416424c96684db00be47dc0d998fb02425ff445688af007e16c444a903107625c8c01783b52532013c03097d128420aac96b8a6d250d018694c806101fe3c5418c8f272ca2624c53b829512764a1c12d8eac80bf19449668007234e082c0048c3900c618a40444009a5a6177c00391a700be63ec8fb80091f260214328862900c64b34044d8bd1e29021632e8117000e469c0ff8dd680c7001c8d38f930b6207fc0be812f25a61944c548629259a62f467e8ee10a16144c142400980be4ab409b803b0bbe001c8d392350cc219944728029125a0474098813f00120214c4488d107ae253a02fc1370bbe001c8d388af119e017c91a866111ca0474042405fa55a017c81888b712aa625c96b88b311ba001c8d3817d021e018c04484f115f22e0415482cb25324a1c027839304e25fa4b15867525820bbc291991e8113018c00391a7255a017c81888b712aa625c96b88b30076177c966865d09b6082c2f285b12e4602242e994731b1a33e450883c51e7502260038fb1234d018e956805f2062001c8d392d3116e255448688ad118a018c2f285b11f2647dc0d9812101124b347d88f1481134b4c32892d50c1a142cc2c81ed2191017e45b8955312e22bc46788b3113a001c8d3803f00be018c07d80f30bca48d486485b10ca2081c81292d50b6e4b1a02fd2d709e24b4c0e48007234e021491a8af900be0b2c8fb928705fa5f22042c0290481017e0be81171b2500fe45b8955116622742ef92d3000e469c96686650cba136c289817d0bca2acc008c5b11dd5001e06b80a7259a017c32e80071e2a3c2410781d2800f029c00892d300be4b3c32e80d52286001c96684db02da47dc091814929ca073c776803f0a26074a01fc4db0bca2534a618ee10a665944d169031011206dc0574007a59a136c0b691f70b6216ec963803f20623c240db808d0a2602bc44b88a12992251c109857d0b0a4b042998ec1000e11ecc5f92d6807f16ec96385b1030647dc0a4810f3126432478a8eed007e142c28680c5016e4b0201fc5bb258e16f42d884db02da060c02690690a6656249608085159a4b5c7249287007e0af415892ad25320e7461e403f809a05b4724803f09b6641403494b5128224844028585149a1242042c0850552130423d8dac80bf03548a1818325a600448fb8123014e4b3432692d503d208b4818810f02764b1c2728b33027a017c2d88151012a61620a8d1f721923c544648aa1049d025627293bd012a1684595413d821e4b34299853f21920254c2c8f7f30325e9c10682dd05364f749c198ac80bf07a4091861b12c2258c45e894311520544033805f304e15f4864850b30b104ee0f48123099e14ec2e0861b12c2258c45e8943095a0544864805f311e616206ac01123ee4b4c0d981670246029c966813b115a22cca64889d01aa4b3c32e84db29b616c42dd92c704264b042868ab32062043cc498f15027a1ae2109d7eb2b12432478a8533304d03560b3801123ee048c0d9813b116e243445688c5014e4b340c5864d25aa07a4bfa860d045a27cc2d885c10a16143481890c9258e584c960810f016f138436b827e8023) (ReplayFast.packedGroup 6 0x2804509994f13e9035e00d981d141d018e031801b151e283a031c9df000610e4035805300aa01bc504806313b611442278453138a2e3c50987510fbe50344db88f101ae272c1b783512bf23b0c31189e881af018c4ed83830036283c036805700aa01bcb428e1f07ea69da031c9df0036283c206840f13aa5a144e5404780ae01543f883eb1acd000e023806300460084001858902d9000e4ef804700c6276c036806b00b2014c12780d70ca2194c3188a1313d210fc97892f70a7a000a0b6c05300aa079cd4789c4808f006c50789df02ea28040b6887b361a011c5a689ce82db05d4500816d13be018c4ed806b00da093c06b8a13087e01645048b2717324fc44db9389198227b44bb89e9355227ea0bac01b141e01b4035805509661f1c3d687b10fb60f2a0b6c06300460084029805532e63d844e240d78036283c319940680c7006c5078063171a2822031c01b141e63243ff8b988037277c06b801b00c6271421289d500d601b4127883f00460084029805502da0694638837b211e22020b6c9df01ae28040b6804726d2273a0b6c0d7003620fc44089df084a27540b4c7db0e11018e0319121033e276a031d44300c5035e06b8169224e50fc4ed40d780b2014c0b4951f13d201544e2816d0da21e0c0118021034a006c50989c50c3205a402c805700a601540b3950513f62e3c3f280d12d9e035c87484ab13be3bc44f683b30bb905b6036806b049d05a60b4806d00d6189c127416982d2189c4e24169839e184400d8a13004600840298169034a17fcc9d862113d227b40b389fb02da51744ef416d8956006c509874f136e24e40b68a09104621fc4f184f70a8e15cc896416d936a25744db8977127212ac00d8a130fce1d3c3de9b6d13ea1cb4ac7908913c62e3c27b95cc82d305a40b389fa82d305a40b6862113d905b602984ab327627a20b4c05900a601547a7416780b2015c020c7552c79006e312806b00da010412789c50036280443b805300aa3c2a020c01b348a280200dc01b14121ef49b189fb0fc21aec037876b00e21bdc3a1871b00d6015c029805513be059c5c7837506ae011c21296fd0082218c4ea83d31acd059e4ef84291396015c029876505ba0d2c22b80628037006c031d12113b5011e3b5806b00de0c641ab80628037006c4f488750fd6014c6508047138a034400141138c6e512c0894163ad1e16ac2d485d50fae0e820acc1331d7606920aacb8f16ce2dac5b6994f16bd054e6f0955282a3431429e92ca816f034405b413f86e232a4003413d9a7204f420f842b1b6104f671284111bb904ee1a88b84826325e45c7412f8fb62bd43dc412996ca0232091c29f12ea262c072812333420b4cda441238cd21d0c35d829f12e625d49ac898b09ea4fb2090c68b016a19cc08e411f8ea26e2a08ec0b50d162f2a05ac68b016a10942098ba4816f5914494811c816b1a2c05a80b6823b1d1c27b85750a91044e2df883681ff18643a780d12229035e29980d681bb0b741b499232ca2528a06bc0ef14a5035616f83f2818b1dfc3ab40b78d162e9a057c50332761d64846951c814f175c27d9aad0b4d0256625842316e1024e15c82bd0ee102469288d4523fd02361b8800681131ff43dc40858bfa204a03acb910c0500961cd8fc2802b1eb42d3400380da01c4037806b002a1bb41778021017e000c869805921da015c85c8055210600941c69ab500ea277c507841313b60deccd28e8b2b4655d4857816908ea001c18390b3074e02345458e810a4a1474870833527f901d603a90af038a440a03ac07520ce01ac00a8021017e69e46cf40758396440a012c06d00e201bc03580150dda0bbc00190d300ae42e402a908300460fd40a3973120ce00948598395167a29cc2158a92804b01b4011814720ce01c4037806b002a1bb400190d307ea5cc4183830525de001c01290af27463a1c9fb89df1476283a012c1bd08ea277a00acfd50006434c02c90ed00aa420c036806b004601bc012838d07ea051c3ff9067002a4e8c0e797d5117e230c4a189550bd243f432b864d21ee3b2488391030a26610200ac06d004600941c6814720ce0054037800321a60fd402a908300421fc43e697c1039e27f463840258072000c869805921da015c85c80552106008c2e9802520ce55b41ce808d21660aac9cd88e111b2237c4aa892100ea42bc2b38169112501d602b90b90006434c011956d073a42cc155805921da023402a908300ea05b487e86570b42322203ac03900b243b402a90830ba622347648657138243f2012c01500aa420c4ea87db0006434c036806b2c32073c1278fa5153900560e491028007015c02a908300da01ac1e980850112000c8338ea1117622bc03a80151faa06ec0d790af21323a3412740158112000c83380552106021402b8ea102d642e415788c112060f7446f806d00d601bc03886ed05de58ac85983070125000e048808500ae015485c82af210605ac02c90ed00d600842e980bf011a142c01288c1123e054c0aa8003002a073c449848b1b3e4394857988d1d01009606e806b0042024405f806d00e201bc3768d1705de022402b805521720abc841816b004a240c46f83dd2c5642ccb14809388e2001a048c08500ae015485c82af21060164876806d00d6174c7ea8039011a02440498ec9010a0154841816b00da)))) (q (q (ReplayFast.packedGroup 6 0x5560aa8b5b28a62d5c2108b5e82ab0554b428b5682ab4f9c5af837b16d60d642078b5d2a7205545478b6c82ab1ffc5b5821f16e22d9c0aa96df08724d9a19acb5f06820cd419c4341907e2b9a19ac83f0b5a4e245b1833519822da219ac21f16e21d3cad184390fb60df43dc87dd281a2d245b38a6506690cf63f685f716750ce62148b56866b1c245b640a5b282180c30087b9014a000a199c91303460e2c00143238fb63f8210fcb5f292a2dbc2148ae70b5a68145ab4159843e198432385aa8007000c0ac412f800604ba188c0031f010b4600184c28547000c15142c5800632ca125c00304950aae001849c8553000c371429b80066a4214ac0031fd9016e001805a851f000c410428b80060fc2142c003068909fe001836a84e3000c792426980062d2a130c0031de9036e00180da84b7000c7734243800633ca120c003148108b6001896a8447000c65f42218006162a10cc0031111085e00182d08427000c28040a38006028a107c003153d083600198848417000c51c41ff80062b5200cc003003107b60018b3683bf000c59641d5800652420e9c0030971070e0018b248377000c591418180062c820bdc003092905de0018b1e82cf000c589415180062c3a043c003161101c60018b0480df000c57e406d80062bea035c00315e901660018af080af000cc0b405580062ba2029c0031301011e0018ae0806b000c56e402780064f0a011c00300690086043800380063a1c0118003004205ec519402180da01ac1278023004205dc50f80571456000c0298fb703a62872010c06d00d607541278027000601b401080470c9e192466f988d319d011e02b806b00e2512c9c4859c804f015c0358071122618142ce402382a2011c325864f0046009c03880531f6e1f4c2d39539093d014e036806b00de01c4a2986ec808f008c425802700e23bca011c003008e5ec4038806d00d601bc376873f02a2008c324864b02ce3c5c2d09b60808f0544011864b02ce337c001402380a6060402b888100da008c3d98047028d014e0dd816700060164029805524c607144f541bb837605440018621163210ac55a41bb8376059c0a88057000601ac01086210c462bcc58881c3017e2b7c0e9c575144d070e0a880030c461884579816700da0164029806f0e76635cb418b15156a0fd453e8235139106ee0a8805700d601c43278623283616720c0c62502a34e240a8805700d601c4a25859d02ce197a0a8d44b02a2059e036806b311505469c48023039e008402a80530da206940a8807100ae01ac2ce81cf0302008405f81bb0b423c44a3e816707463c7a0ddc00300420154029806b017e12ea0c0c00300aa014c0c0805700d601c47a9947d271233742ce8adb0c2a07144cc418180b2014c32c86570ad233ec56d416780a601642b4800316aa2c1c0a9c60b02a5015e02b806d00d60604c4581668303015c001806d00d6016402a8653049e19642eb8aa082cf015c021800300da01ac02c805500de01c40b386570b1a19442eb8aa1144628d41d181ba82cf015c001806d00d6059c722824e82cf000c02c80532a3e33ec50f947d1541018e11393be80af018c300800300c606040b384fd28fa2a8402b418180b2014ca8f416780c6016402a837302ce074c0018aa102f5059e031805300aa3d4a031c00300da01ac0118021004e014cc9d862100c6059c411887f017e32140a387cd0bee199436c85a682cf000c72281d302ce05ee2158a1a82cf000c0e9842b1592000c0e980230302014c02a8b73085610e430881df1f2e27ac38b864b14be1d540bd40638006008c0c080211c8a069403585ff00a664ec31080570a5a3a2cdb1851f0eaa077c0b38b0d0fca018a0b3c1df0fce018e00180230302008472281a500d617fc3088053327618840f680570a5a3a2cdb1851f0eaa1d040e981df10aa26dc4bb842b157e018cb6d8ab880af000c0e9860b0046060401081a5143a2b6c0b381df03a6000c305910b0fce008403580bf0302064402c805700a62b94255950514ba0344b6781c31f9d07b600181d30c16008c010862100a664ec036806b00b2009c03888a3104602fc572910b15b612ac2fb87cd08de169c0a396e7093d077e00181d3008610ac56b41d783ba427a0c0c0031d0e06041c1800300d6102474584c48303010c001806d00d6014c02a806f00e2075c0f38463098a060437641d783a6000c20f8a1683a74f9c567800303a6104455341d3a7ce000c036806b00b2014c0e9824f1c8a547c581806b000601b4127805900a6015455085d70cae196467d41d3a7ce2b3c001805700a6077c0c881d3146608d4c9d8b0303fe07b4310862516322d543f396cf03ad07fe9f386190c2a2d543158b1883db4f9c5678003046a01ac0108053133242ac2c980d1017e2bbc533901d030202ac52841d3800639140e941dfa7ce2b3c0018423152666942138a5083af541453341d59d0e000a0e9c45132e506fe3a287728377016402a934323ba4caa0cac5b30b69060616e83690eb6550a0bdc05900a6015455f8ab515623e2c25590e703b246fa0bbc6231ec505d65fb89b682a31fdc229815082db4b9c29e92e282a30e0ca6740d78fb63e9405940638c461884558899d1569006e0a892c48007000c031806b00da093c22d89df0036283c5c780d710f621f443895391412) (q (ReplayFast.packedGroup 6 0x54e476383390a5a266c5fc828d2cf10c9e0ce86b1053e0d643a2850109c6055422285250d261acc42b89b71376257c443940b081e15cc214832706d63b1c5e487d133010dae1ac829f033a1ac428084e302aa111429286b310ae26ec4438745136e257ca05857308520f84193cc2317f630443e5832707a611e4118862906d5149614f819d0d6214042928bf92bde305a292c3e108522fecaf78c188a030a7c2808b8f0a5a05542928b5909120f7a292c501171e14b40aa82ef033a1ac41f085248a5b55149f195f88a4b2d6465c45018a020674358968907c2148419387cb085230443598c188a430bbc1f5882a8a030a7c2808429184514060ce86b12d123b1c299955b27ba4fc40aa819d0d625a2414f8c170fca1c7c1ac8619037e15d4b838bea864f1fbcdd8419d8e3e0d643d7898726aa0c9c0ce954502aa08b4271c40f053e2d6422ad931179108b6a0e845509990676193871f06b21ebc4c39355131625d42078501088a0554271819d08aa2efa0cec44502aa10e43a2815b1cb61844429822d178a260c0ce86988a030c9c38f83590f5e261c9aa840f1e5a215c3f384fb27122efc5fa90c1165113ee2668bf10f6e3002271c1d321810c9e177871f06b21ebc271898726aa2e3c2219a5f13620a34477874505aa0c9caf3883b0f4e65842a187dd084213eca1b83ff175513ee42b84891761138e4c39355171e697c3f3895f09c50a7e38f83590fbe13ec2078f2d08860a7c5c744fb8a021b04a9c84fa8a0314041778aec8a3f5a2460c450185de147c280882a8a3f0bbc3b588510ffe220422784568a030bbc3b588510ffe2204ca88456853f1c7c1ac87af130e4d54d4286110fbe262c4ae9b1b1e5a11140aa8975087214045d28cc1178a260c14f84a1177e184c9f784cc8a031c7c1ac87df1e5a10e422281550f5e261c9aa8db9350913ee27d840f178513ee1ac84fb08422eba27dc7df0e8a5a0cc64873b08722f94a0689b712be517c9c48bf2892313ec43d887110fa1484610945317161c7c6128bdf07aa2ee42808bcd2a724da46098b8f0d82122c248450190e2514cd7e8bde89f721c443d887d17be3084a298b8b06b21c7c290851f0a0213ea290c7dd21e20ffc2a6451f90f621c461287bf2a72304a280cc251842147ca9c8c130d821404b7e451f8a1e33045dc450f979a10345ef45018e8e1d243748bfc89f730946109b4b18361d0cb7e44f989b616e4beb44f19ffe3f540ec9020899b13345d684f1178113362668bd289e310345e941d59fe60752273cc09180e10945d68413340a2f02272c45502a9138e4db8b7f171e115cd2f8a99085221ec60340638fb62f4c266837d2b46669421c8063136e503c3ee8fab09c3514400c406389c22f4c2668b4917fe1c641be895f07d61fc49b4806320c62e3a270cbd3099a2d245ff87192b4610e41be8851180a43c488644d38e323f7a266c4cd180e104c5e044cd97822f4cb42840f16fd130e5e884ab17ad12fe5ef8c25184e2ff46048c210682330460d44b997be309c24484b3884a2ee2257c0a72e7e058a256c7330bf217d432a827f0f3112765618a9a892b164c4118f9b35e512464c588e6891b581422b448b86fa2cc223dc3ff174911be08793a288db1c744af82451f4e67a2205c2bd3651044e69081131a564f9c2368d2e822711bc089840b1a4e2e3c0758c3708f634c430b8c2f084e26cc64b88852d0a2964697447b9eca11be2378d31292a0472237c1131a1e34841ea87c10816349c9c4846f1a4a6d54691861328623e3cb6d89b70d6234a44bb86c136da34ac5e287fb36c65624c55446f9a42044c68783d50f82102c69393891a4a6d5430994311f1e26dc4af811d022634843e993e71a561b04d8c8e3288172e3c743846f1a5e102c69886370fa61fd4052440b881611bc9f38d2e8817044c69587df08de34bc20589b7136a25bc4ae87d3357e54e4694440b88f6044c3ef9a6f081630da23dd3891a4911be690846d88562e3a22cccc11789115e3b583590119044e5c78e871a5a044c69883d708c611b40898d3108ae118c1eb8d2f08b2208c43f8d2325f6182c5c744599a4a30dc30c944d1366221423744579a42044c2318d3107ae30dc22c8d270c2e188c22b8d2f28ba4bf44d98885022634c443f846f9a5629645c74457986e044c69884591a4e185c23183d70c46115a236cd2127ce21ec9f58d2b0e7a325c1b8937088b318d40898d3107ae1f342f7882f106e12fc2508ad31f3e2f1222bc87b25f9044e089845701d62e3a22bc625022621cc69580b902b321d40ac41138fd618dc0898d25302a1f343878836822714cc089840b9d0e2e3a02cc1a300b10a5e14b8ffc87e72f1421f8bd687e31f4ca0d884b0b56512c489864f1dee3eda1d1c3f704de31041d143df934e2f6c2068bc887bb2c9c42b8c1687af09bc7af83a287974e8c84981e6878b06249d1997b02125eccd5143bd909651121ddcd8321350ee61d780b2875b1dac6a8835720850e8e13794ed18cd0e8616f8385341a0c3a1cdc3e704fa02ca18ac0a906290e4e2208f3c86e721ecb98436b8be2197a1aedae90cc90d2622c95a280ef1d542cc8076868b0584cf942c59cbe0b14dc943418e361ef4d5484ab12ea20b44c5847133410ce6b448b8e866b136c26f931c843f1c34383810d1e8505560aa833516dd) (ReplayFast.packedGroup 6 0x1f7c3b5812d053e08b438e80a90fb61224660839b06f6018ca0e94471fbe302c39c828332d102a614f826b0fbe1dac27b8747045a1c7418a854d175a088ca0e9447037e26dc5d8834d1266257c3fd8a87048a2ebc38087570fae02a47a24315853e09ac3ef83dd0ed613dc3a3822d0e3a10642a682232862057c0df89b7069a24cc4af8ed30d760b9cc118141178a1ce43fd8f4508da02a43ab42e792fe4da40aa80ff171d09ae096805d07ba1dac5ef84b9084a12fc5dc41518c321854604412d8fe204b402e8bdf07ba309c1ff84b2825b142c0a885f7025905461ee829f045a088c0a88c07283a511c4db8c1912be1fb41228761171e59145ee4223853e184430986190c0613340cf815482a30a7c11687f102a213347df8bad084a2f4a0a8c5f70f9a50744db895f1da61ac44198f410f6606141cc90be825b1fbc09694970c7207b4257412da2021fbc3d987cd2146394c173812d20ad02de79f956c80bb02dc88b862500ba19ac43a8222816f18941ee829f045a09ac05b8c230fc20c5425084ab180e17b4d0340b782a2073c116829f07ba09ac349832117b602dc9fa8c04816f185405b9a1086431a4c428871d0d761f8418a99e9094212ac4c5895d0712177c1908429340e139c5bf4321a7ea2f4a0a8c22d053e0f7413586930ed605541908bdb0fc20c542618bd30fea17b42a681512e410c860aa822d053e0f7413599c7171e59144c589750642308cd549b13180d0c8638e86692c8a261c3a989351312262c4ae897506ae055442884f70e8e20e4548842526b20c9435d87e10f7a323cd549a092dfa0e24252832102f215242f2861d11c6252a192cbc9170e0d244d343158e3a1aec647896733d109ae135970d062a149c0aa43158726073c5eb80b70c2a4fd4600426b88aa0e4c1358c1908262f5a135c31909ee1c743f9875d2d3610e418a834d06ae04c45ee8bdb083209ac5d38bd52b5e2a3414184870d6267a44c489310a3202a4186431585b220f427b87470e3a517c4c4898712624d644778667064a3a9c88e8cb9051a1ce4ad782830d5e121c2408a3f0a320c4418a4455978a1fcc08e81ed0c010f8632e866104136ba410443dda92a0d2e547834b184a514c1ee43df864e2e1a1eecb87064e2f6a1a5c29f045a0d2c41d95390fa6387c1ee832702ee2ab46f243dd89ee1d1c38e8bd516f21efc360897d05e62d0a1a5c49130390cf616b8bcc85cf6ac42d3429f85ce2fec14f949517f90a7e1738bfb053e2fe419e8bd0853f0f745fe829f07ba0b9c5fd8bd117fa5a141a58baa87bb0b9c5fd8bd107ba114cc978b7d10a24da4248845687bb0b9c5fd8bd1177e10345d5840f21dd0e4ece38b8e85cf2f441738bf908522df438e839317fa104cc928bbe87271d146b6832702ee109420986c116fa26dc5d58bbf17e60b84dbe43738c0200d430142e797a210944a88baa845b15d41168bfd0c4a0dcc2ba822d17fa0b9c2858efd168e104c5df43738aea08b45fe82e70a163bf4212842908262eac5be8bbf0fb6568c71e860286d715343fa83fe845b08b4173c57517f60b9c5fc886f17fa142c2ba8bfb05ce2fe477e833d90f60c9c4268b7c85cf15d45fd82e717560cf45e8834b8fbe0c9c0bb8b7d136a2574d8d86c117e61f4470f433d8aea142c5fe8efd1e1e2eac2108b7c85cf15d45fd850b05ce12445fe9ab516fa3bf4a19845685cf15d45fd850b05cd0a7e5be829f17a10b9eb428b7d053e3bf2116c5751df610945d58cc112a22fd42758bf8832f074c0ad863d0a0665049c34177864e1d141738b8f02ee0d2c21c8445087e05540cb80e5045a2ddc19e82dd356625d41a6898b20aa67dc38b93fe845b0b9c5c7817706961114272419785ce2e3c0bb834b088a0554116843f08722efc6dc819686971d1442b940d0fce133427d8c01045a2ca20bbc2e7171e05dc212841326d212245d24177864e05dc222843f02aa2d6419ccbcb28a62dda0bbc2e7171e0ce4aa2815502c205dc22d9689068a3e8c1bd8e83131d0ce642b82e7171e0ce45fd944f18310ce659388570b620b9c4fb87c9091266049ba8339177d0b9e173937506d610341a5848917550d2e22182e706962c9caa28155091264c41ef436b86960b9c9ba8443177e55141b5815486970b9c9ba84430e8a2d640aa90dd2a8a12245c68bab084a2fea173da5f0fce110c5938327180a2dfc0318373175a1094603419787061d14af39b3f10aa2e3c21c8445032e0b9c5948d052c0905dec9883dc81bf1d84152934f068a0d2c25e80df02ed0dae5938454867b0c9c3a28851099a1f9ca0e940d10aa697c21c843f0f3618445c78b77177e056c16e850335d60fca19cc40d17550c9e2148084833b17dc3e74085810a05544bf819d053e0bbc22b840f179221ec5e5419d833a1ac414f9689081e2f245e5887b271e5d6a042c327067202142148c06810b11143a29b8b085226dc4788339088a073c193819d0d620a7c1778c23081e14845e5833d010a1f3c415408585de0214c0d848c867b0e0c3f883cd0f3e0a342278971171d0ce619c8a4506d50ce61b582ef067221ec22b4339881e0dac210833906f6067419e93692eb50cf63e4833c867306743588baf0d662ec43f68339088a1d141938bad371626dc38f835905aa14b41c9875f17550dae14f83271532067460286170d62))) (q (ReplayFast.packedGroup 6 0x18945c5938916fa1d3cb838b7f2db6290c308891309fa03545bb81a3032a2e1c28087ed1706268c55141958e326a144ec86c12c5a26dc24385df12be633c3b7807b0ae662b206ac01f289618945c5970716fe1f9cd3c815527122df4b6d8a4307ee29ec1f889b712ee6cf471c80b599822e0a00fc0850a5e126424987310ed65b6ca25891309fa142c9c4859334f25c1cd1993e704365624cbb815531e662c4c59858100fa01ec24a98130c961c4410a87db025e16ac0958ef70482425c0518b8f20921dd405a80cf003e03546ef83b32e21007e1a7801f1f4a0f046cb40d5911a223c48a89410c1a161498d932f01c6471a067d3c505be3aac7c440b593ba10a45054085ae1e6bc4b6d944b0c22021406a80b517be2f645ea80cf17b502d600580b5085e307a06ad70734f24e24b6d89130bee3ddc65c83330a02028c3f6840508722f7c5ec8bd517ae2f4c2619a1a810b10a46138085183d033e3ef8323350902d6d78944b0c22002c236842f0e8a308cb6d9a8518222a5c4db40178fb656d43ed80170622050c2d540178e7e0c3c189827d0176070a005d38900162edc2758bb9016a2ecc5d38085002d02d600593e7176d005ea298b748017002c5d6970700162eb431085ed095d002e5d584eb1772184c005801710466d8cd198913289669e4b6d89a70926025c5d7943109fe000c4db87b912ee13ea00bc4eb17722eac3a78ba90e4e184c00584f7002e269ca0e89b3110a1ef4aa589b7127225bc05a88eb008e25fc0d1873305c20554bf28263019e0dcc01a8049206a1d545c795d91761033e0aa8bab175213dc2758bb901aa28a45c78baf01fe143433f40938ae6151c2509a74802f13ac5dc8bab283a26dc4bb893909ee184c2d8874f1076274443f87cd0bee1f142e185a70b56189c5d88845090e5cfc0aa8aa3288e12accf59401032a11fc2bb86b11dbe152c8e182b104aa033c00b400b97562ecc02e82ab134e13ac5dc8ba92e0e2eb4a0e89b3110a1ef4d4989b712be184c38d874f34f25b6c3068155175e256427c86fb13b2346c52385e30bc215e4049800a855713ac5dc8bb3175601745d49707175a50744db897712de1c6c48987cd2db60aac2fb85a7175e1ecc2439b3d0cf204acab68d5b1761140e3f68501ad8a0ccc7a044eb8a022ecc43b84ea8a034e24312805d0a0113ae428804317666e5402e8ba909d62e94a0d911c8a03512c5d444ff92261f5c5d7861135e22ee4a1889b712ee1844a1889b512ba26dc4b787df0e621eec3d684fd09fe177c2cf8807029a14a43588bb1307a62aa27fc7d3176e1cc427e84ff0eaa412405180b489ff1f4c5db87210a661eec3d68bb11d6a6db435a8bad0cf2176c243973f0b5113ee3fe87fb175a6db45d842ab89fa1f0c3de8baf134e0aac2fe956089f311145d344eb90d22ee2273c35734c113961fa948105920c3a271d24b230a16ec92344bf97da017460f44bd86560dc20d6c84d097a08c42859ac3035a658c27f81a6835b12f41188f0d097a08c40d6884b0cc906b625e850b04626b0c42586610c464f9c5cf9ae92761011611886bd035a011225ecb9f097a2e7c2859ac3097e4ec4ace807b0fa6211c397938920da2b8c33244bf8a162e7ccb19a2b173e49ec25edac3077b6c1c1de44b9b586051c0188ef2896701fc03e8117022a3f5a09dc371000e04c65c78131027604b2073c3ab01cd12963ed8fa510d903b607687591e850096012886c89375254090448da1c632e2240c4d5210111b64d68fb288af21443cd4455845a51fa19dc56506750b3e3eb82ce8643046419040df88b6037a0a6c7bf0299016601a805887af21441eb40b5907e02d210ac2ef105500fe10a803e866b3a1c34a42df89a20cd214bc2df052d06ee18881ba87bb0acc5854393822224ba1a4c74b1b450cee085855e84272b047e841d383a6084a167c49b05521a22129d16107224baa105dae71849015610580550cb905ce81d8fcd03e23fc203cc07902e5081e0d5918e814f17b405341af8ab20cec10f854e82e705cc0d784c483d3197c2f68aa0835f060c0848d8a82e7094c0b981b51fc905ce12981af0c3e081c7fc8ef90cb237140b986530cb62e6c62281e909f1081e08482071bad094e88d81c72011040e03e8e7881f30c6418e8a6f20f901ae163919705de0b048ce82cd235a0e3c16791d7010201f404b806b22263b6c0b880f9238e0b348d682c7232e0e3c167808100fa623434686771aee2ebc2398e87049e463a07cc4dd151603e4081907d231e0804be7406b812e46748cb812b028e597cb68993d2d6201ac12084812375053e1578253071e053c4bd4325b3761fc46e543218efe424428e886a862b055463e860b2896442a173c10f1cc90a7e3ed85a684e34e245e8426b8ed62b8a012c4ed0166009416586870fe25e02116c1cb3531028697e91071e06028407742238fb61a2413d8218825b04c45ec40a984e20b7439f8eb3061e02ec13e802080bb0f7402e812d053e1d1c116871d0152309c6118bdd02ee26dc4af876f2c8a2e3c35886bb0a3d02a609680a90446269c122c42517b5088e13580a9025a0a7c1168489180a511c6608c16815309ac14f84f7045a02a411182e71319088e24480a904d60f7414f822d044633041224223853e088ca18424589ee26dc4af8ed30d760b9c82f40a984d6) (q (ReplayFast.packedGroup 6 0x39c8ce91d709ba013a008c0f9008e100c0d18011231e03f41458ff931e604441858ca506560134035c11100d60dd2026ca0d232e00f4c7980e1022241f4026876b0a0a0c843bc8755238e2cac8eb85a127ba0adc8e78f91237d03f683e80470022463c07a80f9009a25fc0aa8f530bfe06640b8897f02aa011c07e82ef0022463c07a840307ee46b40dd838d14f210d450689091ff22274b1d41bb80164ec41c7808100f6465c184832b06ea2e3c28280d117a106660238011231e63cc7fc817116f20bf48cb82c712da46b479185ff31e63fe401c8403089e0dbc1b899b702321de49d891c723ae0e3420541718022463c23991ad01fb25b406b93a881f3011c8d180fd01f2081c0b88203002211d48c74171a34605c483e40fda34641f407e817181f205c410640fda346011c008918f08ea514c200843912fe649484780f902aa2f745ef8bdb01fa19047cb8727179d03e68d1897f008e0a2c7fc80f9231e11d40098e3f20fa068c0d081992cbe01ec9d88fbf0fb606ec7d28f228377463c23a83b3037646b20ccc2ef1c7e468c23a80470806068c0d0873f061e25b48d68f23033206ee177838d03b600620ccce3f008e25b4791847501ee06640dd40f980c203e48894289808e25fc7bf8ff905120a2e0e381c1222600448c74289808e468c145897f1efe3fe417d840316f23accd3689f905110a2e23a8471231e54c48d6428997b218045e7862300b9042e02381a3034225fc8d997110046650408591a308ce022c7de8ff905f62de4004d5a32e2200244528f6a811746cc8d1846712fe055402381a307ee41f45b98065040e022a085c97f02aa011c0858b7300c204549d1820c8217011c4bf810b26d255da106d1ad222629c41c8800a840f0bec7fc8047003e658a009c0472346080c17d8ff932c6660c8e398b100fa01fcc59918f05ee465c83e804d1c7e10cc4b68f232e1e5b6c14393c105d6467418e8d41159642f415080130de6475a101c047034625fc1fb91a320fa022c8c7820316f208cc6164203a0fa468c1fb80470346022c8c7820316f238fc4b693a9232e0e347df83b323662dcc1ee408b81ee0184b3191131ff2071c04589cd015a467444f890b086a0e341ca9735232d080e02381a3235a080c0309663222629c47fc8391038e002a101d18f16f246b4023897f20fa468c71f81c11ff262c4cb1807d00f64ec4b6d8333071a5b446cc82872e22076e1e093af233a240447c8360837725b48d693b12b3a020c04091cf2ac20a241d48251233a0a4418e86930dce1ffc40286f523ad06664b691ad05720e349d8959d0102558414483a904a2467418e98eb06c103f639f80fd326e463c83e91a302aa076c0aa82e10e7e463c23a844f171e0c74068919d17a23c0436e40fd8e7e463c07e8e3f040e06948bb40fd8e7e463c0aa81db0d7a0694889816f01fa06641d791ac834b04ac77b8aae8333468c23a907d05de4674156831d1d3905c622783af171e0c748ce40fd826e0f4c1c8800b14e24efcce18381037503e68d1907d01ee013401d810f2aea61dc8d68171072211c415c8e79364e132c10691cf09b6135c8e385232375019617791a320fa03dc030911323660c7c233806508de46b40b8839105720d6cbe388f680cb41f48d191b3063e3fe43ab81c72bba2e3a030c18302566c1c00880f900ca568c0cc81a532f602748d1830d00c225b48d640658022060c14591a300ca6e94008828b234603e47fc82fb2366119cd8387db20fa0c7c64c86a532a2213c65c4061802246cc83e831f01f23fe417d846701fa0ae41ad88f300c253248e38a750ca207d48ea4065802203e47fc82fb2366119c07e9b07071a073c100907d00ca0c7c10191968517060ccbd820535c22a9465c40f385de3fe407991a3061a0c7c233820392da29d48d688ab05726bfa0ccdb070022568c177820120fa08148ea81cf01f23fe40cc91c70a7e355427941998cb6476207ccc3530ee0814a254011802202c632991d880233cd4058820303263fe40c1997b234603e400883af233902c6101812b165e4da40c1820332f6468c0c98ff905f62e3c53780b1235a25b41868c9908564764653865335c1064e0c1997b360e62ccc3b82e70c9a005a058c183040665ec8d18471057241f407b82fb06b6018432291c6802346b4238804d235a00e483e80f301f2467418f91b30022471c15c9b070fb60bec03083630eda475c05980250782064c2d34011b60e0e340c18657022e00447ee91ce80c323d4a6188fb007241f402680b100c246ec2d091ce81ab194c0cc805b80b61eca026c04d1ddd016e43f8823030a0354332859b0b3201b4164832f00b5035614587cd01aa350c2c340d590fe208c40c80d485171f340c2887f022a0a2a13ec87f04fa0a3c896427d84fa44c42fb859b0b320a6c3d9428fa26209f42fb87cd10fe04540c4828b8fe20a3a13ed1310bee1f3413e828b103216ac6e683991e810a2e89885f710fe208c06ac0d50f3909f689885f710fe208c33280d58b36166406a805a84ab49cc93080e3232503563e6872d2a7e5fe4013968e80b70a2c3e685ab030a3eec02d8f070029007ea2584fd12261844b6d801f148618949c4970717162df45bf80d5170a208c2c99a3327ce2e1cc798b890f7e50c44f889b712de25dc5349b6d0eaa2e0a06ac01f2896) (ReplayFast.packedGroup 6 0x1bc07284570ce20fac1268b8f03665a140ed81bd087e2f245e58bc303922f1ccf28ec71ad906f65ed8bdd0f7a06f20edca8d042e56ba0decbdb0ce22e3c22b843907a62f540e499e536e206f41f941c98ce22e3c16e843906d26abccbc828d34a20fca0d9c0e5197201bc07281b307a606b41f5845703922eec16b8bdb0ce22e3c21c8cc107e608040ed8bd484031f6c39a884e837b1d2c3ef8f8f2dfe202430884a1133e25dc34c828d287215bc0de41db8e9619a43ef883b0f7e1c9435a9a5129f63e3cb7f828d133e184425089650ade15045e841c9836610fc1938bc727ce32e20d9cb79087e2dda072c1ad0872654403781c9171d01be5ef81ad06f610e40378b8f087611045e681552b466a345c583512e22101c0728cc1330903965c7843914de08146dc904f218901be0c481ad07ce01bc5ef8439036610f40aa820101ca076c61093e70dd5039631880e528b215a411783b50ab908065ef81b3087a05540c481ad07ce01bc21c820133ee2f7c0ed8c2126e62e2c9f38429184d076e02e8bef0dd612443ea41b3835a10e4ca841ad835a4da40d9406f80da08840378c2100ba2fba0d9c1ad171e06cc0e4c97f20a506ce5c781ad17be11044bf8154835b06b42248b8e835b002c28781ad03662eec0e3d81d223906f626184cc835b06cc5dd845708720624b5386590ca6196cb4481ad07e62f640de887b223906f6a408bdb34f612c435d8bd1154613320d9c457001610e40c4843f032e5a9c32d81ad178e10941938338835b21fc3ad83f529020b0c1a141978282002c0cb8bc70f8e04d20cbc141084a065c02e8bcb2a0e2ef2048c1eb01210656ae287ed2971056685181a682a73a1c0d6941b18d1037e06f8345269e0b9417483871601022e13f995a80d701ac0a9808b18c2445c312815882a701ac045836b032a022c630806b0c7602e43129af132821804382815335d240b409581670366169c571976700fa4ec40f6827b0fe665a20d9c06b0116318405c9af10c4a65040a9902d0c766ba4c66819482a7318c035949518ca1ef40458c610c763164d788c570aea1894ca080b9032a1d1c32f8f3502a61f6c3eb8c43360e317475f8f5516860e548aa41538b4e56240a98154832b01ac0b1c6250c05022e035862528ca01ae03585f70f66022c0ca85ac8117058c0ca8c65271231646308c6702aa428cd7b8c5b0c2650744db89390862310c7df87ed18be12ac551868f0d62120caa48c5680d7058c630819518ca1c6c6338c630fbe05542d6808b1b220df40d99b3700d506565478195037a0fc462b41bda71231640b18c610aea319c6318745038d06569c48c5918ce058c6308745037a318c0ca8c570aea071e425906d090e219c3cb419598ce058c63087452896244c27e96db0c22068c0ca8c5c837b06f4c6b8c56837b055443d81ac82c7058c9f38c6482c7319c13e8c630fbe1ef40b18c57289618449c48c59286226dc4da896f12ee2574ac78c5d0e425c1cdb19a3318b6121cac49b6d0cf2317c358875535366c1482482a506063a3cd264163a712142c13e8c630f7a319c62c80a718b626bc3058154814f17b431097093282029c0b18a1505a2197a0d9ce890669016e43f805b1069066629f853b21a9015ed768e30806300c40cc8e871ac6040c02b869a82d738943058dec81eb35bc713403980723be40db81b31fd500e688f900d03923be2018c1991d0e358c0de83351d0e358c0cc814700625cfcd83824f022e0424078810300ae03d4cbd81c70ba6001c74c917d23f64264806816b057207c401c92170c9a484c907851309b6038c6b4998b3132480a0e3c1c703ca5cfc4f381b71fa9071eb9f91d9036e3ffa0dec84b097106ee0fa81f320f9066632986031d0e194c0b8db070cb2358c0b7d941289656da085c26f0746315207ec7011f2903d607e80f50c0503f6743810307ea0c9432687b281f34be40f890d881eb3a1c08183f51ac6015ccbd80f50756423a07acd4d0f9a3a1c3f881031f561054186992f155e3d64d3340f3ae223daa073c391072a4a22066c0cd037a42a4911831d245d03368a0913b063a4182058c2e71639022e19a815480d7319c62e8c61221a318a032cec72eee3072030cd5d1ea50136c9384711d85004ecd58e9720b6077467b4011ae223d62004c047002200241f68288801325fc008804700124e24aaa4009a36625fc0088f7f1ff2011c8d1800905f6004c88981c7070625fc0aa840526ce56945c7863b089a2e2a009c04712fe00447bf8ff900c2463c0e0810a8023011c0d181a112fe41f400891b32e22008c02691a30116119c00980652b5a568c8c78b730f621ed471f80f3217e2e74ada969c809b011c0d181a100225c44011897f009a01848c78b7302aa07047fc98f30222597c1c595ac809b004402381a303425c440119941021638fc058918e8023011c0d0897f01f20044889804d31e63fe40e38155041a53a47a9806b33261e248ec406b8bfe297c07384bc809b03e4008804712fe01348c7997b022a0624106828b1ff20c2c65280e10656039c035404d81f200448898047080241f44bf82311c7e03d40b781551ea617fc0668309212a0cac02680e78efa4762066d113232e0e9c1ca800a809b0834166897f02aa0bbc023806b171e0dd4b038ff9019a046405691c71136444c01d84a5075e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e747b380d3030e040403e85a11cbe5cb40768ec534da0492076c37d005200fc3ce8f6701a6061c0808f6f023618041be80291cbe102404b82270b421e747b787db1e6e64ecdb180ed10c204c4399959e820300840ff904c81db1a7c42240d3805200fc72f84a527a500fe076803f01a6061c1be81bd00521f6c33185a102024f4c086802b0f0a1a242fa81090041043601f80d306fa1f6c014866301da04340de810127a65cb47d296d104ee1684b93812599be14ac6818bed1f062f3a086c12b0046141c1be8029037a04049e987db0b42061c3bc868902122ccc2424109837a0db414380d682030df43ed8f370e260bb4175901f1caa01fc09887b90d3e4e2426340ed81a600fc1be81bd0052101ccd2840929c2407c08884c5044e198c2e3904518e2510c0aa40d38052199201fc37d074e00a43ed84a527a63954c41830080530df4014804d01da034c3bf878b007e1024024866081a703b4069804d032e39f2076c97f01d9034e4bf804d09120df403580d301da4da40808a051e160ec4ca68a7082030434abb821f081103b608b93a30c8a29c2069c4891eca0df4a28804d0ae616342cd85930ca202fc66f8bd1179e2f7c5e9944702110136327865b0f0e1e343c98f65091205a4014838d032e29c4a1f994d01da040471a804d0392080c23a8ddf1dba4f1c91e91831e5e4274799924309be16e407b8a2118f631fcaae888f100620040068127024a229c3d59b8901a5080e014816909121e4c3c6865b032e50fc538994d071a3d943c380ed020238d402681c9233e4a942dc8b35062a4a9a0e4c47108e648b48c08dcf2d2d0406035992717261b8476188051c4e2b1c5628e071cae185c08081c881db5444086908901d9065e2cd8599032d072607b90aa80db04ac31782c9277d00fe1be8119037a407a014c37d00524efc0c683a7059201b2014c18700da0df40c381c90fb600fc383871305da0bac014813182861684121402989de172c2c68655005100fe098936906fa102478e93d3007e195c03e8187039213bc0cb86490caa39f4785806a83b70b0c15f96d0839306f4107413188a204c20dec2cd143106b69b4813a832f0f9c1f4802083131b047ab40e59efe31c2029c05301ca06243ff885107a601bc0cb83f5309a0b24a048bd5148e4f9c5ec4197832e6b0c029419780a6039442883d300de21f45ec8a47026b54e45ea4131833e570a084ccc117ad014e3ff80e517ba014c0de885101ca2f7402983830f7a1f7c1e9806f26d22e3cd2c89b512ba202435889b711e21d4440581890462042422883af02aa65ec9d1811702622f44b678191334a2de4afb8bd920161022098d67917ae53ecd008bd517b21cb4cdf41098fb60e0c2ef95a3351a2de49e99711080e0bb4c5985ab073a050c25380230ca66502029c85100de03940c487df07a62eec0298b8f026a2c9c42c8857281a04c45ec861117ae1d3c14e8bd1004201b40848b44826b1ef44da895d0832202420e800b0d622de4b448a8d17ae53ec5ea405390a201bc02980e517761ef40c487df07a6696420e89b516f2257420c880900161ac41f38a8d17aa291cb178bd917ae01b4cf6405381ca2eec0c487df0ffe0f4c1a6811529020b340298b8f06de0dd43a89a5903b626dc4da8bd511e22574b178f8d280a2f5c358828d34a9014e07281890ffe52041bd8053022a65ec5dd87bd0fbe0f4c22d8131136a2574caa841d17ae2de4a7d81db17a904c6593885717b22f5c36d968881cb062411887ff10a20f4c0d6806f02620d3408a948108f2243c9aa8857026a07240724135ad0a33045c1840f178904c609a885100de06b41e99539026221f4101840d081e002c3ed9685040a38ca098c131026a214403781ad0ffe0f4c103800b337610340cb4207aa721f6cb4288490e5e080c20790bb040b291c5c242039786291c5e34131826a214403781ad031208c43ef87ff07a62e3cd2f89bb110e11e4098887d058a1cbc246968509c904c65c7835702622f1cb428201881a002a09ac1ad031204d4072800b1972076c141810f061907260ed8cb883670ecc1ff41ad90a201bc0d682310fbe1ffc1e99369171e697c4dd888708f20d441ab81b3037b25fccdd41b3869a06cc0989685183d06ce59a8b892b460b84cd2957534d906b642881b300de06b20d9c7bd085210940058b4906fa2144037818904621f7c1e9936907ce2e3cd469a5f136a26ec4ae8887101211e4358813100da40bc805872d27ee102438a815503221d64b678b7c835b0f4c118842500161f6c21487bd03121f7c9b48b8f34be26d44dd895d110e202423c86b1035a3e94ad141ad869a0f9c9b483d3148604c4b17806d1706402cb2193d281cb04d400588510ffe0dec0728cb8826b103409a40e580de06241e983e72d0a04f43ef80e532f64e8c0d681171822291cb178c1f18321ccc3aa83c50f322e3c358907134bd06b60c483d300de0f9cb4280e532f61f7c2098ea7148e1c84b178bc7178a01b43998755078a1e645c786b114c2697a072c23104961f7c0728bcb1822291c60f962f18321fec25b87550db612d482c86a9099a5a245fd834d051a2e3c30993e081cb104c7538a470e422f1c0728479069a41645e28a6510ad03963ef8911121e2574598935529f61ac4d2c940d178a2e3c0ad834880df06241e981ad06f6) (q (ReplayFast.packedGroup 6 0x330c08f8ca334be26d40918cb12d0663241be87010e2e2cc4358812d19fd048e3ef8037010a03ac43e80ff023e328cd2f89b512ba330ca9c9b1b19fe1fec3e98f86823f4da466140ff90fa03ac117803681d754e4042803701d610fca298a49148503aea299539010a1f7c41d803714862d84ca786c101d603fc3ed9915109e1c041bd90df1fbe2cc40898cbb350a262c660845b0c222a1c5e28123197903fe0758e87006e54e40428a43329e3d6c07f9539010a290c3df87450fbe00dc65583d508ce062207fd539010a290c524803681d700dca9c80851486653c0758445149103ae6149369185502160758085006e21f407f8427178d03fe042803710fa08ba075c085006e21f443d80eb26d203fc08f84211a31047e07f87df08861084d2f87510cda26dc4da896f11e225745da8d950ff60a345428a89070654e46c787bf0e4a047c35899dd0cf219ec7c688070262099c13283db09ae0f241498451112a311c064888a823f1fec35496790e1a36249fb95f9188d03fe1c183f705de1f7ca9c968331921c0438b843901fe047c53086b1025a109c60a412d8ff61aa4d9a83b8823f055cb0040ff85de354c739866d0ff60a34d9a86af0d526574b6840eb810a1f7c01b887d10f61a4c3a580eb2a725a0cc648717087250344da8427181a019424540eb81d63a1c2108bb281d754e43a587df01fe03ac222940d136a2574d8d8427176503fe2109aee81d7320caeb8c46810b00dc2138326806f0a3c144803704ee03ac035822103a66a144db81bf090e0a3c1448277023e03ac0358085006e25bc4bb895f26ba04d40968d772712125c6b9857509ee6aa407f8d793256344209ad3891be656242ba84f7222203fc35d8d37269e380a096c037051e25dc243896f26ba04b420b9539271204d2147c289006e09dc3a2811f0e3a04b4075806b10f6381c3f3861710aa26dc499884b28a64e248368cd71bf6121c055857529b10a26042887d0a9909de9c4822110f6389c08f80371bfe15d43a395391c2a219c24381bf909641b208fc12d010a088408f8d8128a610b466d411f81d601ac110811f0c3206fcb8381d3a712436a0dfd3891bc5047e042887d0a9a021401b887b023e35d47038be3350a514c4db8ccf12de4194b6d8e00823f4e2401b87450fce21544db896f010a21ec08f89a71bda1ceca2999df19ae121c9b296db1c21047e01b87450fce21544db897701d601ac04281bf1ae235cc39d94533552677c6568d792b12047c9a78d10837f00dc3a287e710aa26dc4bb812d082e06fc6d28de30fa66aa47c387fb1bd106fe01b87450fce21544db89770e76514ccef848713b25b6c09acdab1bea1f4cd548f870ff63832096c03704424e241a58bcf28a6007a075c085006e088443d8e87225225fc313849117b62eec1bc80eb0696512c5e740eb8c4e077c017897f33b618140e98191171e3f04d3f4085806e21f4110887b2d0a021486f80eb037e189c0ef802f17b62eec36683a5171e04b421d96df026906fe04290df1aa903ae0429b13010a437c0758490810b0dec1109685006e21f443d80851c4e336c38f81bf2a724da4b788e151062239c4c58b3121161f8c70541bf810a08842448e0b2d0a336c6da82d7107a01ac01b938919820fc46ff90db1c3a24dc6f84085ad0a02140df84891b52333c20d84cc837f00dcb42887d10f66324b41953926d210e43808717106206fc2448e06837f0dec3ef8b27136e3f7c4af8e0114861ff447383532085021601b874500d60decb42887d10f61f9c30b8855136e23c44af808531925a0ca9c936908721c0438b8831037e3f7c52195f712e2239c6fa828d0d6259e482141bf8fce1d1430b8855136e23c466b8b652bee0b540df98cb1bf615cc0639738810b09dcb428289010a106c1f88cca810b5a1443e8b79010a2f3a144c27707e2369213bc7e7006e1d14035861710aa26dc4bb85b110f609dc6d88cc127123e9c75e4277806e01acb42887b04ee0a24145d38900b90a263f387450c2e21544db8977083633049c48cd33552333213bccd708362f6a01bc87d17b221f401b8daf04ee105c6bd427790fa00dc6d796850836335201bc87d006e35ec5ec842d28a6335201bc383044221f4711887b183a1f7cc6496832a724da421c87171c1e34f45308cc12085006e00d8dd3006d09d6110888082a7054c0bacc9128a6055403584271861054e3b5815302ea20fc440415382a6269cd618c9104df01ac215815482a709bc0a9815484df3244218815482eb0884312876b2896089c9c483e0823f11340ba811e849b07140fc40058a460012125cd6302061bda099c3850266059a121c62132824dd4ae585d731a6197207bc0f706bd08be1178411040108be11087ff11025a14208840f170908aec6893be844f17b405c42218fee072443883ff0241085ed8a8216843f6c540e482178fee189405287db09350836ce58112840f12242a64205884a11ea101c3d308e611920e4c7f708a6149c31281c883ff1194234923683936c9405241b5acc6586c01595bb3185065e3ad879931ea40dc07e41698ed66422098c8273099049e11591c91ed207641f690f2824b0dfc13a410da5164a34402928e821304248fe81b5207104260e681b9200903b63e68d7d0fe23ebc41940d38eea1e0438a403f805219941be8029007e) (ReplayFast.packedGroup 6 0x9d45ef835327122ff40a697072db6244ca25801f0e626d8cd3c84fd0436421cac4815506822e3c0688413179a3fcc3aa8189372e43aa0a6cbef271209d40a680a7181105365ef8353029a33040d7414da71216c4257815502a22ff413a8c2517be0d4c60d8189067a267c2148b8b080e109424e8733325e011c0058c1303aa1294a7d814d06821df43ab819308e211cc63c433d8e9a13dc1a98727184a20e449c897733d6152cdb69401018e0344609828d171e1274a82833d171512be4bf8406894f2f7c2128352893b0d4c5ef81af1692101a100ca8d04010d061a083530f021dd4203842503aa002a1a0c2750ffe06761a98bdf033a06be212800a833b30940ce88111f7e101a0cec19d184904be3ad8733206a0da47588c9b0a0e14240d7812e85cb12bc08989511b7d044e1728da50226370c24e8c4f095e12245f1945d06f60d046dd8a6508b10d066d282e5095e12245f1842919760d046de84a7151912be59f82e4894f1ac43698bc50226370c55193891b6d0d061a082e512a22cfa1a0c341093a313a1a0c2e5094e2f8c2448340894f044c6e182e51b7e1f7c9c48db734de26dc4bb9aa9178a33041a0cd6b08622ef2113c755337a540435595890029044e6d281131b7e089c5f182e50442010c6de87f729e6129c6db875d06822f12253c2212dd9044e3f58221022654646de4227893a18ac1138dbc893b3a1c5de41138ed6445c31289490cc2044c6d28357000e0454b4a42278442089c7f1449ba20a568a24ac6030c0207b4d8343f1a38e2af48dd41a79a66073471d41078072069c087810683e3428c01c408d87e202320ebc1f103ad12467fd81ef1fa512369c497fb31fa181a245c4750775120e22d8385084a2eea23fc1cf21462dca0e9c1d3085610441ca41df86fa1382060c77d0f120302098c62703bd02de1f580b6806f00dc098446f806e2b620b5c03702d511b601b954088cb00dc25f411d806e047222dc0372239048601b8120842b00dc10a413d806e04f219ac0370669115e01b846c88a700dc24e4451806e38da224c0371e09110e01b85ac888300dc753443d806e264a21ac0370d2d10b601b8eb8884300dc7a64415806e39da205c0370d85101e01b86ea87fb00dca9943f3806e6b4a1f8c0372aa10fb601b8a3087d300dc51743e7806e282a13ac03704e90f8601b8e1287bf00dc56543dd806e298a1edc03719b10f5e01b8dee87ab00dc6af43c9806e35021e2c0371a390ef601b8c7c877300dc6a743b5806e2c5a1d7c0371b910eae01b8c72875300dc61f43a7806e308a1d2c0371c8d0e8e01b8e60873300dc7374395806e37421c5c03717110e1e01b8c06870b00dc5e54381806e2f721bfc03718310de601b8bfa86df00dc5f6436b806e307a1b0c0371b390d7601b8e2486b700dc70d4359806e324a1a9c037184d0d4601b8c52869f00dc645434b806e35921a4c0371d250d1e01b8db2868b00dc72c4343806e37f219fc03719190ce601b8e68866f00dc7354333806e3972197c0371ac10c9601b8e28864700dc7314321806e3a4218fc0371c410c5601b8d0c862300dc6ec4309806e3a12181c03718910c0601b8cb485ef00dc72142ed806e351a174c03718d50b9e01b8d8485cb00dc6e042d7806e3902168c03719c90b3601b8ca6858700dc67a42bf806e33ba15ec03718650ade01b8d00856300dc68342ad806e321a155c037182102de40a881f105202dc2d542a589ba137c7ce41518e0605445fe42a1aca20cdc3ab41af835e401a14ec3b1329a21b214dc38534190a5e1c2829684bb65043ed825b07fa09ec12e42938c020d1cab540e781ce3c82107c661041e198a148c2bd056242d2147c07b010217e40e140999cbe0264daf41b7a2d206dc7f74289818e2d0477f4277806e352c2188d1484cf42140db8fca80f301e435e426589121534117d7072712029a101c20320560bdc811420385fa0bec94241ff806e32e20e9c0371b52107c70441bf803e2dea0d7c1af067d066610181fe832b43ec189418997fa306c2558c08830f05542208b8e82af414c5ef410b87ae042a09ad2490332435c2a292ec82671f6cad18e3d334904c66ea93691aad023e047997e825b60dc82386f4824706140ca8a6a823f1d14768876e80ab198c32e8f6f2096062c02a40ff830e0d72042c05d0109025602e8bce806f00dcc0e408597de2f3c1938b7a806f088443e8037010a03fc04a811f045e376a08fc221010a00dc04a8123023e514c664840d196d047e0428491024604b404a82212d0a047c1f88ce6823f0884b4281232a72290c04287d31096047c07f412d812a355208fd3890b4e33c424387470aea219a04ac08501fe00dc43e8221023e02543ed96851096048c719998f2712169c67884870b2d048e01b8085084e124204ac08509223a1c11080372e1e21f404a82350706514c3e998c736060ef464293a927621bc43d281cd0f41047e43e8085092200dc1109453084e342207fc87b006e088404287d31c3e12442138d0a811f04cc044408590f600dc042887d183a514c1ef93892e1e00dc208945310fa21ec0428c1d006e03fc08f89a70fb6213c383808f02a6109c6718ced28be505caa2408fa7ee023a08fc423006d03fe60e835916ca4da466240eb80ba2faa042d45301d621f4a9c80850fbe00dc43d8a4301fe))) (q (ReplayFast.packedGroup 6 0x30c382870b00aa051478f887f0b422e1c32f805332f600943cc40878fb6021a082c42b00dd037e550806d80da1332050c71b0e320aaa044cb85051606fa036c06f00da0e04044841d16f102260bc806f17be02243098270811301bc0448b8f00da0e040bc8bdf0fce292c4d989070832002c3a8843b0142199c33487a30f522f545eb94a1151a0a0c83c81910d620a145ed83d31f1d0286037817917be1f9c0448b8f00da292c4db875105b20e040508bcf14ae09c2050c73f01122e3c036806f070205e45ef87e7149610644db88f108760b649c48bd134f2244c0aa8463032255acadf96cf069a08440d28446811302249c4806f17b205e45ef838100da2f4404a84190016007ca0e89b712ee4e9c5eb8aa3367a0282044c089271205e40378bdf17a250744db897717b616c4ced992b17ae130c5519b5b0d622f54b6d8bcf288e15cc71781fe8143674c5ea406f80de0884b8d80a101be0de4a308625099a56641bf84ab08be13340aa85d90c2a132499540df8c7601be050806f074e01b41a98265099a037c08981550c2e04a4082874b0cd210fcb0089b715461ac4100811c825302841bf87fb07fe053a089c06d014201bc13284cd01be0d4c1d3811306fe04a45c7934f02b6053cac495af03fd04a63ef9a5f081e26dc1c5895f081a002c54686b10da60dacd1d8d170891044e03680a100de099426680df06a6103c206838b00162a343588112823b0e2caa499b306dd037e1a983a70556037c1bf86b502272a8c08240df881a3304005406f80de028443f80df2712119206fca4f01420aac05080df020b4e241bc40df8bee0884050887f06d61c643338353064e0e2c0bb89b700da14e45c7845b002e0d941b381c281731ffc110819c815308840a640a1882601b2044c87f00df01b44a881c680db01b40508bcd157601b40508bcd0fd60884044838500de4e245e3805d01720b9433285950b220a8c0d78bba814301b43f8806d014209f45e340a181be4e245df8089099a0e145dd941d136e257c212832700162ddc1bd938900ba0b941c2871b0112133403681410bee246441980a10d622f14d1d93bf0dbe2e3c0a280a881bf0e145dd806d084a0fac005408997760e1403687ef040901be03683851776109403784cd0fde11ea037c06d01122eec1108bcd10fe2f1c0bb89b712de0e14212800b06f60c9c5bb80a1178a41e45e1806f0d62209c83b994480df0e14044806d177608845e6887f178e05dc212800b064e2ddc0508bc50fda26ec443938900ba0b9432c8231028220cc1e9806f08f20d3400b40a180da2eec1108bcd10fe2f1c0bb89b712ee0c9c5bb8385084a002c9c48bbf15466cf435899fe811301b41c28bbb084a2d44005406da71207fc0368bbd00ba2f1c399806d070a02245dd842500166b04098406d80da05e45e6406d811201b46bf8bbe80db2f243ef838501be01b45e34089820a0e140508bc701122f22082c0a1179218ec08284cd070a2f345e38225025104160508bc70c762f345e487df070a1c6c0aa9b230226054c005837b1fbe555c5e140a1a71205545e480a1179a1f7c5df9a6f136e24e430c874f028201b45de84f7014e133409081ff06f61ee40828b8f01a2152c2558458820b1ccc3ad8dc706d2577cc2c900681432efc0aa971b044218ac21c84cd0c2a0834ce580d10c4a0282036c11d06f668ccdb19a79051e244c24c8aeb003e01b405d802081bf054c005837b0e36044c24484cd283a3f7cb6d8bc28113054c0058f6502a6002c1bd871b02261ffc0ff84070fbe0224209810517a2345c5ea8fdf34fe50747168b8f01be1332044c7df03fe054c005837b0e361f6c5df8bbb011235b47ef86b1151a1102044d41d0111044e0b093890225022604484cc82f3054c7b2800a82c3054c005837b0ed611941c284490ffe09d41c081ff372a0d4c3a28177087e29244db82ab12be56bc3ec96e314520b8c10c411380ba044c209809482a70e34241414f8906002a094cd6d1775047e4bb895f34126684146834d0ad904162098bd70e361d14209883b0cd21aec082898b136a66847698b27350a69fc1a6857307f610e42258611171e1bfc0aa853734f62f42082c6bb0e361d143ef87bd0826255c4ba895d341267bcd98838934020abc268817907a6054c094841d023e10640a78105001665144a9837b138e55944f741298f7a2574d0083d312ea682414686bb07ee1d1441d812882a71ef44ae9a0107a625d4d04828d0d761c6c1fb87df0e8a20ec79681298872112c1fc83c702aa066c0b084cc81eb03d45ed8357171d03d61a083571d0e04a43b58153027a072407a876b0392389c1c182e106ba64bc2049451086206844d3801916921f743fd83b32dc2384469e876304c638aa1a0c34b085634fa094c76b02510cf660283990856381a0a9c15318390b7e996949f268903ce57f80f2854b3aac15282df266104a613a8128845762cc34d420b97be0d4c0d7840706fa05345ef8353005210a47b7879d1cbe2e2c78c96d908121cccd3699390eaa12cc04b8fd882332f7c1a9842500160dec2148b8b080e053408c803f06da53a4115411986a62f7c212800b06f606f4203842917162d2417093d30232113c5c741199842082c609814d184a2f7c18c84e732124ff41ba848732360464412852b17dd0626b8380a6829b) (q (ReplayFast.packedGroup 6 0x54e9c4833302a6056c19f415382ee0c440bc815306c105e619b874f0c261f9c18f844510ba05dc1888179136e25dc4a88cc112260c2417b899d0e561ac421a8a8d056105e627b891305ed05de3a783370c261f9c18f844510ba26dc4789605065e57e415899a506d6108c1b041618c0a2a04303415b95420daa0a9c41706d5053e00a85a91f7e051a0a6c7df0fce0cf20a5d123226a44aca978d48828b43348d481d924750506c938391002504e61c782b504d904c68019136825332642268cda823b20141f1411386760cb2082ca9d30620242079c0f307e103ee1158e7a81ef07cc79840f3935614542868ff681c30d140298df680df09d4003404d8716014c5bc400d809a01bcc97936901e60384026800d0332014c233900f2302061c0e7846f07160e3417e961924360e7489240b5816a0d62079c04d033205fc07980f707ea2bfc23740f383320fac0cc8053009a085407940f9859240fa070c469001902b63fd86a680cf4ec4262404d801a119c512400d81c200340e0847520550036029800d033201341c581ff04065c44820404d801a066417780f2801b03840cc80f92056014c07d8007001a013441382750f1a4acc3b5902b256e144c2c2893f122a183a026c0f9000e0134033827520164f4c037406781f2066405b8006809b01341f58198809b03e40038275009a01ba006c0f901c2001c81580fb00a61f6c0cc8105072e04a413a800d05de019c95d84dd09be4acc32a92b480cf132c3c692b309aa136c26792af256a4ac431f85cb0bf500361ce913f00ce014c815838d023a02b40068139022622d2094c82710524aec26f92b4823b014c1c6889f0227242c21b83f700dd04161868203071503e623a80e081ef09240cc40e1a452404c17d9abd00a6066407080f3871603cc03740e1a452404c17d9abd00a60e2cad1806e815f0d240298e26814f1dac13a40778ffe01dc11080a704de0d62053d3890312029c13783bc814f09bc0aa806b015e0ab421382bd1692029a057c087283a26dc4bb9b6d069e3304053c4230605024e9c4808680ef09bc057850b01f24e2405383bd016a0d6441d808709ee1d3ca0e89b701c201dc399872d057a0ab4a0a8667075266cc594835080ef03843aa83bd016a0d64043941d136a25744db893913661d3c27b846d0fbe20ec285807701260ab433387230f7e4d6416987150a0e325426080f70f2a1ac440385df1eaa19946cf8d0281ef02d41ac874f1076199ca0e89b309ee1c8c9ac89b512ba26dc49c896f07d20fb42b985470a92128cd3a87bf0fbe1dac35887911f1e201cd5b80070572178c178831b01ed024e05a83590e9e5bcc369809281c30ef405a8359010e50744db8977127226cc3a784f708da20ec1a786691546511c25586b528021ac42b9854b055a3954825872d0e2a1f5c422875b26520ea4288943a815f03e413782e90e62164c27e97072bc66d8405783bd090e021c07096db0559038605a8359283a26dc4bb896f0f7e6db41a787552e526bcc07086b133e20af207cc26f02e902d60e48442811350744d98885136e257c49c89330c261c6c2ba94470d1e517c888860b137e128c25482bb0a2e569c3de848f32261b3a043c26f075501c6b02806c80cb03e48d940638856109c18a4053884a10ac005895108561094082800b00a62d240328c0f06f6021cd9c815500c651744db895f334a06840ef87dd032256b417087db26d233042528fa5171e302c03898b5181a40a40448f192ad62fcc01f877d2d9e03442454065820a1094215800b00a666940c8837b2b5a10e4d9c8155010e018c30b945d1372232c05a89b712de06840ef87dd0e4201940898cc101ae305c13186b73289044e3638a60816b08dc0a581f680cb10ac08284250016014c1bd95ad010e018cd9c815528ba26e44658721023a66940d081df022626cc44295a70f862d244db896f01861f6c0328733205202d40ea89410542223c38783c11dc901962158105084a002c029808700c66ce40aa945d0e422d244db895f02524da46608b8f00ca68ea094c42b020a1094005805306f6021c0319b3902aa5174cd281a103be307453287fb182902d6d9c82e10fb61dac399802903aa1c2c30080d7094a3e9405a82630112199433f877d090211da08edb3902aa185ccd28439032208e40fc80c91eb5044e39089b712de66940d081df0fba56b421c8113023a2984ca28c1d05663cb208ec6c90d8a3072089d9a50342077cd9c82e10fb61ccc81481d505421c3c06b84a51f4a0f04131808905226512061c2db13dd0226c688d9f022a69b2043d9a50342077c3fb9b3912a2053408c8007010e3084105803e810f0d5c7ad4063820a014c212842b001666940d081df0fee1f74d9c815506f656b421c8b490912018c5ff8c030e6640a40ea81510eaa21643f88c0114ca3012029c42b084a0414005805312a209d40d64053885610a4082842500160dec0438053011202d6325864d007d02262158429020a1094005837b010e1224029862304fa1094082842b00161f6c21485a70b562df41bd808717162dfc4bf815528ba26dc4bb9451170e022410c8a4336da02d2044c42b08522e1c212810500160dec0438b8b16fe5c4466080d7170609ec8378a4280a712245bf8b8b12fe055430b804728a2650402c80890052007c0df860104ba) (ReplayFast.packedGroup 6 0x108c55b409186be296c2118a548117025c17083051dee0484ce1825a80a3189c01987cd0f661c2477b403d807a189c0198665012e17fcc3b9b510926000c310873f021e62ec0c985ab2d1e1f6c09081a105c256b40119563067e0e8201ec0330cca61dc04c82ab041a4e2406a85ff0546189cb28862131766d44ac48711012e124c00184990e7e515c285810f04620644312861105de064c2d5968f0fb604840d095ad004610e4ab1824f04a20a6c1d083cd025a0594146806b0116114c0a68879136e26e44bb88cb03f207dc01e89a7084610c41ae403d854a043401e805104ee032c0b68ea52c6a04e2028d6cf019203844ca9a6b0d7e038c0289332811701ac8788b8f02325b3c038cbd100a60de2019c6210c9617d42fb85f900e2024405d808b04fe066c159820d0e1a00cc16586f531025b643eb82790a3616ba05dc0710122025c2ff86272712594432685f90bea192c035862104de041405d9b510e7e124c01085a11e2e01b40d0840300464eec139833080e319342fc85f70bea192c313806b0c4218949c482ef00e217fcc18880d04c2337c077817f2ad6095c76682a1063209c46578007061a30ec13190f101d6017406c8a4d17c903be66884f113d6144c6288f4880e319342fc85f70bea192c2ef862700d618949c4860712261c2c0458f1b00e2041463881eb0e1e03ac02e8bef0fae43d2038c64b0c9a181c78d85090c42189c9c4807101dd09c603e8271124e0c6a130c08b04160a8c13f819b0e1a55ac130426f8c4e4e24b28864b00d61934048983119a2025c2fb80bf0222001c3b68e9b06360b4c3eb81618ff627f2048c6272712594432685f90bee17d4325806b0c42181c489850904de31c404881590e1e0f0c1df87d702c206bc736426f8e160c7c04599b483eb3ed403641ef93423dc20f4c06b2ca23bdc0f341e3846208d40358e4503d106eea259941205a19720d6ce190335019603281bb21fe07bc8ea418d838a072c68f418b830a078c0fa906a82eb05f40184155831600c208fc60b289638c205ac06b016a06b48638f0b153a070c08f84030bfe05e47d6828b0675047e03580b5035a431c54e8f0b08c2024e2ff8625012502d63328e83031a066c13e948081270a8c23140878bee029c1b3406b84de01ac1c78489060501de0bb82030552008432182c7033901ae035835102aa105c1c589b712ee0ef41818cc1069e024c0358cc1069e05541a8838902ea1ac435a82ad151a106c15e406b87160cd4043807700d60e0c4da895d016a0e240ba87df05ee6c6c1818b49070901de1c4807702e9021e1c58335136e0ef41c48175057a021c03b4093933a024a043c34f12be25dc1c4817535520bdc38f808711ce0ea42278767023d0cd66608334871f01ac2118154866b0cd40aa438b816a0ef4a0e809287130e241fb8442871335341a8438589a60ab20a9daab02a508263b5820880ef01dc0a9422f845e054a037c76b00dd03060608152844f089c0a94377b14e054a06ec0dd02a504be0978152811b1dac04640438086054a1bace2f02a501060208152832b06540a940998132054a1b8c76b333500163b5800484971dac12541238ed6048a0cbc19702a50db67eb815280ab01540a940ff8ed603fa162c2c502a509f613e8152805300a40a940d381a6054a06ac0d502a500fe01f815280b7016c0a9408b8116054a0bbc17702a504ee3b5813a831306240a9436b8ed611921b4c76b32f90d9e256815286cb3c640a9413f8ed604fa062c0c502a50d863b59ae886b33ac40a943498eee054a1a2da3102a50d0672f8152867f1dac1c9433bb4da054a19bc76b13ad0ccec558152865f412c0a942a98552054a196d02f02a50c9e805815286433f140a9431f9ede054a18dc76b1f510c4685b8152861321040a9427f84fe054a17ecf5d02a50bde3b5842085e31dacbda42e99672054a171c76b06ed0b6e3b593fc85b3425c0a942d38ed62072167d09102a5081e3b582068573648c0a942b5b6c6054a159db4302a50ac6d218152830306040a942afb37a054a155d04902a50a8e81a8152852364e40a9428fb1ea054a145cb9702a50a163b5960685071dac2984275a6e6054a138c76b0ded09b6369815284931b940a9423990fe054a11bc78f02a508ae3c48152844b1df40a942238ef6054a10fc77502a508563ad815284231d640a9420d8eaa054a105c73302a50816398815284071cb40a942018ed61da20f9c76b06e1077e1b6815283af0da40a941c78f26054a0e1c59302a507063b586f8835f1dac37741ad8b1a054a0d2c59b02a506763cc815283371e740a94199875a3a6a06ac0d51d6d062611198a6830b07cc0eb417f8c4e123207cc18501f1030e06183e682f310f4237417781060b3a0adcda109fa1c5208bc5f70f661f14ca08f8528961974bb38661022e4e2427496e70b39003e304800e80a301443f4415384ca056c0a980531c09056e10f815300a6388c9c48df902f2056c0a98383211e4e246fc8cc11c2e2f6455184330d62410c546817682f336bc0a98419083a35ec0bb8cc112a2385c55186b1151a410a0bbc15300a633520adc15317b210c46bd415384ca4e2419b833302ee0c843f3815b02a6064418f819f06d60cfc11a96cf26d20cba0bbc1c902b70c440ad831e82a70c7c0a9832103920c440adc41106d5)))) (q (q (ReplayFast.packedGroup 6 0x2415d808f029608cc048408f8012033418e81c52245002606c914080030fdc00b838336fe0724c978439089e4e24002802f0076022c30886210ca6192ca3c8f030342068c170820b00920894106821f0bfe0654327858101b663a436e82a5001e064403582ef2e7e4ea49d883cd1bbe01ec3d687dd2cbe0a54b56850b006e00040ec81c5001100066cb85811a7616144a089450d9623ec000809906c648ca007c19100d60bbc047973f27524ec41e6807b0f5a1f74b2f82952d5a00dc22988791372003c465824c801f377c86799b9001e047487c408fa0c2071482e408b8c064e24c97844f36fe01ac00b8f03011e022c642973f00c1023e0179b7f002e05c2034c1cb1ea500ee09b803b005e00149c4992f089e6dfc035801705c20bbc1178041190a5e9c045864f0c9616a4b4785ab2b121f5c0478ca501a60d943038333054a0894b2f98490b0200f442f850b0dba0ec423e804b0ae201a405d894701b21614964408f80fe01ec68998b9007a181a045c0051cca1804088870b003101066b186590ca605ba01ac20b05c201247d680c4805f00141c1801705c2102401a8cdf1e2e56740174035802e00c40be815507060b842049b0736fe66ec11881c908a60644c979389000a10e403580410486142c7f982b5038605343a095890cba503430889b9119607dc0fc8035039645448ab824722b500d699c82531f92361c994400587060b84204808f0c42029c9c4992f089e0724dbf806b002e0644002823106e2001c01a800b171e43c425383572d9e2f4201ac017000a6c1c04786211f261944053803d0d350016c97808f0c42029c9c4844f36fe005c17080e3006a337c78b959d27524ec4332808301020a1407f8005079e0c3cb6d8015047500d600b9b7f325e113c9c480a7011e188407181a31e0606443088439039201ac170800b171e43c405084a70e7e3fcc43c8201136a05844ae8035050a52049d891b1072204c201ac08b0f82029c2e98007061e399c1ab835517a2277401a80d12d9e1a1488489bd1c99038e781806b2e7e0ec41df95fb1e2e0a140058b8f000e39f47b68bd10722561a047c08f0c050286005836b084a0252047d941040e029c9c4992f089e6dfc035801705c23c0c0d080590142038c330808f1e15038e1b880b081430a5c3d6944b0c021c14ccc80a10cc212540dd40a18d464fa414d408b848a0e9a020c031030601ec083965f0d3500d61c08bdb02be2f52017c66505d23eb2011c319030e055a00cd92f05c20cec148820b04260a3c00c82cb06ca008c01796b304f2096452f80b10cbe5dec78087fb00822a042e683a080470b84a38803506c900661b280172f3a329200bc01714e20b840d993d2802f038c00c80a700520284170833b36723dfc2c099a527a60a44045806b0416567c0998097087206445a483f7025625b46cc8023030200d4244816703aa1f7415180d30c9608341e080db003a0a9424284871b2e3b946ef80a7071a0bbc00b803701d666e400794b100022adc35a8968806f365c11a805301de00dc1f784711b9d00de1ee803707aa1ad412a40ef815e0e8cb67834a81d705ac075841506b60f84dac832481d7210c3058aa91bce37a4d938ba281c70064053820b044a0752050c6530936038405840198032126c05080e1a9d265ec0c18a7081430b849e980190936040c6b1843906fa2d240588651018607249b480a08187082c1b640a1800e040c6b181c101ea34cc05081cb039a06b46cf8e3a81170ec436a8a70803300fc1be8019011606f49b48285041d022e00c82e127a62c749b493f709125f3c035829d1e15006601f81c905c24f4c21c837d16923dd49b4839b00323dfc17880e101ea001a00cc39b26d23dd4035803f03920b849e9843906fa2d24cd2808b000e03d4070809709120a740d080190ff606bc0cc40a1971e028406140e1800e0c4c66f8717171e030e1ab8bdf221e2f52045d3690c2200fc0e4834d05b6337c5c780a102321d2442d89b712be1dc46608ec680a3017405080eb17ca443c5f7404f85924fa200ec64f064e054c5c78ee50b0208e43258ddf1b2e013c9e28ba107de007484d8dcf01a2280ca77404f9b2e192c6ef864f064e054c5c78611047202a4af489b712de3b94027808b00a213641529589055e4f72028cee50b02534c23a8050809f192c6ef864f065a1604299821105fa18a42b5819d0642080c26c80c329a653bc23b401d9b2e192c6ef864f064e054c5c78611047202a4af489b911963b949e28f51003a0fbc0708623009d03860f290a7100a0e9c0298bda809f11340fc804f01a21f7c5fc40dba806131c03f8b2a81930a94028808b87ce014c4ee40518b02223ca69894108ee0eec0688582809f16045d096cf13ca53ba01ec627011600cc01e865300a217fc05382a326da10e41c1820b0092083411298e90dba098c3a080d3012e4e24b28806b0c42184417785ab0b525a3c63b80db094a1eec2439589079a0a941e9979d2cbe142c0648b8f015221e44db896f0186013c7c7867d181d013e7728581009e0aec44794b11282161423a8ba0809f1604cdc860d12b2256c02789430b0a4a4a064cee510be032405d80d9234603348618e4f04ed03660e281cb224902ee2c082bb01760d7a064c099000102ee2c0888f2962250411a8585174102664b486b514fe) (q (ReplayFast.packedGroup 6 0x1f74327802702fe00b4010803106fa08e43298001003a0fdcca68581015201ac689860703220404b6881db032e089c01b8433064900c6b5f812108c61f6c10a82990b4e01dc018402d800605fc313804302ee00b4b5f812108c61f6c1ff82150782169c018c0fd061100b601382390152000c3298001013600b40d084c4805b000c11c865300020fdc3108627329a193c2c080a9008602bc0359389029e051cac484ed06fa0ffc19687dd0c0e0644b688e512782065c11380371c3a1ad470a4027847202a402180030ca6189c3108083010201ec016994d004e063c229402dab6e00b405f8c84805300043ed8178800f000c31380290ca200f40038607020e0c7c00ac18332f5001e003803d0052000c313987731a21a6a003c03d0052000c3288023008601ec08a810f00620ffc1a0819b000e005419d801d0c7e220a01ec0290006194413e80230c4e18849c4804300da0d4c6048bef00022e2c04d8d032b120104303803d022a0c7a020cf9315ee27fc17d80e1000d00f600186510c4e181c283832f31a23d52014c27d0046000c31386210086199401e806d000200a422b403d80d602447d68cde804717dc001864b0c92008c1ac864d005f004c01f81fe8047000c324864d0c96189c0359389008600bc18f803d0046041201ec0030c4e4e24ab586068047000c32580430c4e19340118012805f01aca418013020a008e01f8462803b336c02983148037000c313881b102227f2001c01d00061804a2586033282013c01780550cb2010401e9b0704ca18040f6801d0006512cca080430c06013c01780550a1201046b187db0cb2169c24f818931a204549c484c100d661dc38587051f263cd41b981d504f6652c19883c1051a0edc03280510036015c0118b8e8037006c516846b21b604a44d4849105f2327a02bc057089a111469a4057823e0c8a028c13502e6014402b8bfc80a31ac41369b8f1bee0fcc2148cea805f195c322902c803b0074017805102421f6c2fb807480a3000c00e8d6328960074301802f000618042fb87b306e61f3408b8f85014a65043829b07093e204413d9900803b0074064403d82421f6c03a402f803a03240018603005e512c09087db338607fc5978cc10256092c2c7402fa8960074064800300020da40e486031f264e2400980a704120214003802f089e2694046813f066e022464e402f80020da4053806b1982092c05d401d8006122400984892e0e4e24d7b81750141004e04581208007099406480032712180cb2881f50c064e241498003800600bc00e801300d500be11091188027650404780c5005e10e43688003271200f42008059010e004cace85a10b46512c300809b0bee1c14030805104f61a42009c087018a1b44ca0803d00b2068c0019389002601a402e944b04ba06fc1b5842f0015021e06280870079023e06280032712197c33099410da2029c05b803d0342016404b8fdb024a0b8c7619983011e018417d804c812f00640a3944b06c100f601786d1039e01b406f80608007031400e806b000600ba00ec0c5009e08a2001c0c50da2000c0e18fad007a19840e38ec3011e018417d806d003a013201ec0c5019a000e06286d1039e010c9c4865f01b608e4ca098630006023c06c8061003a054487880a900e20134d37883b0e9e00f44d482fb05ea0bfc4db8ecf03b2049c76a853521d1000e04b800301be0074a259b0281bf048477b84a481b7031478540d98da2073c7ac806d097604ac0b340cd8caa3c2a062c0c5019325fc06f40c5b29a180cc0d95fb010605ba05dceaf01ee0c5a05ac14d0c2e07e4c5b8858809f3a1c0cf804e81630e8c068834a813316ec0fd4091839e05640728f1a811f66a474a81dd03c23f1a01ec66f132d00be01e802e811700040bc40878bee0002027c06d09120482025c0a7153901263ed8f9300921c3c9af404982fa093c0878f9303e201b201ec18b030a41cc0f091848077423c000402f83de3fa200ec239000100660a0801300d2002a007c06b03a23dfc1e84009838a3e62000c38305c200042044005b2f60c7c3034001b25e113c0008b8f002e002c9c49b7f00d63c0c00499bb360e001403880d120ce0e448694005802e0024d839b7f1ac608c4c978191089e00045c7800504164e240e4806b01521964329865b328202c411281df02b64294bc98ad119c205448788f1f2d9e2f82004d92f2712113c7818001000a6dfc035801700125cfcace93a92762020403d800f0032180432f8e65038e27e200cc20b05c201242ff8225041a087c0ca825f0039003e785866505d200d2004d92f2712113c7818001171e005c005800536fe01ac0048019001e0ec405a40198722419c89b80d108e62f42007d0d301a201c2004c00504160b840048225038e08dc02480870cbd0026c97844f00022e3c0e480a90ea2068c0d093891e06064400b800b000a082c21c9b7f00d60b84189801905221c2c1068223043e1b74a4c80db02a2396c4dc88cb0012003c1d8804f007a197a007c04b00d6365c007814932fe07dc0fe80c901a211d45e8400f803a0502004c16509ca57ec5f44001800a082c9c4992f089e10e40e49b7f00d60e0c00b82e107ee0bbc017803b0116184431086530c9e192ca3c8f030342068c02485ff044a083410f98e9032a160406d86dd00960a94007800110be) (ReplayFast.packedGroup 6 0x634408a80130682066c3ed85a70c7e005e1be80d70809003e001800d0ca20354007400d8006001c31386210cca06940bf800d329a1ecc007c0290b55003600180070c4e01ac638827d006a00ba003c0070006189c03586210c224e2411c86530c96003400780171bf6378c00e8da7000233346f187271bf601ac5e8809b0042182c055994d29123e5a00ec72708963e5c3058bd0802f003400380030c4208e40a6862700d669bc4d98885002e01b409e89c3083e0b9200bc0030c4e01ac003862104720534d3789b3110a26dc007800d0c96000400b872912de1d3c5ed8bcf16f21ef421680470fb617fc2d585a7090e00745ea86670cfe0bcc52b401d8346125c0c480a301a5005e2198cd71386332a007c053001b08e49c4800d0686003c1d78001057e109c1bc400f88220de2006c0070006188411c814d0c9e189c035861127121d3cd3789b71272007400683d709ee152c2508415001e4d3c1e4400f841a1d3c49c854b094223c441d844d001e00041ed941505aa0f84738834d0561003e1a390750651003600e80030c4e01ac003862104720534d3789b711e21114006800f0dfa13d427b8e710c0e2f8c0c884750169003e00380030c4e01ac006852d003a005c3108239029a69bc4da895d136e24e43a786110a9612840078001058612ac15b820d004a3304180402596a61ac4056400f800e1d3c00186110c4e01ac3108239029a69bc4db8939003a152c250800d0632192c329804308c6048403584450fb616ac036994d046a10442718394801b000c313806b000e00743108239029a69bc4db89390e9e18449c4800d004a152c00783fd19820482007c0030c4208e400680070e9e1844313806b029a69bc4db8939003a00942a584a112ee193c9c48215001e0e5420782c3269e075c16e837506721ac434c828d2f4a0ae2007c0030c4208e400680070e9e1844313806b029a69bc4db8939003a00942a580270942192c329864f27124d3c25584a100d61114d3789b911962f1420782b705460dd42838f55329a003a013c4a117c60bb4255802c804b13d427b82ed05ca0a8c20782d0801b000c313806b000e111400e862104720534d3789b712721d3c32586530c9e18449c48001004a1f6c2d585a701366534ac4800d0a9613d427b860717c60dbc0c8823501690036035874f34de26dc49c89b9119611140138031001a0e1a018c06b088a69bc4dc88cb0956003c016d34f05ad003e255806b001e08d49a7837e801f01ac0fd8f8b0b76003a013c3b905da0b345c784f7015608d42a580992031009600e80170006189c03580070c4208e40a69a6f136a25744db89390e9e18449c4936905da0f1427b8b530a961ac425083fd0ff60cca00ec0030c4e01ac31080d1003a009411a8b8f26d201b2012c01d2712000c31086270c9e192c11c806b03b20344063865307ae0f2410a838100426534012958901e62f9c167807b319d00961c08021329a01ac06883c907ae07640638025237a2d048df85130bfe3fd4151809a804b01ac06883c9269e105200ec0170006189c03580070c4208e40a69a6f136a257432586530c9e4e2400e926f24ca003c29e83d724b64d5cac4829f05cd0076001862700d6034406386210472192c329864f2712010c00e83c9042a008c3ed85a72b12009400082a303ae09d480381ec804b0e041eb83db013602ac80b853d20290076001862700d6005c003862104720534d3789b712ee000c313806b088a08e400980030c4e01ac06580c70c96194c327862127121f6c2d585a7329a56248f38cc11f4a0f94402801d076a26744b4401d8fb63e941f2880507b2009412a40178006189c03580070c4208e40a69a6f136e24e43a7864b0ca618449c483a506ba13dc222801d0a8e152c06380b1042a005c1d38021329a008c3ed81430b4e562492e92470512144c1ff85ff14be40541e080c101f9008e9b48120802f0d740018627002e01aa00ed3890006188431380070c9e08e4329864b00d605341d2835d003a0cf425084510b76008c9a780b08047000c313806b06ba1114d3789b91196184400b81fa803b01ac00e801724dd0076035800f002f08d41d3400fa4ca144c286901924aa5944ac49b72801b109c0e980010585001e00382390152010c05780030ca6193c011862700d618840138021329a00b43ed81430b4e0034112822b046e044c00b83ff14be181c03c8509006206240f18d131d4601fc16783b303522014007401780d611fc0f3803121620004031400d8006008c00382390ca602a4010801d004e08e405480430006194c327862700d61884ca6802d002e05fc23f81e70062597c0064017800618849c481430c4e653400b9651098a55acca89418806337c43058324802f01ac08d81e732c6005c0f4401d8046001c01382390152000c3298021005a0ffc01883b3003900c60018627008608e401683ff0f6a1f6c2d381430c9e18849c4807f00625afc231849f042a64ac1e08203033a297c303988120a209a2018c0030c4e08e4329864f2712000404d811b008e113cab5402d82424ec402340218b561f6c09080010136321200ec00302fe008c0038027047202a4329864f0c4e010c01680210062000404d80670046001c013802d00420074124828106ed007600186212712008c3ed85a72b12001c313804307fe))) (q (ReplayFast.packedGroup 5 0x9403580a7000e082c1518093001e086c08581e9045a2dca00fc0151d0e0084000938902421224ce180230ff6132400185ff3176194c326801f04962a340e982df0ec6014c2054025b24a085a00ac16328f23a1c00a8463021600940d581b1037204248a58d9f2499009600a8e8708c6042c30191ff0ca647f40e291e4802b4e2474396050242009c3018489004a1314ca486530ca22d44125869b002a2d3a012ce872ca2581409087db00d60094088830706163294059832b079500967439651004a3204aee402588ba581474380251902401a012d6050049009eb02812105ba3a1c0eb82b9042a009c06e97a5078207b4151402785ba0c4200fc0011d0e010c090812f08c612247ac81031ac60124001801d07fe1fec15383c7274653a4087801e804b04840f6860680470ffc090402192a23534090401f84160d049c080c280332d3c0cd401399be3bdc78b400d80d610e464297cf031a2dca005c01305de0994036800b003e0032009c04d04ca01b4005827d0001002e132806d0706002c9b4803b0275002e053895102f2099409081c9000202e4009838100164e2400180b712fe011c2ff807106d6194c327802300d63dfc79c9b51171e080402f835701a21fb41dd971305b5002e09080010bee099409080010172004c00596b32712000c2ff836b0c9e2032005c12105c24fdc0908001016e04841708265000202e40098381001601ac1c1840900424da414293b12bf60dc4c7881690fe200641e6815d0c9e0b0482b823d2c9a01cc34080e706d60dbc2398e7f1e55008609082e11d664e241b5401380a6048400980212712140c04a402180a62f4c0bc812100262f5c9c48003016e011c04a807109861844327864b034606845519a4b0d621acc1469a1917aa08fc0bd401d8c92009c32795f30ca2193c01280270042192472285ff005200b49d8801d1f0a01ec9c4956104d500b61a4805a8053100c7bd40278c9e194478b8e450c9e194466f80291f590096722806b0c9e63fc328802521462a72012c64911ae193c3288f0c8043193c78b401b804a006c10e806b0daa009c77b840100423b6410e8ef70802009432580ec804f14ac73a8cdf10223f0c1ff84010241006e10e809d1efe63fc73a801b19bd009610e80250052009c04e8f7f0e6e39d49c4831b01d100a62ca864f0052337a013c06f004a087401386d500d600b40538e9a805b1db40538cd0804f087401280270052029c66f40299dee0004c584027adb60c6a012c0a71e2d00867d788170cc9007609193b0801f0d14003400d800e0034001864d0c9200cc01f8178801b000c0038627001a194406a8001001e) (q (ReplayFast.packedGroup 4 0xc30180070ca2194c0818001001a00e4b0d9663021e00ac9d1839f036a0a1ccca86871e26066a006c37b29d24efa003c00310ca00040ff80030002001cc0c8f1b00063a1c3018001000e6064b028f290029001e00180011f72000c743806b0c061884ca68079008a099c0db81e523ea000c30180a70c9e003a001c007000500260008178800f188400e80131d0e00042ff80090022029c0038653001e0b64c58807b2bf6003422a84a502f10046004800101f63c5c004d389003a004c1c18e87000201ac851800926d2027c00886652b3a00fc02581f319be006c13740119d0e0004009801d0c4200249c481a30c9a62cc0c1997b360e633c66085a5108a0044c4081a70335004674383831f866c1c0c1997b000262cc6b181030166035c00b83b700221c3416282190506069a004c001003a029c0078621000e4e2410280bd0bfe086c32586531d0e01ac8519b65316201f403d93b11982004c0d197271322033c1c18fc30fba068412082eb071a5584078871105b2142c0e483f70322005c12c80f91b2e00dc6ef801f0d966c9c4a08009028a0f942bd401f800228f421983de802b029c007401383fe000674380150042000409080030912004c6cd90a310d9004e00f80151d0e00840008013003e005474380210002000c00e93890bfe) (ReplayFast.packedGroup 1 0x580211d0e000c30180070ca6194400480010306367c127997b0032001466082d2800b3a1c0018603000e194c32880090002060c00240019d0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38748 : (runProg 6 (evenMask 217) (s38748,get4 s38748 0) p38748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h64 h78 h91 h96 h106 h109 h112
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u112 (R u109 (R u106 Z2375 106) 109) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s38748 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3060,Z6764,(R u1 Z4 1)⟩,⟨Z733,(R Z4036 u78 78),Z7381,Z733⟩,⟨Z1485,(R Z4871 u78 78),Z1485,Z1485⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z5619 u96 96),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3312 u96 96),Z6915,(R u68 Z171 68)⟩,⟨Z905,Z4290,(R Z7488 u64 64),Z905⟩,⟨(R u65 Z1689 65),Z5042,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z5861,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z351 4),Z3585,(R Z7032 u110 110),(R u4 Z351 4)⟩,⟨Z1103,Z4546,Z7797,Z1103⟩,⟨(R u117 Z1909 117),Z5185,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),Z6190,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3805,Z7190,(R u68 Z581 68)⟩,⟨(R u121 Z1271 121),(R Z4762 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2054 u48 48),(R Z5351 u96 96),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2896,Z6506,Z2896,Z2896⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3092,(R Z6792 u64 64),(R u65 Z24 65)⟩,⟨Z749,Z4085,Z7417,Z749⟩,⟨(R u30 Z1511 30),(R Z4900 u78 78),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u112 (R u109 Z2428 109) 112),(R Z5648 u96 96),(R u112 (R u109 Z2428 109) 112),(R u112 (R u109 Z2428 109) 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3380,Z6938,(R u65 Z214 65)⟩,⟨Z956,Z4408,Z7634,Z956⟩,⟨Z1765,Z5067,Z1765,Z1765⟩,⟨Z2649,Z5978,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z392 1),Z3641,Z7068,(R u1 Z392 1)⟩,⟨Z1141,Z4678,(R Z7823 u110 110),Z1141⟩,⟨Z1962,(R Z5222 u96 96),Z1962,Z1962⟩,⟨(R u53 Z2758 53),Z6270,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u109 Z644 109),Z3866,Z7229,(R u109 Z644 109)⟩,⟨(R Z1336 u94 94),(R Z4782 u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u106 Z2177 106),Z5415,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2914 57),(R Z6638 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u30 Z3177 30),(R Z6865 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z780 u48 48),Z4142,Z7441,(R Z780 u48 48)⟩,⟨Z1561,Z4936,Z1561,Z1561⟩,⟨Z2444,Z5700,Z2444,Z2444⟩⟩,⟨⟨Z277,Z3428,Z6976,Z277⟩,⟨(R u68 Z1002 68),(R Z4453 u96 96),(R Z7666 u64 64),(R u68 Z1002 68)⟩,⟨Z1813,Z5110,Z1813,Z1813⟩,⟨Z2677,Z6046,Z2677,Z2677⟩⟩,⟨⟨(R u106 Z470 106),Z3691,(R Z7114 u110 110),(R u106 Z470 106)⟩,⟨Z1176,Z4713,(R (R Z7845 u64 64) u110 110),Z1176⟩,⟨Z1988,(R Z5245 u96 96),Z1988,Z1988⟩,⟨Z2806,Z6338,Z2806,Z2806⟩⟩,⟨⟨(R u30 Z666 30),Z3954,Z7275,(R u30 Z666 30)⟩,⟨(R u91 Z1385 91),(R Z4817 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2207,Z5530,Z2207,Z2207⟩,⟨(R u57 Z2950 57),Z6702,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3243,(R Z6897 u110 110),(R u4 Z153 4)⟩,⟨Z859,Z4238,Z7472,Z859⟩,⟨Z1599,(R Z4987 u96 96),Z1599,Z1599⟩,⟨(R u112 (R Z2503 u110 110) 112),Z5750,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩⟩,⟨⟨Z322,Z3496,Z7010,Z322⟩,⟨(R u117 Z1058 117),Z4490,Z7715,(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),Z5134,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2703,Z6110,Z2703,Z2703⟩⟩,⟨⟨(R u91 Z538 91),Z3753,(R (R Z7169 u64 64) u110 110),(R u91 Z538 91)⟩,⟨Z1207,(R Z4739 u78 78),Z1207,Z1207⟩,⟨Z2020,Z5308,Z2020,Z2020⟩,⟨(R u117 Z2845 117),Z6426,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z714,(R Z4002 u78 78),Z7295,Z714⟩,⟨(R Z1418 u27 27),(R Z4838 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2250,Z5586,Z2250,Z2250⟩,⟨(R u57 Z3001 57),Z6740,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3074 u64 64),(R Z6775 u110 110),(R u1 Z9 1)⟩,⟨Z737,(R Z4040 u78 78),Z7386,Z737⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4875 u78 78),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z5623 u96 96),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩⟩,⟨⟨Z175,Z3341,Z6921,Z175⟩,⟨Z914,Z4299,(R Z7518 u110 110),Z914⟩,⟨Z1724,Z5048,Z1724,Z1724⟩,⟨Z2607,Z5866,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z365 68),Z3602,(R Z7036 u64 64),(R u68 Z365 68)⟩,⟨Z1115,Z4598,Z7805,Z1115⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5189,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2742 117),Z6214,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3827,Z7195,(R u68 Z589 68)⟩,⟨(R u121 Z1279 121),(R Z4766 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2059,Z5369,Z2059,Z2059⟩,⟨Z2900,Z6526,Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3097,Z6818,(R u65 Z28 65)⟩,⟨Z753,Z4106,Z7425,Z753⟩,⟨(R u30 Z1515 30),Z4904,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u112 Z2432 112),(R Z5652 u96 96),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z228,Z3386,(R Z6942 u110 110),Z228⟩,⟨Z970,(R Z4421 u96 96),Z7640,Z970⟩,⟨Z1776,Z5072,Z1776,Z1776⟩,⟨Z2661,Z5998,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z415 65),Z3647,Z7073,(R u65 Z415 65)⟩,⟨Z1155,Z4685,(R (R Z7829 u64 64) u110 110),Z1155⟩,⟨(R Z1971 u110 110),Z5229,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2762 53),Z6294,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z654,Z3875,Z7242,Z654⟩,⟨(R Z1340 u94 94),(R Z4787 u78 78),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),(R Z5512 u96 96),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨(R u57 Z2927 57),Z6654,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3206 u94 94) u125 125),Z6872,Z88⟩,⟨(R Z784 u48 48),Z4175,Z7455,(R Z784 u48 48)⟩,⟨Z1568,Z4950,Z1568,Z1568⟩,⟨(R u112 Z2485 112),Z5707,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z289,Z3446,(R Z6981 u64 64),Z289⟩,⟨(R u68 Z1010 68),(R Z4460 u96 96),(R Z7674 u110 110),(R u68 Z1010 68)⟩,⟨Z1817,Z5114,Z1817,Z1817⟩,⟨Z2681,Z6066,Z2681,Z2681⟩⟩,⟨⟨Z493,Z3719,(R Z7124 u110 110),Z493⟩,⟨Z1180,Z4720,(R Z7852 u64 64),Z1180⟩,⟨Z2001,Z5263,Z2001,Z2001⟩,⟨(R u53 Z2810 53),Z6354,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z670,(R Z3978 u78 78),Z7280,Z670⟩,⟨(R u91 Z1389 91),(R Z4823 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2222,Z5540,Z2222,Z2222⟩,⟨(R u121 Z2973 121),Z6715,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3259 u125 125),Z6901,(R u4 Z158 4)⟩,⟨Z879,Z4250,Z7476,Z879⟩,⟨(R u30 Z1609 30),Z4999,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5809,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z329,Z3505,Z7019,Z329⟩,⟨(R u117 Z1065 117),Z4502,(R Z7728 u110 110),(R u117 Z1065 117)⟩,⟨(R u68 Z1857 68),Z5142,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2707,Z6126,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z551 4),Z3775,Z7173,(R u4 Z551 4)⟩,⟨Z1212,(R Z4746 u78 78),Z1212,Z1212⟩,⟨Z2025,(R Z5327 u96 96),Z2025,Z2025⟩,⟨Z2857,Z6450,Z2857,Z2857⟩⟩,⟨⟨Z718,(R Z4008 u78 78),Z7300,Z718⟩,⟨(R u91 Z1423 91),(R Z4845 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2267 u48 48),(R Z5593 u96 96),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3013 57),Z6746,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3083,Z6782,(R u1 Z14 1)⟩,⟨Z741,(R Z4046 u78 78),(R Z7392 u110 110),Z741⟩,⟨(R u30 Z1503 30),(R Z4892 u78 78),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2401,(R Z5640 u96 96),Z2401,Z2401⟩⟩,⟨⟨(R u1 Z182 1),Z3355,Z6926,(R u1 Z182 1)⟩,⟨Z940,Z4306,Z7567,Z940⟩,⟨(R Z1738 u42 42),Z5054,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2611,Z5871,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z372 68),Z3616,Z7048,(R u68 Z372 68)⟩,⟨Z1125,Z4608,(R Z7812 u110 110),Z1125⟩,⟨Z1938,(R Z5195 u96 96),Z1938,Z1938⟩,⟨(R u117 Z2748 117),(R Z6230 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z599,Z3831,Z7199,Z599⟩,⟨(R u30 Z1300 30),(R (R Z4771 u78 78) u96 96),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u112 Z2067 112),Z5405,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2904,Z6594,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3101,(R Z6828 u64 64),(R u65 Z32 65)⟩,⟨Z758,Z4115,Z7431,Z758⟩,⟨(R u30 Z1519 30),Z4918,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u112 Z2436 112),Z5662,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z251,Z3415,Z6956,Z251⟩,⟨(R u4 Z980 4),(R Z4428 u96 96),Z7653,(R u4 Z980 4)⟩,⟨Z1789,Z5084,Z1789,Z1789⟩,⟨Z2666,(R Z6014 u110 110),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z427 65),Z3672,(R Z7078 u110 110),(R u65 Z427 65)⟩,⟨Z1161,Z4693,Z7835,Z1161⟩,⟨(R Z1976 u110 110),Z5234,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2782 117),Z6306,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u30 Z658 30),Z3881,(R Z7247 u64 64),(R u30 Z658 30)⟩,⟨(R u91 Z1373 91),(R Z4794 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2189,(R Z5518 u96 96),Z2189,Z2189⟩,⟨(R u121 Z2934 121),(R Z6670 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3211,(R Z6878 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z811,Z4184,(R Z7460 u64 64),Z811⟩,⟨(R u91 Z1591 91),Z4975,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u112 Z2489 112),Z5722,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨Z301,Z3471,Z6989,Z301⟩,⟨(R u68 Z1016 68),(R Z4465 u96 96),(R Z7683 u110 110),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),(R Z5121 u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2691,Z6082,Z2691,Z2691⟩⟩,⟨⟨Z515,Z3729,(R Z7157 u64 64),Z515⟩,⟨Z1184,Z4729,Z1184,Z1184⟩,⟨Z2008,Z5298,Z2008,Z2008⟩,⟨(R u53 Z2821 53),Z6382,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z706,(R Z3985 u78 78),Z7284,Z706⟩,⟨(R u91 Z1393 91),(R (R Z4827 u78 78) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2233,Z5557,Z2233,Z2233⟩,⟨(R u121 Z2977 121),Z6725,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R u112 Z3293 112),Z6906,(R u68 Z163 68)⟩,⟨Z888,(R Z4262 u96 96),Z7480,Z888⟩,⟨(R u30 Z1617 30),Z5009,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5816,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z334,Z3540,(R Z7023 u110 110),Z334⟩,⟨Z1077,Z4510,(R Z7781 u64 64),Z1077⟩,⟨(R u68 Z1863 68),Z5147,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2714,Z6146,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z560 4),Z3784,Z7180,(R u4 Z560 4)⟩,⟨(R Z1230 u96 96),(R Z4750 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2029,(R Z5340 u96 96),Z2029,Z2029⟩,⟨(R Z2881 u64 64),Z6474,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z723,(R Z4026 u78 78),Z7304,Z723⟩,⟨Z1435,(R Z4850 u78 78),Z1435,Z1435⟩,⟨(R u112 Z2274 112),(R Z5597 u96 96),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6755,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3087,Z6788,(R u65 Z20 65)⟩,⟨Z745,(R Z4069 u96 96),(R Z7397 u64 64),Z745⟩,⟨(R u30 Z1507 30),(R Z4896 u78 78),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2421,(R Z5644 u96 96),Z2421,Z2421⟩⟩,⟨⟨(R u65 Z207 65),Z3373,(R Z6931 u64 64),(R u65 Z207 65)⟩,⟨(R u91 Z948 91),(R Z4370 u96 96),(R Z7577 u64 64),(R u91 Z948 91)⟩,⟨(R u106 Z1749 106),(R Z5060 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2635,Z5962,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z379 68),Z3633,Z7053,(R u68 Z379 68)⟩,⟨Z1129,Z4616,Z7818,Z1129⟩,⟨Z1947,Z5204,Z1947,Z1947⟩,⟨(R u53 Z2754 53),Z6246,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u109 Z638 109),Z3859,Z7216,(R u109 Z638 109)⟩,⟨Z1317,(R Z4778 u78 78),Z1317,Z1317⟩,⟨(R u112 Z2073 112),Z5411,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2908,Z6622,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 (R u53 Z3110 53) 57),(R Z6852 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z766,Z4126,Z7437,Z766⟩,⟨Z1553,(R Z4924 u96 96),Z1553,Z1553⟩,⟨(R u109 Z2440 109),Z5695,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨Z264,Z3422,(R Z6970 u64 64),Z264⟩,⟨(R u4 Z987 4),(R Z4448 u96 96),Z7657,(R u4 Z987 4)⟩,⟨Z1802,(R Z5102 u96 96),Z1802,Z1802⟩,⟨Z2670,Z6030,Z2670,Z2670⟩⟩,⟨⟨Z461,Z3684,(R Z7091 u110 110),Z461⟩,⟨Z1167,Z4701,(R (R Z7839 u64 64) u110 110),Z1167⟩,⟨Z1981,(R Z5241 u96 96),Z1981,Z1981⟩,⟨(R u117 Z2786 117),Z6322,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u30 Z662 30),Z3885,Z7266,(R u30 Z662 30)⟩,⟨(R u91 Z1377 91),(R Z4798 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2196,Z5523,Z2196,Z2196⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z6686 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3234 u64 64),(R Z6883 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z840 65),Z4192,Z7468,(R u65 Z840 65)⟩,⟨Z1595,(R Z4980 u96 96),Z1595,Z1595⟩,⟨(R u112 Z2499 112),Z5745,(R u112 Z2499 112),(R u112 Z2499 112)⟩⟩,⟨⟨Z306,Z3489,(R Z7005 u110 110),Z306⟩,⟨(R u53 Z1038 53),Z4470,Z7703,(R u53 Z1038 53)⟩,⟨(R u4 Z1834 4),(R Z5125 u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2697,Z6094,Z2697,Z2697⟩⟩,⟨⟨(R u91 Z529 91),Z3745,(R Z7163 u110 110),(R u91 Z529 91)⟩,⟨Z1197,(R Z4734 u78 78),Z1197,Z1197⟩,⟨Z2013,Z5302,Z2013,Z2013⟩,⟨(R u117 Z2835 117),Z6402,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z710,(R Z3994 u78 78),(R (R Z7289 u64 64) u110 110),Z710⟩,⟨Z1412,(R (R Z4834 u78 78) u96 96),Z1412,Z1412⟩,⟨(R Z2238 u105 105),Z5582,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R u121 Z2981 121),Z6732,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3301,Z6911,(R u68 Z167 68)⟩,⟨Z897,Z4272,(R Z7484 u110 110),Z897⟩,⟨(R Z1631 u64 64),Z5025,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2581,Z5856,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z341 4),Z3548,(R Z7027 u110 110),(R u4 Z341 4)⟩,⟨Z1088,Z4538,(R Z7791 u110 110),Z1088⟩,⟨(R u117 Z1900 117),Z5180,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2718,Z6170,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z566 4),Z3794,Z7185,(R u4 Z566 4)⟩,⟨(R u57 Z1242 57),(R (R Z4755 u78 78) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2040,(R Z5347 u96 96),Z2040,Z2040⟩,⟨Z2892,(R Z6489 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z729,(R Z4031 u78 78),(R Z7349 u110 110),Z729⟩,⟨(R u30 Z1448 30),(R Z4856 u78 78),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z5604 u96 96),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u121 Z3039 121),(R Z6760 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3066,Z6768,(R u1 Z5 1)⟩,⟨Z734,(R Z4037 u78 78),(R Z7382 u64 64),Z734⟩,⟨Z1487,(R Z4872 u78 78),Z1487,Z1487⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z5620 u96 96),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩⟩,⟨⟨(R u68 Z172 68),Z3317,(R Z6916 u64 64),(R u68 Z172 68)⟩,⟨Z908,Z4291,Z7501,Z908⟩,⟨(R u65 Z1698 65),Z5043,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2599,Z5862,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z352 4),Z3586,(R (R Z7033 u64 64) u110 110),(R u4 Z352 4)⟩,⟨Z1105,Z4548,Z7800,Z1105⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5186,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2738 117),Z6202,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3806,Z7191,(R u68 Z583 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4763 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2055 u48 48),Z5354,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2897,Z6510,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3093,Z6797,(R u65 Z25 65)⟩,⟨Z750,Z4088,(R Z7419 u110 110),Z750⟩,⟨(R u30 Z1512 30),(R Z4901 u78 78),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u112 (R u109 Z2429 109) 112),(R Z5649 u96 96),(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3382,Z6939,(R u65 Z218 65)⟩,⟨(R u91 Z958 91),Z4413,Z7637,(R u91 Z958 91)⟩,⟨Z1770,Z5069,Z1770,Z1770⟩,⟨Z2658,Z5982,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z398 1),Z3642,Z7069,(R u1 Z398 1)⟩,⟨Z1146,Z4679,Z7825,Z1146⟩,⟨Z1963,Z5223,Z1963,Z1963⟩,⟨(R u53 Z2759 53),Z6274,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u109 Z645 109),Z3868,(R Z7234 u110 110),(R u109 Z645 109)⟩,⟨(R Z1337 u94 94),(R Z4783 u78 78),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u106 Z2178 106),Z5417,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2916 57),Z6642,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u30 Z3178 30),(R Z6868 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z781 u48 48),Z4168,Z7442,(R Z781 u48 48)⟩,⟨Z1562,(R Z4939 u96 96),Z1562,Z1562⟩,⟨Z2445,Z5703,Z2445,Z2445⟩⟩,⟨⟨(R Z279 u78 78),Z3430,(R Z6978 u110 110),(R Z279 u78 78)⟩,⟨(R u68 Z1004 68),(R Z4454 u96 96),Z7667,(R u68 Z1004 68)⟩,⟨Z1814,Z5111,Z1814,Z1814⟩,⟨Z2678,Z6050,Z2678,Z2678⟩⟩,⟨⟨(R u106 Z476 106),Z3692,(R Z7117 u64 64),(R u106 Z476 106)⟩,⟨Z1177,Z4714,(R Z7847 u64 64),Z1177⟩,⟨Z1992,(R Z5246 u96 96),Z1992,Z1992⟩,⟨(R u53 Z2807 53),Z6342,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z667,Z3958,(R Z7277 u64 64),Z667⟩,⟨(R u91 Z1386 91),(R Z4820 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2210,Z5531,Z2210,Z2210⟩,⟨(R u57 Z2951 57),(R Z6710 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3244,Z6898,(R u4 Z154 4)⟩,⟨Z864,Z4245,(R Z7473 u64 64),Z864⟩,⟨(R Z1603 u96 96),(R Z4988 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z5752,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩⟩,⟨⟨Z323,Z3498,Z7013,Z323⟩,⟨(R u117 Z1059 117),Z4493,(R Z7717 u64 64),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),Z5135,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2704,Z6114,Z2704,Z2704⟩⟩,⟨⟨Z541,Z3754,Z7170,Z541⟩,⟨Z1208,(R Z4740 u78 78),Z1208,Z1208⟩,⟨Z2021,Z5309,Z2021,Z2021⟩,⟨(R u117 Z2846 117),Z6430,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z715,(R Z4004 u78 78),Z7296,Z715⟩,⟨(R Z1419 u27 27),(R Z4840 u78 78),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2252,(R Z5587 u96 96),Z2252,Z2252⟩,⟨(R u57 Z3002 57),Z6741,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3075 u64 64),Z6776,(R u1 Z11 1)⟩,⟨Z738,(R Z4041 u78 78),(R Z7387 u64 64),Z738⟩,⟨(R Z1499 u125 125),(R Z4889 u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2368,(R Z5624 u96 96),Z2368,Z2368⟩⟩,⟨⟨(R u1 Z176 1),Z3351,Z6923,(R u1 Z176 1)⟩,⟨Z916,Z4302,(R Z7521 u64 64),Z916⟩,⟨(R Z1734 u42 42),Z5049,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2608,Z5867,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z366 68),Z3603,Z7038,(R u68 Z366 68)⟩,⟨Z1118,Z4601,Z7806,Z1118⟩,⟨Z1924,Z5191,Z1924,Z1924⟩,⟨(R u117 Z2744 117),(R Z6218 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3828,Z7196,(R u68 Z590 68)⟩,⟨(R u121 Z1280 121),(R Z4767 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2061 112),Z5371,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2901,(R Z6530 u64 64),Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3098,Z6820,(R u65 Z29 65)⟩,⟨Z754,Z4108,Z7428,Z754⟩,⟨(R u30 Z1516 30),Z4907,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u112 Z2433 112),Z5657,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z248,Z3388,Z6943,Z248⟩,⟨(R u4 Z973 4),(R Z4422 u96 96),Z7641,(R u4 Z973 4)⟩,⟨Z1782,Z5074,Z1782,Z1782⟩,⟨Z2662,Z6002,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z418 65),Z3649,Z7075,(R u65 Z418 65)⟩,⟨Z1157,Z4686,(R Z7831 u64 64),Z1157⟩,⟨(R Z1972 u110 110),Z5231,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2763 53),Z6298,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u30 Z655 30),Z3876,Z7243,(R u30 Z655 30)⟩,⟨(R u91 Z1368 91),(R Z4788 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),(R Z5515 u96 96),(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨(R u57 Z2929 57),(R Z6658 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z3207 u94 94) u110 110) u125 125),(R Z6873 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u112 Z791 112),Z4177,Z7456,(R u112 Z791 112)⟩,⟨Z1569,Z4951,Z1569,Z1569⟩,⟨(R u112 Z2486 112),Z5719,(R u112 Z2486 112),(R u112 Z2486 112)⟩⟩,⟨⟨Z290,Z3465,Z6985,Z290⟩,⟨(R u68 Z1012 68),(R Z4461 u96 96),Z7675,(R u68 Z1012 68)⟩,⟨Z1818,(R Z5115 u96 96),Z1818,Z1818⟩,⟨Z2683,Z6070,Z2683,Z2683⟩⟩,⟨⟨Z500,Z3725,(R Z7141 u110 110),Z500⟩,⟨Z1181,Z4721,Z1181,Z1181⟩,⟨Z2003,Z5266,Z2003,Z2003⟩,⟨(R u53 Z2817 53),Z6358,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u30 Z671 30),(R Z3980 u78 78),Z7281,(R u30 Z671 30)⟩,⟨(R u91 Z1390 91),(R Z4824 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2223,Z5541,Z2223,Z2223⟩,⟨(R u121 Z2974 121),Z6716,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3260 u125 125),Z6902,(R u68 Z160 68)⟩,⟨Z882,Z4252,Z7477,Z882⟩,⟨Z1611,Z5000,Z1611,Z1611⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5812,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z330,Z3506,Z7020,Z330⟩,⟨(R u117 Z1067 117),Z4505,(R (R Z7729 u64 64) u110 110),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),Z5143,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2709,Z6134,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z554 4),Z3776,Z7176,(R u4 Z554 4)⟩,⟨Z1221,(R Z4747 u78 78),Z1221,Z1221⟩,⟨Z2026,Z5328,Z2026,Z2026⟩,⟨Z2859,Z6462,Z2859,Z2859⟩⟩,⟨⟨Z719,(R Z4014 u78 78),Z7301,Z719⟩,⟨(R u91 Z1424 91),(R Z4846 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z5594 u96 96),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z3026 121),(R Z6747 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3084,Z6784,(R u1 Z15 1)⟩,⟨Z742,(R Z4048 u78 78),(R (R Z7394 u64 64) u110 110),Z742⟩,⟨(R u30 Z1504 30),(R Z4893 u78 78),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2418,(R Z5641 u96 96),Z2418,Z2418⟩⟩,⟨⟨(R u1 Z186 1),Z3357,(R Z6928 u110 110),(R u1 Z186 1)⟩,⟨(R Z941 u27 27),Z4308,Z7572,(R Z941 u27 27)⟩,⟨(R u106 Z1743 106),Z5056,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2613,Z5872,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z373 68),Z3619,(R Z7049 u110 110),(R u68 Z373 68)⟩,⟨(R Z1126 u94 94),Z4610,(R (R Z7814 u64 64) u110 110),(R Z1126 u94 94)⟩,⟨Z1939,Z5196,Z1939,Z1939⟩,⟨(R u117 Z2751 117),Z6234,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z620,Z3837,Z7200,Z620⟩,⟨Z1302,(R Z4772 u78 78),Z1302,Z1302⟩,⟨(R u112 Z2070 112),Z5407,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2905,Z6602,Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3102,Z6831,(R u65 Z33 65)⟩,⟨Z759,Z4116,Z7432,Z759⟩,⟨(R u30 Z1520 30),Z4919,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u112 Z2437 112),Z5678,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z253,Z3417,(R Z6958 u64 64),Z253⟩,⟨(R u4 Z982 4),(R Z4433 u96 96),Z7654,(R u4 Z982 4)⟩,⟨Z1790,Z5085,Z1790,Z1790⟩,⟨Z2667,Z6018,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z430 65),Z3675,Z7079,(R u65 Z430 65)⟩,⟨Z1163,Z4695,(R Z7836 u64 64),Z1163⟩,⟨Z1977,(R Z5235 u96 96),Z1977,Z1977⟩,⟨(R u117 Z2783 117),Z6307,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z659,Z3882,(R Z7261 u110 110),Z659⟩,⟨(R u91 Z1374 91),(R Z4795 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2191,(R Z5519 u96 96),Z2191,Z2191⟩,⟨(R u121 Z2936 121),(R Z6674 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3230,(R Z6879 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u1 Z814 1),Z4186,Z7462,(R u1 Z814 1)⟩,⟨(R u91 Z1592 91),Z4977,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 Z2490 112),Z5723,(R u112 Z2490 112),(R u112 Z2490 112)⟩⟩,⟨⟨Z302,Z3472,(R Z6991 u64 64),Z302⟩,⟨Z1023,(R Z4466 u96 96),(R (R Z7684 u64 64) u110 110),Z1023⟩,⟨(R u4 Z1828 4),(R Z5122 u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2693,(R Z6086 u110 110),Z2693,Z2693⟩⟩,⟨⟨(R Z517 u27 27),Z3730,(R Z7159 u110 110),(R Z517 u27 27)⟩,⟨Z1186,Z4730,Z1186,Z1186⟩,⟨Z2009,Z5299,Z2009,Z2009⟩,⟨(R u53 Z2822 53),(R Z6386 u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z707,(R Z3986 u78 78),(R Z7286 u64 64),Z707⟩,⟨Z1394,(R (R Z4829 u78 78) u96 96),Z1394,Z1394⟩,⟨Z2235,Z5558,Z2235,Z2235⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6728,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3295,Z6908,(R u68 Z164 68)⟩,⟨Z891,(R Z4264 u96 96),Z7481,Z891⟩,⟨(R u30 Z1618 30),Z5010,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5853,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3545,Z7024,(R u4 Z335 4)⟩,⟨(R u30 Z1081 30),Z4520,Z7784,(R u30 Z1081 30)⟩,⟨(R u68 Z1864 68),Z5160,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2715,(R Z6154 u110 110),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z561 4),Z3786,Z7181,(R u4 Z561 4)⟩,⟨(R Z1232 u96 96),(R Z4751 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2030,(R Z5341 u96 96),Z2030,Z2030⟩,⟨(R Z2883 u64 64),(R Z6478 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z724,(R Z4027 u78 78),Z7305,Z724⟩,⟨Z1436,(R Z4853 u78 78),Z1436,Z1436⟩,⟨(R u112 Z2275 112),(R Z5599 u96 96),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3036 121),Z6756,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3089,(R Z6789 u110 110),(R u65 Z21 65)⟩,⟨Z746,(R Z4072 u96 96),Z7399,Z746⟩,⟨(R u30 Z1508 30),(R Z4897 u78 78),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z5645 u96 96),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩⟩,⟨⟨(R u65 Z208 65),Z3375,Z6934,(R u65 Z208 65)⟩,⟨Z950,(R Z4372 u96 96),Z7586,Z950⟩,⟨(R u106 Z1752 106),Z5061,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2639,Z5966,Z2639,Z2639⟩⟩,⟨⟨Z384,Z3635,(R Z7064 u110 110),Z384⟩,⟨Z1132,Z4673,(R Z7819 u110 110),Z1132⟩,⟨Z1949,Z5205,Z1949,Z1949⟩,⟨(R u53 Z2755 53),Z6250,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z639,Z3860,Z7220,Z639⟩,⟨Z1322,(R Z4779 u78 78),Z1322,Z1322⟩,⟨(R u112 Z2076 112),Z5412,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2909,(R Z6626 u64 64),Z2909,Z2909⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 (R u53 Z3116 53) 57),Z6853,(R u4 (R u1 Z37 1) 4)⟩,⟨Z770,Z4136,Z7438,Z770⟩,⟨Z1555,Z4925,Z1555,Z1555⟩,⟨(R u109 Z2441 109),Z5696,(R u109 Z2441 109),(R u109 Z2441 109)⟩⟩,⟨⟨Z270,Z3424,Z6971,Z270⟩,⟨(R u4 Z989 4),(R Z4449 u96 96),Z7658,(R u4 Z989 4)⟩,⟨Z1803,Z5103,Z1803,Z1803⟩,⟨Z2671,Z6034,Z2671,Z2671⟩⟩,⟨⟨(R Z462 u42 42),Z3686,(R Z7103 u110 110),(R Z462 u42 42)⟩,⟨Z1169,Z4705,Z7840,Z1169⟩,⟨Z1982,(R Z5242 u96 96),Z1982,Z1982⟩,⟨(R u117 Z2787 117),Z6326,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z663,Z3886,(R Z7268 u110 110),Z663⟩,⟨(R u91 Z1379 91),(R (R Z4813 u78 78) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2198,Z5526,Z2198,Z2198⟩,⟨Z2946,(R Z6690 u110 110),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3235 u64 64),Z6884,(R u4 Z149 4)⟩,⟨(R u65 Z843 65),(R Z4201 u96 96),Z7469,(R u65 Z843 65)⟩,⟨(R u91 Z1596 91),(R Z4982 u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u112 Z2500 112),Z5746,(R u112 Z2500 112),(R u112 Z2500 112)⟩⟩,⟨⟨Z307,Z3491,Z7006,Z307⟩,⟨Z1044,Z4472,(R Z7704 u64 64),Z1044⟩,⟨(R u4 Z1836 4),(R Z5126 u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2698,(R Z6098 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u91 Z531 91),Z3746,(R Z7166 u64 64),(R u91 Z531 91)⟩,⟨Z1203,(R Z4735 u78 78),Z1203,Z1203⟩,⟨Z2014,Z5303,Z2014,Z2014⟩,⟨(R u117 Z2836 117),Z6406,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z711,(R Z3996 u78 78),Z7290,Z711⟩,⟨Z1413,(R (R Z4835 u78 78) u96 96),Z1413,Z1413⟩,⟨(R Z2239 u105 105),Z5583,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6733,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u112 Z3302 112),Z6912,(R u68 Z168 68)⟩,⟨Z899,Z4278,(R (R Z7485 u64 64) u110 110),Z899⟩,⟨Z1659,Z5026,Z1659,Z1659⟩,⟨Z2582,Z5858,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z345 4),Z3550,Z7028,(R u4 Z345 4)⟩,⟨(R u30 Z1090 30),Z4540,(R (R Z7793 u64 64) u110 110),(R u30 Z1090 30)⟩,⟨(R u117 Z1903 117),Z5181,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),Z6174,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3799,Z7186,(R u68 Z574 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4756 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2051 u48 48),(R Z5348 u96 96),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2893,(R Z6490 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z730,(R Z4032 u78 78),(R Z7352 u64 64),Z730⟩,⟨(R u30 Z1449 30),(R Z4857 u78 78),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u106 Z2282 106),(R Z5605 u96 96),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6761,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3072,Z6770,(R u1 Z6 1)⟩,⟨Z735,(R Z4038 u78 78),(R Z7384 u110 110),Z735⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4873 u78 78),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5621 u96 96),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩⟩,⟨⟨(R u68 Z173 68),Z3331,Z6917,(R u68 Z173 68)⟩,⟨Z911,Z4297,Z7503,Z911⟩,⟨(R Z1706 u105 105),Z5044,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2601,Z5864,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z353 4),Z3589,Z7034,(R u4 Z353 4)⟩,⟨Z1108,Z4550,Z7801,Z1108⟩,⟨(R u117 Z1913 117),Z5187,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2740 117),Z6206,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3823,Z7193,(R u68 Z586 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4764 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2056 u48 48),Z5361,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2898,Z6514,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3095,(R Z6802 u110 110),(R u65 Z26 65)⟩,⟨Z751,Z4100,Z7421,Z751⟩,⟨(R u30 Z1513 30),(R Z4902 u78 78),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u112 (R u109 Z2430 109) 112),(R Z5650 u96 96),(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3384,Z6940,(R u65 Z219 65)⟩,⟨(R u91 Z961 91),Z4414,Z7638,(R u91 Z961 91)⟩,⟨Z1771,Z5070,Z1771,Z1771⟩,⟨Z2659,Z5986,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z401 1),Z3644,Z7070,(R u1 Z401 1)⟩,⟨Z1151,Z4682,(R Z7826 u64 64),Z1151⟩,⟨Z1966,Z5224,Z1966,Z1966⟩,⟨(R u53 Z2760 53),Z6286,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z646 u78 78),Z3873,Z7235,(R Z646 u78 78)⟩,⟨Z1338,(R Z4785 u78 78),Z1338,Z1338⟩,⟨(R u106 Z2182 106),(R Z5509 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2917 57),Z6646,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3179 u64 64),(R Z6870 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z782 u48 48),Z4169,(R Z7443 u64 64),(R Z782 u48 48)⟩,⟨Z1563,Z4941,Z1563,Z1563⟩,⟨Z2446,Z5704,Z2446,Z2446⟩⟩,⟨⟨(R Z280 u78 78),Z3441,Z6979,(R Z280 u78 78)⟩,⟨(R u68 Z1006 68),(R Z4457 u96 96),Z7670,(R u68 Z1006 68)⟩,⟨Z1815,Z5112,Z1815,Z1815⟩,⟨Z2679,Z6054,Z2679,Z2679⟩⟩,⟨⟨(R u106 Z482 106),Z3694,Z7122,(R u106 Z482 106)⟩,⟨Z1178,Z4716,(R Z7848 u64 64),Z1178⟩,⟨Z1995,Z5254,Z1995,Z1995⟩,⟨(R u53 Z2808 53),(R Z6346 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u30 Z668 30),(R Z3976 u78 78),Z7278,(R u30 Z668 30)⟩,⟨(R u91 Z1387 91),(R Z4821 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2220,Z5533,Z2220,Z2220⟩,⟨(R u57 Z2953 57),Z6713,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3247,Z6899,(R u4 Z155 4)⟩,⟨Z871,Z4246,Z7474,Z871⟩,⟨(R u30 Z1607 30),(R Z4989 u96 96),(R u30 Z1607 30),(R u30 Z1607 30)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z5804,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩⟩,⟨⟨Z327,Z3501,(R Z7015 u64 64),Z327⟩,⟨(R u117 Z1062 117),Z4496,Z7720,(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),Z5136,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2705,Z6118,Z2705,Z2705⟩⟩,⟨⟨Z546,Z3756,(R Z7171 u64 64),Z546⟩,⟨Z1209,(R Z4742 u78 78),Z1209,Z1209⟩,⟨Z2023,Z5310,Z2023,Z2023⟩,⟨(R u117 Z2847 117),(R Z6434 u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z716,(R Z4005 u78 78),Z7298,Z716⟩,⟨Z1420,(R Z4843 u78 78),Z1420,Z1420⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z5589 u96 96),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z3010 57),(R Z6744 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3077 u64 64),(R Z6778 u64 64),(R u1 Z12 1)⟩,⟨Z739,(R Z4042 u78 78),(R Z7388 u110 110),Z739⟩,⟨(R u30 Z1501 30),(R Z4890 u78 78),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R (R (R Z2370 u42 42) u45 45) u48 48),(R Z5638 u96 96),(R (R (R Z2370 u42 42) u45 45) u48 48),(R (R (R Z2370 u42 42) u45 45) u48 48)⟩⟩,⟨⟨(R u1 Z180 1),Z3352,Z6924,(R u1 Z180 1)⟩,⟨Z917,Z4303,(R Z7560 u64 64),Z917⟩,⟨Z1735,Z5052,Z1735,Z1735⟩,⟨Z2609,Z5868,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z367 68),Z3613,Z7042,(R u68 Z367 68)⟩,⟨(R Z1123 u94 94),Z4604,(R Z7807 u64 64),(R Z1123 u94 94)⟩,⟨Z1935,Z5192,Z1935,Z1935⟩,⟨(R u117 Z2745 117),Z6222,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3829,Z7197,(R u68 Z592 68)⟩,⟨Z1288,(R Z4768 u78 78),Z1288,Z1288⟩,⟨(R u112 Z2064 112),Z5403,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2902,Z6578,Z2902,Z2902⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3099,Z6823,(R u65 Z30 65)⟩,⟨Z756,Z4112,Z7429,Z756⟩,⟨(R u30 Z1517 30),(R Z4908 u96 96),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u112 Z2434 112),Z5658,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z249,Z3412,Z6944,Z249⟩,⟨(R u4 Z976 4),(R Z4425 u96 96),(R Z7642 u64 64),(R u4 Z976 4)⟩,⟨Z1787,(R Z5075 u96 96),Z1787,Z1787⟩,⟨Z2663,Z6006,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z421 65),Z3651,Z7076,(R u65 Z421 65)⟩,⟨Z1158,Z4690,(R Z7832 u64 64),Z1158⟩,⟨(R Z1974 u110 110),Z5232,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2780 117),Z6302,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z656,Z3877,(R Z7244 u110 110),Z656⟩,⟨(R u91 Z1370 91),(R Z4790 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z5516 u96 96),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u121 Z2930 121),Z6662,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z3208 u94 94) u110 110) u125 125),(R Z6874 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u112 Z793 112),Z4178,(R Z7457 u110 110),(R u112 Z793 112)⟩,⟨Z1573,(R Z4966 u96 96),Z1573,Z1573⟩,⟨(R u112 Z2487 112),Z5720,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z295,Z3469,Z6986,Z295⟩,⟨(R u68 Z1013 68),(R Z4462 u96 96),(R Z7677 u64 64),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),(R Z5116 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,Z6074,Z2684,Z2684⟩⟩,⟨⟨Z506,Z3726,Z7150,Z506⟩,⟨Z1182,Z4722,Z1182,Z1182⟩,⟨Z2004,Z5282,Z2004,Z2004⟩,⟨(R u53 Z2818 53),Z6374,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u30 Z672 30),(R Z3982 u78 78),(R Z7282 u64 64),(R u30 Z672 30)⟩,⟨(R u91 Z1391 91),(R Z4825 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2224,Z5555,Z2224,Z2224⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6722,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3263 u125 125),Z6904,(R u68 Z161 68)⟩,⟨Z885,Z4258,(R Z7478 u64 64),Z885⟩,⟨Z1612,Z5007,Z1612,Z1612⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5813,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z332,Z3524,(R Z7021 u64 64),Z332⟩,⟨(R u117 Z1069 117),Z4506,Z7776,(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),Z5145,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2710,Z6138,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z555 4),Z3778,Z7177,(R u4 Z555 4)⟩,⟨Z1224,(R Z4748 u78 78),Z1224,Z1224⟩,⟨Z2027,Z5336,Z2027,Z2027⟩,⟨Z2878,Z6466,Z2878,Z2878⟩⟩,⟨⟨Z720,(R Z4016 u78 78),Z7302,Z720⟩,⟨(R u91 Z1429 91),(R Z4847 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z5595 u96 96),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 Z3027 121),Z6748,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3085,Z6786,(R u1 Z16 1)⟩,⟨Z743,Z4058,Z7395,Z743⟩,⟨(R u30 Z1505 30),(R Z4894 u78 78),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2419,(R Z5642 u96 96),Z2419,Z2419⟩⟩,⟨⟨(R u65 Z202 65),Z3359,Z6929,(R u65 Z202 65)⟩,⟨(R Z942 u27 27),Z4310,Z7575,(R Z942 u27 27)⟩,⟨Z1744,Z5057,Z1744,Z1744⟩,⟨Z2623,Z5954,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z377 68),Z3627,Z7050,(R u68 Z377 68)⟩,⟨(R Z1127 u94 94),Z4612,(R Z7816 u64 64),(R Z1127 u94 94)⟩,⟨Z1942,Z5197,Z1942,Z1942⟩,⟨(R (R u117 Z2752 117) u125 125),Z6238,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z621 u45 45),Z3854,(R Z7201 u64 64),(R Z621 u45 45)⟩,⟨(R u30 Z1305 30),(R Z4773 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u112 Z2071 112),Z5408,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2906,Z6606,Z2906,Z2906⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3103,Z6833,(R u65 Z34 65)⟩,⟨Z761,Z4118,(R Z7433 u64 64),Z761⟩,⟨(R u30 Z1521 30),Z4920,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2438 109),Z5693,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨Z254,Z3418,Z6960,Z254⟩,⟨(R u4 Z984 4),(R Z4436 u96 96),Z7655,(R u4 Z984 4)⟩,⟨Z1797,Z5086,Z1797,Z1797⟩,⟨Z2668,Z6022,Z2668,Z2668⟩⟩,⟨⟨(R Z436 u105 105),Z3680,Z7080,(R Z436 u105 105)⟩,⟨Z1164,Z4697,(R Z7837 u110 110),Z1164⟩,⟨Z1978,(R Z5236 u96 96),Z1978,Z1978⟩,⟨(R u117 Z2784 117),Z6314,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u30 Z660 30),Z3883,Z7262,(R u30 Z660 30)⟩,⟨(R u91 Z1375 91),(R Z4796 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2193,(R Z5520 u96 96),Z2193,Z2193⟩,⟨(R u121 Z2938 121),Z6678,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3232 u64 64),(R (R Z6880 u64 64) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u1 Z823 1),Z4189,Z7463,(R u1 Z823 1)⟩,⟨Z1593,Z4978,Z1593,Z1593⟩,⟨(R u112 Z2497 112),Z5739,(R u112 Z2497 112),(R u112 Z2497 112)⟩⟩,⟨⟨Z303,Z3475,Z7002,Z303⟩,⟨(R u53 Z1027 53),(R Z4467 u96 96),(R Z7686 u64 64),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),(R Z5123 u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2694,Z6089,Z2694,Z2694⟩⟩,⟨⟨(R Z518 u27 27),Z3732,Z7161,(R Z518 u27 27)⟩,⟨Z1189,Z4732,Z1189,Z1189⟩,⟨Z2010,Z5300,Z2010,Z2010⟩,⟨(R u117 Z2833 117),Z6394,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z708,(R Z3988 u78 78),(R Z7287 u110 110),Z708⟩,⟨Z1407,(R (R Z4832 u78 78) u96 96),Z1407,Z1407⟩,⟨(R Z2236 u105 105),Z5575,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u121 Z2979 121),(R Z6730 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u112 Z3296 112),Z6909,(R u68 Z165 68)⟩,⟨Z892,Z4266,(R Z7482 u64 64),Z892⟩,⟨(R u30 Z1620 30),Z5023,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2560,Z5854,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z339 4),Z3546,Z7025,(R u4 Z339 4)⟩,⟨(R u30 Z1084 30),Z4530,Z7785,(R u30 Z1084 30)⟩,⟨Z1871,Z5163,Z1871,Z1871⟩,⟨Z2716,Z6162,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z563 4),Z3787,Z7182,(R u4 Z563 4)⟩,⟨(R Z1233 u96 96),(R Z4752 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2033,(R Z5343 u96 96),Z2033,Z2033⟩,⟨Z2890,Z6482,Z2890,Z2890⟩⟩,⟨⟨Z725,(R Z4028 u78 78),(R Z7306 u64 64),Z725⟩,⟨(R Z1446 u96 96),(R Z4854 u78 78),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z5602 u96 96),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u121 Z3037 121),Z6757,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3090,Z6790,(R u65 Z22 65)⟩,⟨Z747,Z4076,Z7400,Z747⟩,⟨(R u30 Z1509 30),(R Z4898 u78 78),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2424 u45 45) u48 48),(R Z5646 u96 96),(R (R Z2424 u45 45) u48 48),(R (R Z2424 u45 45) u48 48)⟩⟩,⟨⟨(R u65 Z212 65),Z3376,Z6935,(R u65 Z212 65)⟩,⟨(R u91 Z952 91),Z4374,(R Z7587 u64 64),(R u91 Z952 91)⟩,⟨(R u106 Z1755 106),Z5062,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2645,Z5970,Z2645,Z2645⟩⟩,⟨⟨Z387,Z3637,Z7065,Z387⟩,⟨Z1135,Z4674,Z7821,Z1135⟩,⟨Z1954,Z5206,Z1954,Z1954⟩,⟨(R u53 Z2756 53),Z6262,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u109 Z640 109),Z3861,(R Z7223 u110 110),(R u109 Z640 109)⟩,⟨Z1328,(R Z4780 u78 78),Z1328,Z1328⟩,⟨Z2079,Z5413,Z2079,Z2079⟩,⟨Z2910,Z6630,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 (R u53 Z3123 53) 57),Z6860,(R u4 (R u1 Z38 1) 4)⟩,⟨Z772,(R Z4137 u96 96),Z7439,Z772⟩,⟨Z1556,Z4926,Z1556,Z1556⟩,⟨(R u109 Z2442 109),Z5698,(R u109 Z2442 109),(R u109 Z2442 109)⟩⟩,⟨⟨(R Z275 u78 78),Z3425,Z6973,(R Z275 u78 78)⟩,⟨(R u4 Z990 4),(R Z4450 u96 96),(R Z7659 u64 64),(R u4 Z990 4)⟩,⟨Z1805,Z5104,Z1805,Z1805⟩,⟨Z2672,Z6038,Z2672,Z2672⟩⟩,⟨⟨(R Z464 u42 42),Z3689,(R Z7106 u64 64),(R Z464 u42 42)⟩,⟨Z1172,Z4706,(R Z7841 u64 64),Z1172⟩,⟨Z1984,(R Z5243 u96 96),Z1984,Z1984⟩,⟨(R u117 Z2788 117),Z6330,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u30 Z664 30),Z3930,Z7272,(R u30 Z664 30)⟩,⟨(R u91 Z1381 91),(R Z4814 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2199,Z5528,Z2199,Z2199⟩,⟨(R u57 Z2947 57),(R Z6694 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3237,Z6886,(R u4 Z151 4)⟩,⟨(R u65 Z845 65),Z4208,(R Z7470 u110 110),(R u65 Z845 65)⟩,⟨(R u91 Z1597 91),(R Z4985 u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z5748,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩⟩,⟨⟨Z310,Z3493,(R Z7008 u64 64),Z310⟩,⟨(R u117 Z1053 117),Z4478,Z7706,(R u117 Z1053 117)⟩,⟨(R u4 Z1837 4),Z5129,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2699,Z6102,Z2699,Z2699⟩⟩,⟨⟨Z532,Z3749,(R Z7167 u110 110),Z532⟩,⟨Z1204,(R Z4737 u78 78),Z1204,Z1204⟩,⟨Z2016,Z5304,Z2016,Z2016⟩,⟨(R u117 Z2843 117),Z6414,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z712,(R (R Z3997 u78 78) u96 96),(R Z7291 u64 64),Z712⟩,⟨(R Z1415 u27 27),(R (R Z4836 u78 78) u96 96),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R Z2241 u105 105),Z5584,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z2999,Z6734,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R u112 Z3304 112),(R Z6913 u110 110),(R u68 Z169 68)⟩,⟨Z901,Z4280,Z7486,Z901⟩,⟨(R u1 Z1663 1),Z5027,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2584,Z5859,Z2584,Z2584⟩⟩,⟨⟨(R u4 Z346 4),Z3582,(R Z7030 u64 64),(R u4 Z346 4)⟩,⟨(R u30 Z1093 30),Z4542,(R Z7795 u64 64),(R u30 Z1093 30)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5182,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2735 53),Z6178,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3801,(R Z7187 u64 64),(R u68 Z577 68)⟩,⟨(R u121 Z1268 121),(R Z4757 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2052 u48 48),(R Z5349 u96 96),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2894,(R Z6491 u64 64),Z2894,Z2894⟩⟩,⟨⟨Z731,(R Z4034 u78 78),(R Z7366 u110 110),Z731⟩,⟨(R u30 Z1450 30),(R Z4858 u78 78),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u106 Z2284 106),(R Z5606 u96 96),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6762,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3073 u64 64),Z6774,(R u1 Z8 1)⟩,⟨Z736,(R Z4039 u78 78),Z7385,Z736⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z4874 u78 78),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z5622 u96 96),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩⟩,⟨⟨(R u68 Z174 68),Z3339,Z6920,(R u68 Z174 68)⟩,⟨Z913,Z4298,(R Z7511 u64 64),Z913⟩,⟨Z1712,Z5045,Z1712,Z1712⟩,⟨Z2602,Z5865,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z361 68),Z3591,(R Z7035 u64 64),(R u68 Z361 68)⟩,⟨Z1114,Z4552,Z7803,Z1114⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5188,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2741 117),Z6210,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3826,Z7194,(R u68 Z587 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4765 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u112 Z2058 112),Z5364,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2899,(R Z6518 u110 110),Z2899,Z2899⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3096,(R Z6805 u64 64),(R u65 Z27 65)⟩,⟨Z752,Z4104,Z7423,Z752⟩,⟨(R u30 Z1514 30),(R Z4903 u78 78),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u112 (R u109 Z2431 109) 112),(R Z5651 u96 96),(R u112 (R u109 Z2431 109) 112),(R u112 (R u109 Z2431 109) 112)⟩⟩,⟨⟨Z225,Z3385,Z6941,Z225⟩,⟨Z966,Z4416,(R Z7639 u110 110),Z966⟩,⟨Z1773,Z5071,Z1773,Z1773⟩,⟨Z2660,Z5994,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z402 1),Z3645,Z7071,(R u1 Z402 1)⟩,⟨Z1153,Z4683,(R Z7827 u110 110),Z1153⟩,⟨Z1969,Z5226,Z1969,Z1969⟩,⟨(R u53 Z2761 53),(R Z6290 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z653,Z3874,(R Z7237 u64 64),Z653⟩,⟨(R Z1339 u94 94),(R (R Z4786 u78 78) u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),(R Z5510 u96 96),(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨(R u57 Z2920 57),(R Z6650 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3205 u110 110) u125 125),Z6871,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z783 u48 48),Z4174,Z7454,(R Z783 u48 48)⟩,⟨Z1567,Z4948,Z1567,Z1567⟩,⟨Z2447,Z5705,Z2447,Z2447⟩⟩,⟨⟨Z281,Z3445,Z6980,Z281⟩,⟨(R u68 Z1008 68),(R Z4459 u96 96),(R Z7672 u64 64),(R u68 Z1008 68)⟩,⟨Z1816,Z5113,Z1816,Z1816⟩,⟨Z2680,Z6058,Z2680,Z2680⟩⟩,⟨⟨(R Z487 u78 78),Z3696,Z7123,(R Z487 u78 78)⟩,⟨Z1179,Z4718,(R (R Z7851 u64 64) u110 110),Z1179⟩,⟨Z1998,Z5256,Z1998,Z1998⟩,⟨(R u53 Z2809 53),Z6350,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u30 Z669 30),(R Z3977 u78 78),(R Z7279 u110 110),(R u30 Z669 30)⟩,⟨(R u91 Z1388 91),(R Z4822 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2221,Z5538,Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z6714,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3258 u125 125),(R Z6900 u64 64),(R u4 Z156 4)⟩,⟨Z877,Z4248,(R Z7475 u110 110),Z877⟩,⟨(R u30 Z1608 30),(R Z4990 u96 96),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5808,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z328,Z3503,(R Z7018 u110 110),Z328⟩,⟨(R u117 Z1064 117),Z4498,(R Z7722 u64 64),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),Z5137,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2706,Z6122,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z548 4),Z3763,(R Z7172 u64 64),(R u4 Z548 4)⟩,⟨Z1211,(R Z4745 u78 78),Z1211,Z1211⟩,⟨Z2024,Z5312,Z2024,Z2024⟩,⟨(R u117 Z2848 117),Z6442,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z717,(R Z4006 u78 78),Z7299,Z717⟩,⟨(R u91 Z1422 91),(R Z4844 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2266 u42 42),(R Z5592 u96 96),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3011 57),Z6745,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3078 u64 64),Z6781,(R u1 Z13 1)⟩,⟨Z740,(R Z4044 u78 78),(R Z7391 u64 64),Z740⟩,⟨(R u30 Z1502 30),(R Z4891 u78 78),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z5639 u96 96),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩⟩,⟨⟨(R u1 Z181 1),Z3353,Z6925,(R u1 Z181 1)⟩,⟨(R Z938 u27 27),Z4305,(R Z7566 u64 64),(R Z938 u27 27)⟩,⟨(R Z1736 u42 42),Z5053,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2610,Z5869,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z371 68),Z3614,Z7044,(R u68 Z371 68)⟩,⟨(R Z1124 u94 94),Z4606,Z7810,(R Z1124 u94 94)⟩,⟨Z1937,Z5194,Z1937,Z1937⟩,⟨(R u117 Z2747 117),Z6226,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z595,Z3830,(R Z7198 u110 110),Z595⟩,⟨(R u30 Z1299 30),(R Z4770 u78 78),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u112 Z2065 112),Z5404,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2903,Z6582,Z2903,Z2903⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3100,(R Z6825 u110 110),(R u65 Z31 65)⟩,⟨Z757,Z4113,(R Z7430 u110 110),Z757⟩,⟨(R u30 Z1518 30),Z4915,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u112 Z2435 112),Z5660,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z250,Z3413,(R Z6945 u64 64),Z250⟩,⟨(R u4 Z978 4),(R Z4426 u96 96),Z7652,(R u4 Z978 4)⟩,⟨Z1788,Z5082,Z1788,Z1788⟩,⟨Z2665,Z6010,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z424 65),Z3671,Z7077,(R u65 Z424 65)⟩,⟨Z1160,Z4692,(R Z7833 u110 110),Z1160⟩,⟨(R Z1975 u110 110),Z5233,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2781 117),Z6305,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z657,Z3880,Z7245,Z657⟩,⟨(R u91 Z1372 91),(R Z4793 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),(R Z5517 u96 96),(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R u121 Z2932 121),Z6666,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z3209 u94 94) u110 110) u125 125),(R Z6877 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z805 u78 78) u96 96),Z4182,Z7458,(R (R Z805 u78 78) u96 96)⟩,⟨(R u91 Z1590 91),Z4967,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2488 112),Z5721,(R u112 Z2488 112),(R u112 Z2488 112)⟩⟩,⟨⟨Z296,Z3470,(R Z6988 u110 110),Z296⟩,⟨(R u68 Z1015 68),(R Z4464 u96 96),(R Z7681 u64 64),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),(R Z5118 u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,Z6078,Z2690,Z2690⟩⟩,⟨⟨(R Z514 u27 27),Z3727,(R Z7154 u110 110),(R Z514 u27 27)⟩,⟨Z1183,Z4726,Z1183,Z1183⟩,⟨Z2007,Z5283,Z2007,Z2007⟩,⟨(R u53 Z2820 53),Z6378,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z705,(R Z3984 u78 78),(R Z7283 u110 110),Z705⟩,⟨(R u91 Z1392 91),(R (R Z4826 u78 78) u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2225,Z5556,Z2225,Z2225⟩,⟨(R u121 Z2976 121),Z6724,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3291,Z6905,(R u68 Z162 68)⟩,⟨Z887,Z4260,(R Z7479 u110 110),Z887⟩,⟨Z1614,Z5008,Z1614,Z1614⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5814,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z333,Z3536,Z7022,Z333⟩,⟨Z1076,Z4508,Z7779,Z1076⟩,⟨(R u68 Z1862 68),Z5146,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2713,Z6142,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z557 4),Z3780,Z7179,(R u4 Z557 4)⟩,⟨(R Z1229 u96 96),(R Z4749 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2028,Z5338,Z2028,Z2028⟩,⟨(R Z2880 u64 64),Z6470,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z722,(R Z4025 u78 78),(R Z7303 u110 110),Z722⟩,⟨(R u91 Z1430 91),(R Z4848 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u106 Z2271 106),(R Z5596 u96 96),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3028 121),Z6749,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3086,Z6787,(R u1 Z18 1)⟩,⟨Z744,Z4068,(R Z7396 u64 64),Z744⟩,⟨(R u30 Z1506 30),(R Z4895 u78 78),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2420,(R Z5643 u96 96),Z2420,Z2420⟩⟩,⟨⟨(R u65 Z206 65),Z3372,Z6930,(R u65 Z206 65)⟩,⟨(R u91 Z945 91),Z4312,Z7576,(R u91 Z945 91)⟩,⟨(R u106 Z1746 106),Z5059,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2634,Z5958,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z378 68),Z3632,(R Z7052 u64 64),(R u68 Z378 68)⟩,⟨(R Z1128 u94 94),Z4613,(R Z7817 u64 64),(R Z1128 u94 94)⟩,⟨Z1945,Z5202,Z1945,Z1945⟩,⟨Z2753,Z6242,Z2753,Z2753⟩⟩,⟨⟨Z637,Z3858,(R Z7211 u110 110),Z637⟩,⟨Z1316,(R Z4775 u78 78),Z1316,Z1316⟩,⟨Z2072,Z5409,Z2072,Z2072⟩,⟨Z2907,(R Z6614 u110 110),Z2907,Z2907⟩⟩⟩,⟨⟨⟨Z35,Z3104,(R Z6835 u110 110),Z35⟩,⟨Z764,Z4120,Z7435,Z764⟩,⟨(R u30 Z1525 30),Z4923,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2439 109),Z5694,(R u109 Z2439 109),(R u109 Z2439 109)⟩⟩,⟨⟨Z257,Z3420,Z6964,Z257⟩,⟨(R u4 Z986 4),(R Z4445 u96 96),(R Z7656 u110 110),(R u4 Z986 4)⟩,⟨Z1799,Z5087,Z1799,Z1799⟩,⟨Z2669,(R Z6026 u64 64),Z2669,Z2669⟩⟩,⟨⟨Z440,Z3682,(R Z7081 u64 64),Z440⟩,⟨Z1165,Z4698,(R Z7838 u110 110),Z1165⟩,⟨Z1979,(R Z5238 u96 96),Z1979,Z1979⟩,⟨(R u117 Z2785 117),Z6318,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z661,Z3884,(R Z7264 u64 64),Z661⟩,⟨(R u91 Z1376 91),(R Z4797 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2194,Z5521,Z2194,Z2194⟩,⟨(R u121 Z2943 121),Z6682,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3233 u64 64),(R Z6882 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u1 Z825 1),Z4190,Z7466,(R u1 Z825 1)⟩,⟨Z1594,(R Z4979 u96 96),Z1594,Z1594⟩,⟨(R u112 Z2498 112),Z5740,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨Z304,Z3488,Z7003,Z304⟩,⟨(R u53 Z1032 53),(R Z4468 u96 96),(R Z7687 u64 64),(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),(R Z5124 u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2696,Z6090,Z2696,Z2696⟩⟩,⟨⟨Z526,Z3743,(R Z7162 u64 64),Z526⟩,⟨Z1191,(R Z4733 u78 78),Z1191,Z1191⟩,⟨Z2012,Z5301,Z2012,Z2012⟩,⟨(R u117 Z2834 117),(R Z6398 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z709,(R Z3993 u78 78),(R Z7288 u110 110),Z709⟩,⟨Z1409,(R (R Z4833 u78 78) u96 96),Z1409,Z1409⟩,⟨(R Z2237 u105 105),Z5579,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6731,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u112 Z3298 112),Z6910,(R u68 Z166 68)⟩,⟨Z895,Z4270,(R Z7483 u110 110),Z895⟩,⟨Z1623,Z5024,Z1623,Z1623⟩,⟨Z2576,Z5855,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z340 4),Z3547,(R Z7026 u64 64),(R u4 Z340 4)⟩,⟨(R u30 Z1087 30),Z4533,(R Z7786 u64 64),(R u30 Z1087 30)⟩,⟨(R u53 Z1874 53),Z5179,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2717,(R Z6166 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z564 4),Z3789,(R Z7184 u110 110),(R u4 Z564 4)⟩,⟨(R Z1234 u96 96),(R Z4754 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2034,(R Z5346 u96 96),Z2034,Z2034⟩,⟨Z2891,Z6486,Z2891,Z2891⟩⟩,⟨⟨Z728,(R Z4029 u78 78),(R Z7342 u64 64),Z728⟩,⟨Z1447,(R Z4855 u78 78),Z1447,Z1447⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z5603 u96 96),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6758,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3091,Z6791,(R u65 Z23 65)⟩,⟨Z748,Z4080,Z7412,Z748⟩,⟨(R u30 Z1510 30),(R Z4899 u78 78),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z5647 u96 96),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩⟩,⟨⟨(R u65 Z213 65),Z3378,Z6937,(R u65 Z213 65)⟩,⟨(R u91 Z954 91),Z4406,(R Z7628 u110 110),(R u91 Z954 91)⟩,⟨Z1761,Z5064,Z1761,Z1761⟩,⟨Z2647,Z5974,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z389 1),Z3639,(R Z7067 u64 64),(R u1 Z389 1)⟩,⟨Z1137,Z4676,(R Z7822 u64 64),Z1137⟩,⟨Z1957,Z5207,Z1957,Z1957⟩,⟨(R u53 Z2757 53),Z6266,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u109 Z641 109),Z3862,Z7227,(R u109 Z641 109)⟩,⟨(R Z1335 u94 94),(R Z4781 u78 78),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u106 Z2176 106),Z5414,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2911,Z6634,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3158,(R Z6862 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z779,(R Z4138 u96 96),(R Z7440 u110 110),Z779⟩,⟨Z1557,Z4935,Z1557,Z1557⟩,⟨(R u109 Z2443 109),Z5699,(R u109 Z2443 109),(R u109 Z2443 109)⟩⟩,⟨⟨(R Z276 u78 78),Z3427,Z6975,(R Z276 u78 78)⟩,⟨(R u68 Z999 68),(R Z4452 u96 96),Z7661,(R u68 Z999 68)⟩,⟨Z1808,Z5109,Z1808,Z1808⟩,⟨Z2675,Z6042,Z2675,Z2675⟩⟩,⟨⟨(R Z466 u42 42),Z3690,Z7109,(R Z466 u42 42)⟩,⟨Z1175,Z4708,(R Z7842 u64 64),Z1175⟩,⟨Z1986,(R Z5244 u96 96),Z1986,Z1986⟩,⟨(R u117 Z2789 117),(R Z6334 u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z665,Z3950,(R Z7274 u110 110),Z665⟩,⟨(R u91 Z1384 91),(R Z4815 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2204,Z5529,Z2204,Z2204⟩,⟨(R u57 Z2948 57),(R (R Z6698 u64 64) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3242,Z6892,(R u4 Z152 4)⟩,⟨(R u65 Z849 65),Z4236,Z7471,(R u65 Z849 65)⟩,⟨(R u91 Z1598 91),(R Z4986 u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z5749,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩⟩,⟨⟨Z321,Z3495,Z7009,Z321⟩,⟨(R u117 Z1056 117),Z4480,Z7712,(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),Z5132,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2700,Z6106,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z535 91),Z3750,(R Z7168 u110 110),(R u91 Z535 91)⟩,⟨Z1205,(R (R Z4738 u78 78) u96 96),Z1205,Z1205⟩,⟨Z2018,Z5305,Z2018,Z2018⟩,⟨(R u117 Z2844 117),Z6422,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z713,(R (R Z4000 u78 78) u96 96),(R Z7292 u64 64),Z713⟩,⟨(R Z1416 u27 27),(R (R Z4837 u78 78) u96 96),(R Z1416 u27 27),(R Z1416 u27 27)⟩,⟨Z2242,Z5585,Z2242,Z2242⟩,⟨(R u57 Z3000 57),Z6737,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R u112 Z3307 112),Z6914,(R u68 Z170 68)⟩,⟨Z903,Z4289,(R Z7487 u64 64),Z903⟩,⟨Z1680,Z5028,Z1680,Z1680⟩,⟨Z2585,Z5860,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z347 4),Z3583,(R Z7031 u110 110),(R u4 Z347 4)⟩,⟨(R u30 Z1096 30),Z4545,(R Z7796 u64 64),(R u30 Z1096 30)⟩,⟨(R u117 Z1907 117),Z5183,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),Z6186,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3803,Z7189,(R u68 Z580 68)⟩,⟨(R u121 Z1270 121),(R Z4759 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2053,(R Z5350 u96 96),Z2053,Z2053⟩,⟨Z2895,Z6498,Z2895,Z2895⟩⟩,⟨⟨Z732,(R Z4035 u78 78),(R Z7369 u64 64),Z732⟩,⟨Z1473,(R Z4870 u78 78),Z1473,Z1473⟩,⟨(R u109 Z2336 109),(R Z5607 u96 96),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3052,(R Z6763 u64 64),Z3052,Z3052⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38748 ok38748)
