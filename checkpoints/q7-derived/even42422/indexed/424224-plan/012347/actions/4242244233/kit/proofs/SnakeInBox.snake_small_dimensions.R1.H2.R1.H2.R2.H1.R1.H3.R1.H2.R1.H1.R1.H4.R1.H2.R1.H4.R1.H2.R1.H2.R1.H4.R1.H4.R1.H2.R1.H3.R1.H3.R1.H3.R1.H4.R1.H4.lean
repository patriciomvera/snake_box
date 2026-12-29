import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34011 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 6886012573489609790) (lf 8598063384919060) (lf 3589)) (node (lf 5263726381305709572) (lf 13426112888876) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 65896123) (lf 12527377345560) (lf 65896123) (lf 65896123)) (node (lf 56988313) (lf 13768086032436) (lf 56988313) (lf 56988313))) (node (node (lf 20573393541) (lf 202023) (lf 20573393541) (lf 20573393541)) (node (lf 6588487205) (lf 17344739735628) (lf 6588487205) (lf 6588487205)) (node (lf 34275679903) (lf 8878440194268190) (lf 34275679903) (lf 34275679903)) (node (lf 28627557) (lf 8950875086690368) (lf 28627557) (lf 28627557))) (node (node (lf 27829026447) (lf 211285) (lf 27829026447) (lf 27829026447)) (node (lf 32128196263) (lf 7470925982226448) (lf 32128196263) (lf 32128196263)) (node (lf 104011) (lf 8878304097490984) (lf 104011) (lf 104011)) (node (lf 66444011) (lf 5850382196022280) (lf 66444011) (lf 66444011))) (node (node (lf 41759383) (lf 219519) (lf 41759383) (lf 41759383)) (node (lf 92725) (lf 17474107535376) (lf 92725) (lf 92725)) (node (lf 54894225) (lf 13217256472620) (lf 54894225) (lf 54894225)) (node (lf 15729994293) (lf 8174063136557068) (lf 15729994293) (lf 15729994293)))) (node (node (node (lf 71303) (lf 17346916929) (lf 7330053738222628) (lf 71303)) (node (lf 5298136284355380230) (lf 17343526271022) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 66421421) (lf 8879676339552280) (lf 66421421) (lf 66421421)) (node (lf 104091) (lf 8949636793922614) (lf 104091) (lf 104091))) (node (node (lf 11278859) (lf 202035) (lf 11278859) (lf 11278859)) (node (lf 23264578189) (lf 34142485624) (lf 23264578189) (lf 23264578189)) (node (lf 131777) (lf 7260508821941278) (lf 131777) (lf 131777)) (node (lf 62245541) (lf 8880644854684744) (lf 62245541) (lf 62245541))) (node (node (lf 10876099081) (lf 218459) (lf 10876099081) (lf 10876099081)) (node (lf 6588486161) (lf 7190000759236624) (lf 6588486161) (lf 6588486161)) (node (lf 5984022775292528652) (lf 7261197358891048) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 66969319) (lf 6203875186985992) (lf 66969319) (lf 66969319))) (node (node (lf 15899) (lf 26210267152) (lf 15899) (lf 15899)) (node (lf 47532693) (lf 6063277284020248) (lf 47532693) (lf 47532693)) (node (lf 124627) (lf 8881053413451820) (lf 124627) (lf 124627)) (node (lf 31780455) (lf 8597100238495756) (lf 31780455) (lf 31780455)))) (node (node (node (lf 9710085) (lf 205711) (lf 6697147621204006) (lf 9710085)) (node (lf 14105727527) (lf 13426116558906) (lf 14105727527) (lf 14105727527)) (node (lf 8740691487) (lf 8951007156935704) (lf 8740691487) (lf 8740691487)) (node (lf 65119) (lf 8951423500331062) (lf 65119) (lf 65119))) (node (node (lf 10346570253) (lf 201023) (lf 10346570253) (lf 10346570253)) (node (lf 6589011471) (lf 8876926486720528) (lf 6589011471) (lf 6589011471)) (node (lf 8036632797480068) (lf 13215377424414) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 119401) (lf 17482160599116) (lf 119401) (lf 119401))) (node (node (lf 75283) (lf 209261) (lf 75283) (lf 75283)) (node (lf 50684589) (lf 7049675586696208) (lf 50684589) (lf 50684589)) (node (lf 8318657665534092) (lf 6556273498151980) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 67492585) (lf 8386955540200456) (lf 67492585) (lf 67492585))) (node (node (lf 21381065870) (lf 20432569880) (lf 21381065870) (lf 21381065870)) (node (lf 48064151) (lf 7259820821862424) (lf 48064151) (lf 48064151)) (node (lf 45651) (lf 12805208044590) (lf 45651) (lf 45651)) (node (lf 13238136269230168) (lf 5992632319232014) (lf 13238136269230168) (lf 13238136269230168)))) (node (node (node (lf 18632199) (lf 220445) (lf 8389846321647658) (lf 18632199)) (node (lf 87595) (lf 14594751899712) (lf 87595) (lf 87595)) (node (lf 25954186911) (lf 6415396690745374) (lf 25954186911) (lf 25954186911)) (node (lf 118501) (lf 8880642975636538) (lf 118501) (lf 118501))) (node (node (lf 10611335695) (lf 214345) (lf 10611335695) (lf 10611335695)) (node (lf 25682075307) (lf 6063276210278416) (lf 25682075307) (lf 25682075307)) (node (lf 10890807817) (lf 14589766969374) (lf 10890807817) (lf 10890807817)) (node (lf 62248619) (lf 14313537183764) (lf 62248619) (lf 62248619))) (node (node (lf 28628560531) (lf 217465) (lf 28628560531) (lf 28628560531)) (node (lf 5516420680164066322) (lf 13763254194192) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 16383207115918) (lf 8949223134881836) (lf 16383207115918) (lf 16383207115918)) (node (lf 64875251) (lf 8172551308057612) (lf 64875251) (lf 64875251))) (node (node (lf 18979) (lf 14594742986782) (lf 18979) (lf 18979)) (node (lf 50686617) (lf 6415945641256984) (lf 50686617) (lf 50686617)) (node (lf 126663) (lf 7190143030029364) (lf 126663) (lf 126663)) (node (lf 13378874296035420) (lf 8388193296097294) (lf 13378874296035420) (lf 13378874296035420))))) (node (node (node (node (lf 5639) (lf 34560929471) (lf 9020688169994260) (lf 5639)) (node (lf 30780246661) (lf 14182429793324) (lf 30780246661) (lf 30780246661)) (node (lf 49108635) (lf 7049676660438040) (lf 49108635) (lf 49108635)) (node (lf 42523) (lf 14042963941428) (lf 42523) (lf 42523))) (node (node (lf 22722978441) (lf 199979) (lf 22722978441) (lf 22722978441)) (node (lf 14641550885) (lf 27700031566) (lf 14641550885) (lf 14641550885)) (node (lf 8950050334530718) (lf 6767790170073118) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 30726757) (lf 8951012525644864) (lf 30726757) (lf 30726757))) (node (node (lf 7259959083474570) (lf 218453) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8385998717799566) (lf 6345163505949712) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 54367883) (lf 11979769011240) (lf 54367883) (lf 54367883)) (node (lf 62245549) (lf 7328125834763272) (lf 62245549) (lf 62245549))) (node (node (lf 48049811) (lf 10464705392656) (lf 48049811) (lf 48049811)) (node (lf 15717386773) (lf 6132958833949720) (lf 15717386773) (lf 15717386773)) (node (lf 107213) (lf 7261747651579948) (lf 107213) (lf 107213)) (node (lf 34021435061) (lf 6907563170876428) (lf 34021435061) (lf 34021435061)))) (node (node (node (lf 75403) (lf 131839) (lf 6697147352768548) (lf 75403)) (node (lf 5299825684776764422) (lf 14592710313524) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 33873294516) (lf 7472851201331224) (lf 33873294516) (lf 33873294516)) (node (lf 24422989) (lf 7472305472045110) (lf 24422989) (lf 24422989))) (node (node (lf 19682827) (lf 219445) (lf 19682827) (lf 19682827)) (node (lf 31855040141) (lf 5921439209238544) (lf 31855040141) (lf 31855040141)) (node (lf 104131) (lf 8949358694788126) (lf 104131) (lf 104131)) (node (lf 8601235784829092) (lf 8951425916250184) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 4902734445166467080) (lf 197987) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 10700453750265872) (lf 8878850632083472) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 31863445189) (lf 8950047231737896) (lf 31863445189) (lf 31863445189)) (node (lf 66969263) (lf 8385306272746504) (lf 66969263) (lf 66969263))) (node (node (lf 41760395) (lf 11222520970264) (lf 41760395) (lf 41760395)) (node (lf 64318117) (lf 7189177199251480) (lf 64318117) (lf 64318117)) (node (lf 6128983214411523140) (lf 8954170937243692) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 31247927) (lf 7331837223405580) (lf 31247927) (lf 31247927)))) (node (node (node (lf 43324037) (lf 206093) (lf 7331840713066534) (lf 43324037)) (node (lf 14103628297) (lf 14594750326842) (lf 14103628297) (lf 14103628297)) (node (lf 8471211551) (lf 17337741799448) (lf 8471211551) (lf 8471211551)) (node (lf 67221720) (lf 7472306008916026) (lf 67221720) (lf 67221720))) (node (node (lf 27552717451) (lf 211265) (lf 27552717451) (lf 27552717451)) (node (lf 14911036967) (lf 6132957760207888) (lf 14911036967) (lf 14911036967)) (node (lf 60658375) (lf 13765133242398) (lf 60658375) (lf 60658375)) (node (lf 12673603213496360) (lf 8951426721556558) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 47001235) (lf 205711) (lf 47001235) (lf 47001235)) (node (lf 50684561) (lf 12801181512720) (lf 50684561) (lf 50684561)) (node (lf 14919441935) (lf 7471067179277356) (lf 14919441935) (lf 14919441935)) (node (lf 67490513) (lf 8177086256685064) (lf 67490513) (lf 67490513))) (node (node (lf 13078081645710) (lf 17343520503832) (lf 13078081645710) (lf 13078081645710)) (node (lf 48058007) (lf 8948670694709272) (lf 48058007) (lf 48058007)) (node (lf 42567) (lf 7261198164197422) (lf 42567) (lf 42567)) (node (lf 33355323) (lf 8385169639098382) (lf 33355323) (lf 33355323)))) (node (node (node (lf 52240007) (lf 217375) (lf 8601228238968880) (lf 52240007)) (node (lf 5370334616419582986) (lf 17480969944128) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25954180767) (lf 7189452882466846) (lf 25954180767) (lf 25954180767)) (node (lf 117411) (lf 17342305202234) (lf 117411) (lf 117411))) (node (node (lf 4866635141830415366) (lf 216397) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 23802498703) (lf 7470651104317456) (lf 23802498703) (lf 23802498703)) (node (lf 5911824443228325896) (lf 17475986583582) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65918635) (lf 12116929830950) (lf 65918635) (lf 65918635))) (node (node (lf 12389946041476) (lf 201607) (lf 12389946041476) (lf 12389946041476)) (node (lf 24609384083) (lf 7473125005498384) (lf 24609384083) (lf 24609384083)) (node (lf 10892384785) (lf 8878991829134380) (lf 10892384785) (lf 10892384785)) (node (lf 64874163) (lf 5780426305054732) (lf 64874163) (lf 64874163))) (node (node (lf 84643) (lf 17476666063902) (lf 84643) (lf 84643)) (node (lf 25817606296) (lf 7190001832978456) (lf 25817606296) (lf 25817606296)) (node (lf 111193) (lf 8949361647578164) (lf 111193) (lf 111193)) (node (lf 66451181) (lf 8600948797657102) (lf 66451181) (lf 66451181))))) (node (node (node (node (lf 34315) (lf 17626477227198) (lf 9023986704902164) (lf 34315)) (node (lf 8034429471640226) (lf 17343525746732) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 50689717) (lf 12802255254552) (lf 50689717) (lf 50689717)) (node (lf 6237280849675981850) (lf 8880642170330164) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 5921439234722948) (lf 208171) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14642600461) (lf 28496949332) (lf 14642600461) (lf 14642600461)) (node (lf 17331158577) (lf 7471477617092638) (lf 17331158577) (lf 17331158577)) (node (lf 30722597) (lf 17343110508608) (lf 30722597) (lf 30722597))) (node (node (lf 2285640201) (lf 214359) (lf 2285640201) (lf 2285640201)) (node (lf 90673) (lf 7189588442373136) (lf 90673) (lf 90673)) (node (lf 10891859469) (lf 12392085874728) (lf 10891859469) (lf 10891859469)) (node (lf 8882779749193900) (lf 8172963088050184) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 6565385) (lf 12388850755600) (lf 6565385) (lf 6565385)) (node (lf 92851) (lf 6766277536267288) (lf 92851) (lf 92851)) (node (lf 54891153) (lf 8950597524426796) (lf 54891153) (lf 54891153)) (node (lf 17350255036628) (lf 6696731814679564) (lf 17350255036628) (lf 17350255036628)))) (node (node (node (lf 99987) (lf 67500737) (lf 8597240898675748) (lf 99987)) (node (lf 8104385361822854) (lf 13425310200886) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 97855) (lf 7262019845134360) (lf 97855) (lf 97855)) (node (lf 47693) (lf 13768354467894) (lf 47693) (lf 47693))) (node (node (lf 53287563) (lf 214327) (lf 53287563) (lf 53287563)) (node (lf 45435533) (lf 6414020422152208) (lf 45435533) (lf 45435533)) (node (lf 5840188786643076100) (lf 7471889933956126) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29150759) (lf 7473270497516620) (lf 29150759) (lf 29150759))) (node (node (lf 28089589385) (lf 207203) (lf 28089589385) (lf 28089589385)) (node (lf 46489261) (lf 7049400708787216) (lf 46489261) (lf 46489261)) (node (lf 31867640517) (lf 14041353328680) (lf 31867640517) (lf 31867640517)) (node (lf 62773993) (lf 8174474916549640) (lf 62773993) (lf 62773993))) (node (node (lf 12803069781130) (lf 13425302336536) (lf 12803069781130) (lf 12803069781130)) (node (lf 8470160935) (lf 8948395816800280) (lf 8470160935) (lf 8470160935)) (node (lf 6128983214008076308) (lf 7471479764576302) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 66973367) (lf 8388193027661836) (lf 66973367) (lf 66973367)))) (node (node (node (lf 51714693) (lf 211225) (lf 8389845784776742) (lf 51714693)) (node (lf 46486183) (lf 17480968371258) (lf 46486183) (lf 46486183)) (node (lf 17062196767) (lf 6344753068134430) (lf 17062196767) (lf 17062196767)) (node (lf 54885) (lf 13768891338810) (lf 54885) (lf 54885))) (node (node (lf 11839114384516) (lf 222127) (lf 11839114384516) (lf 11839114384516)) (node (lf 8468059663) (lf 6766276462525456) (lf 8468059663) (lf 8468059663)) (node (lf 8106588688450694) (lf 7473126884546590) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 120427) (lf 17345794863188) (lf 120427) (lf 120427))) (node (node (lf 11422411283) (lf 212339) (lf 11422411283) (lf 11422411283)) (node (lf 15449483827) (lf 7190825392963600) (lf 15449483827) (lf 15449483827)) (node (lf 6020685853485730830) (lf 6415948325611564) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17624191848624) (lf 9021511193108488) (lf 17624191848624) (lf 17624191848624))) (node (node (lf 8139281) (lf 12528863702046) (lf 8139281) (lf 8139281)) (node (lf 8668436843023510) (lf 6767377047903256) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 6165082517612825622) (lf 8950048037044270) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66451131) (lf 8174475721856014) (lf 66451131) (lf 66451131)))) (node (node (node (lf 9802355207) (lf 198949) (lf 8599306777960516) (lf 9802355207)) (node (lf 5372024291182003210) (lf 17344202864712) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 25684700831) (lf 8878302755313694) (lf 25684700831) (lf 25684700831)) (node (lf 118435) (lf 7472856570040384) (lf 118435) (lf 118435))) (node (node (lf 27821153927) (lf 213327) (lf 27821153927) (lf 27821153927)) (node (lf 32124526223) (lf 6133919832889360) (lf 32124526223) (lf 32124526223)) (node (lf 28104298121) (lf 6415398032922664) (lf 28104298121) (lf 28104298121)) (node (lf 16805844557) (lf 17620136928848) (lf 16805844557) (lf 16805844557))) (node (node (lf 14592727393412) (lf 215421) (lf 14592727393412) (lf 14592727393412)) (node (lf 25146779283) (lf 7473262444452880) (lf 25146779283) (lf 25146779283)) (node (lf 23100636303376) (lf 7471891813004332) (lf 23100636303376) (lf 23100636303376)) (node (lf 16808995443) (lf 6906326220285964) (lf 16808995443) (lf 16808995443))) (node (node (lf 84517) (lf 13216730873896) (lf 84517) (lf 84517)) (node (lf 95803) (lf 8878851705825304) (lf 95803) (lf 95803)) (node (lf 31765065) (lf 8949636525487156) (lf 31765065) (lf 31765065)) (node (lf 66443997) (lf 6907564244618260) (lf 66443997) (lf 66443997))))) (node (node (node (node (lf 71301) (lf 131713) (lf 8174203796737060) (lf 71301)) (node (lf 85543) (lf 14594747181102) (lf 85543) (lf 85543)) (node (lf 66418357) (lf 7190826466705432) (lf 66418357) (lf 66418357)) (node (lf 113307) (lf 17341499895860) (lf 113307) (lf 113307))) (node (node (lf 7048439728771718) (lf 203057) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 46488235) (lf 17483252431956) (lf 46488235) (lf 46488235)) (node (lf 50691761) (lf 6556821374921758) (lf 50691761) (lf 50691761)) (node (lf 61196997) (lf 14045648296008) (lf 61196997) (lf 61196997))) (node (node (lf 10876100105) (lf 210267) (lf 10876100105) (lf 10876100105)) (node (lf 8737021481) (lf 6415944567515152) (lf 8737021481) (lf 8737021481)) (node (lf 14651005509) (lf 12804402738216) (lf 14651005509) (lf 14651005509)) (node (lf 12886153764588590) (lf 7329637663262728) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 40184457) (lf 13426105548816) (lf 40184457) (lf 40184457)) (node (lf 47539877) (lf 7469964983286808) (lf 47539877) (lf 47539877)) (node (lf 58963) (lf 14179329154092) (lf 58963) (lf 58963)) (node (lf 17350251358388) (lf 6697144131543052) (lf 17350251358388) (lf 17350251358388)))) (node (node (node (lf 9703941) (lf 199939) (lf 8319476771639332) (lf 9703941)) (node (lf 6587436581) (lf 26220228662) (lf 6587436581) (lf 6587436581)) (node (lf 17062723131) (lf 8950869717981208) (lf 17062723131) (lf 17062723131)) (node (lf 129757) (lf 8950873744513078) (lf 129757) (lf 129757))) (node (node (lf 53302923) (lf 215355) (lf 53302923) (lf 53302923)) (node (lf 8315629705185420) (lf 7188076613873680) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 8036632798268098) (lf 7050089782607902) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62770887) (lf 14595940984908) (lf 62770887) (lf 62770887))) (node (node (lf 7330463521249416) (lf 209257) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 46489233) (lf 12526303603728) (lf 46489233) (lf 46489233)) (node (lf 8318658068976836) (lf 17339889283112) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 62771921) (lf 8174887233413128) (lf 62771921) (lf 62771921))) (node (node (lf 19528686249996) (lf 14044985595928) (lf 19528686249996) (lf 19528686249996)) (node (lf 10915271640894486) (lf 6556133374842904) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 8600134121530564) (lf 6767929756511278) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 13238136269760616) (lf 9023435875342348) (lf 13238136269760616) (lf 13238136269760616)))) (node (node (node (lf 69127) (lf 211229) (lf 8316591358901290) (lf 69127)) (node (lf 61166245) (lf 14182435036224) (lf 61166245) (lf 61166245)) (node (lf 17062190623) (lf 8878027877404702) (lf 17062190623) (lf 17062190623)) (node (lf 58983) (lf 14043769247802) (lf 58983) (lf 58983))) (node (node (lf 14041895736452) (lf 206149) (lf 14041895736452) (lf 14041895736452)) (node (lf 14914706983) (lf 7469963909544976) (lf 14914706983) (lf 14914706983)) (node (lf 9816541705) (lf 7473264323501086) (lf 9816541705) (lf 9816541705)) (node (lf 29152843) (lf 14527762571272) (lf 29152843) (lf 29152843))) (node (node (lf 11422413333) (lf 211321) (lf 11422413333) (lf 11422413333)) (node (lf 15450533427) (lf 8879675265810448) (lf 15450533427) (lf 15450533427)) (node (lf 32132402831) (lf 7190004517333036) (lf 32132402831) (lf 32132402831)) (node (lf 17623922352304) (lf 5850382732893196) (lf 17623922352304) (lf 17623922352304))) (node (node (lf 33305) (lf 13770109259806) (lf 33305) (lf 33305)) (node (lf 50687657) (lf 7471064494922776) (lf 50687657) (lf 50687657)) (node (lf 111255) (lf 8950872670771246) (lf 111255) (lf 111255)) (node (lf 129661) (lf 8176262428264462) (lf 129661) (lf 129661)))) (node (node (node (lf 9808654857) (lf 207141) (lf 8390129521055848) (lf 9808654857)) (node (lf 8245123388097674) (lf 14595960645708) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 34275686047) (lf 6767377853209630) (lf 34275686047) (lf 34275686047)) (node (lf 124611) (lf 7262025213843520) (lf 124611) (lf 124611))) (node (node (lf 23529856651) (lf 221519) (lf 23529856651) (lf 23529856651)) (node (lf 25681548943) (lf 6767238535206928) (lf 25681548943) (lf 25681548943)) (node (lf 8177095005538440) (lf 7189454224644136) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12815647313021004) (lf 7327988395808776) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 14429715) (lf 211867) (lf 14429715) (lf 14429715)) (node (lf 8527424343074466) (lf 14587887921168) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 54894281) (lf 7050091661656108) (lf 54894281) (lf 54894281)) (node (lf 16808995413) (lf 5992632050796556) (lf 16808995413) (lf 16808995413))) (node (node (lf 5262036981152760836) (lf 14591120418856) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 11056284544029722) (lf 7049401782529048) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 56994505) (lf 13218330214452) (lf 56994505) (lf 56994505)) (node (lf 17347436095) (lf 8597101312237588) (lf 17347436095) (lf 17347436095)))))) (node (node (node (node (node (lf 5637) (lf 6885977045520137278) (lf 9020275853130772) (lf 5637)) (node (lf 24338846373) (lf 14041878648867) (lf 24338846373) (lf 24338846373)) (node (lf 49112747) (lf 8878989144779800) (lf 49112747) (lf 49112747)) (node (lf 48733) (lf 8880229853466676) (lf 48733) (lf 48733))) (node (node (lf 22720877189) (lf 204071) (lf 22720877189) (lf 22720877189)) (node (lf 6588487181) (lf 17482178690124) (lf 6588487181) (lf 6588487181)) (node (lf 6768549873409182) (lf 8948808938970142) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 30724709) (lf 7473268886903872) (lf 30724709) (lf 30724709))) (node (node (lf 6132957785691270) (lf 212309) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32123997839) (lf 11839108831248) (lf 32123997839) (lf 32123997839)) (node (lf 20748875) (lf 8948672842192936) (lf 20748875) (lf 20748875)) (node (lf 62248621) (lf 5991119685426184) (lf 62248621) (lf 62248621))) (node (node (lf 40185479) (lf 221567) (lf 40185479) (lf 40185479)) (node (lf 7126927893) (lf 8954167179147280) (lf 7126927893) (lf 7126927893)) (node (lf 54894225) (lf 8879679023906860) (lf 54894225) (lf 54894225)) (node (lf 6705727369736931412) (lf 8314800625960972) (lf 6705727369736931412) (lf 6705727369736931412)))) (node (node (node (lf 75399) (lf 67501821) (lf 8174478674646052) (lf 75399)) (node (lf 5299825684777029154) (lf 14044992935988) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 66415277) (lf 8950045084254232) (lf 66415277) (lf 66415277)) (node (lf 128667) (lf 7050093003833398) (lf 128667) (lf 128667))) (node (node (lf 19667467) (lf 205107) (lf 19667467) (lf 19667467)) (node (lf 31855040165) (lf 17488612752508) (lf 31855040165) (lf 31855040165)) (node (lf 35395) (lf 7471615056047134) (lf 35395) (lf 35395)) (node (lf 64342725) (lf 8951013599386696) (lf 64342725) (lf 64342725))) (node (node (lf 12853773) (lf 221531) (lf 12853773) (lf 12853773)) (node (lf 5478632320136138768) (lf 7260369503938576) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 5984586550283113484) (lf 7472303592996904) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62770895) (lf 6696456399899656) (lf 62770895) (lf 62770895))) (node (node (lf 30235) (lf 17339223439376) (lf 30235) (lf 30235)) (node (lf 64318117) (lf 6344752262828056) (lf 64318117) (lf 64318117)) (node (lf 108179) (lf 8951422158153772) (lf 108179) (lf 108179)) (node (lf 31780407) (lf 9019312706707468) (lf 31780407) (lf 31780407)))) (node (node (node (lf 18106885) (lf 206083) (lf 8174891259944998) (lf 18106885)) (node (lf 14103629321) (lf 13770116599866) (lf 14103629321) (lf 14103629321)) (node (lf 17062723119) (lf 14588961663000) (lf 17062723119) (lf 17062723119)) (node (lf 48671) (lf 17341768331318) (lf 48671) (lf 48671))) (node (node (lf 20208141) (lf 203071) (lf 20208141) (lf 20208141)) (node (lf 14911036971) (lf 8947295231422480) (lf 14911036971) (lf 14911036971)) (node (lf 101959) (lf 8879677144858654) (lf 101959) (lf 101959)) (node (lf 16267923017) (lf 8954175232211020) (lf 16267923017) (lf 16267923017))) (node (node (lf 13380115) (lf 197999) (lf 13380115) (lf 13380115)) (node (lf 46488209) (lf 7190413076100112) (lf 46488209) (lf 46488209)) (node (lf 8318658068973708) (lf 7048854711065644) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 62247601) (lf 8598061774306312) (lf 62247601) (lf 62247601))) (node (node (lf 25543128214) (lf 20432586264) (lf 25543128214) (lf 25543128214)) (node (lf 64843443) (lf 7470927055968280) (lf 64843443) (lf 64843443)) (node (lf 48729) (lf 8949635720180782) (lf 48729) (lf 48729)) (node (lf 128635) (lf 7329638468569102) (lf 128635) (lf 128635)))) (node (node (node (lf 37556871) (lf 210207) (lf 8600952555753514) (lf 37556871)) (node (lf 7931189803) (lf 26222850112) (lf 7931189803) (lf 7931189803)) (node (lf 34276212411) (lf 6556134180149278) (lf 34276212411) (lf 34276212411)) (node (lf 120549) (lf 14593525065786) (lf 120549) (lf 120549))) (node (node (lf 10615529999) (lf 216393) (lf 10615529999) (lf 10615529999)) (node (lf 23802500751) (lf 6344751189086224) (lf 23802500751) (lf 23802500751)) (node (lf 14112033289) (lf 8881051534403614) (lf 14112033289) (lf 14112033289)) (node (lf 65920747) (lf 16787446998548) (lf 65920747) (lf 65920747))) (node (node (lf 24333593221) (lf 219513) (lf 24333593221) (lf 24333593221)) (node (lf 5516420955041973266) (lf 8880225021628432) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 16383071587470) (lf 6767929488075820) (lf 16383071587470) (lf 16383071587470)) (node (lf 65923827) (lf 8313288797461516) (lf 65923827) (lf 65923827))) (node (node (lf 20003) (lf 26213937182) (lf 20003) (lf 20003)) (node (lf 47534745) (lf 6556683130660888) (lf 47534745) (lf 47534745)) (node (lf 102039) (lf 7471618008837172) (lf 102039) (lf 102039)) (node (lf 13378874296031324) (lf 8599299530203150) (lf 13378874296031324) (lf 13378874296031324))))) (node (node (node (node (lf 9735) (lf 34560925375) (lf 8599300335509524) (lf 9735)) (node (lf 30781295237) (lf 23128240172) (lf 30781295237) (lf 30781295237)) (node (lf 65894059) (lf 7190414149841944) (lf 65894059) (lf 65894059)) (node (lf 63051) (lf 8880504731375668) (lf 63051) (lf 63051))) (node (node (lf 27017945737) (lf 203051) (lf 27017945737) (lf 27017945737)) (node (lf 14641550861) (lf 17344999782478) (lf 14641550861) (lf 14641550861)) (node (lf 8950050333482142) (lf 7049265148880926) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 28625477) (lf 14594330372160) (lf 28625477) (lf 28625477))) (node (node (lf 7259959083474566) (lf 221525) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8386960926004366) (lf 6415532250651664) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 8247326714725514) (lf 6556685278144552) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 66443981) (lf 8172550771186696) (lf 66443981) (lf 66443981))) (node (node (lf 41758343) (lf 13420736819216) (lf 41758343) (lf 41758343)) (node (lf 21181182010404) (lf 6344065068055576) (lf 21181182010404) (lf 21181182010404)) (node (lf 54893201) (lf 7472853885685804) (lf 54893201) (lf 54893201)) (node (lf 34021427925) (lf 7329775639088140) (lf 34021427925) (lf 34021427925)))) (node (node (node (lf 83595) (lf 67501761) (lf 7330466055086116) (lf 83595)) (node (lf 24607806119) (lf 24201982004) (lf 24607806119) (lf 24607806119)) (node (lf 33873294508) (lf 13764327936024) (lf 33873294508) (lf 33873294508)) (node (lf 32815701) (lf 13218598649910) (lf 32815701) (lf 32815701))) (node (node (lf 37558923) (lf 220469) (lf 37558923) (lf 37558923)) (node (lf 46488229) (lf 6062176698642448) (lf 46488229) (lf 46488229)) (node (lf 100933) (lf 6768202486936606) (lf 100933) (lf 100933)) (node (lf 118375) (lf 17344184250440) (lf 118375) (lf 118375))) (node (node (lf 19499129481) (lf 200035) (lf 19499129481) (lf 19499129481)) (node (lf 10700453749739536) (lf 8949219376785424) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 27567950477) (lf 7472853348814888) (lf 27567950477) (lf 27567950477)) (node (lf 62758575) (lf 6204150064894984) (lf 62758575) (lf 62758575))) (node (node (lf 49102491) (lf 13421544225816) (lf 49102491) (lf 49102491)) (node (lf 64318101) (lf 7470652178059288) (lf 64318101) (lf 64318101)) (node (lf 6128138514200037396) (lf 6556686083450926) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973427) (lf 9020687096252428) (lf 66973427) (lf 66973427)))) (node (node (node (lf 51712645) (lf 203023) (lf 8176265649489958) (lf 51712645)) (node (lf 14105727497) (lf 26221277242) (lf 14105727497) (lf 14105727497)) (node (lf 17062196791) (lf 17475181277208) (lf 17062196791) (lf 17062196791)) (node (lf 67221712) (lf 13219135520826) (lf 67221712) (lf 67221712))) (node (node (lf 23257750149) (lf 213313) (lf 23257750149) (lf 23257750149)) (node (lf 8468059687) (lf 6344063994313744) (lf 8468059687) (lf 8468059687)) (node (lf 52792967) (lf 8880226900676638) (lf 52792967) (lf 52792967)) (node (lf 61197001) (lf 17344989556814) (lf 61197001) (lf 61197001))) (node (node (lf 47003283) (lf 209263) (lf 47003283) (lf 47003283)) (node (lf 6767586187497616) (lf 8879262948946960) (lf 6767586187497616) (lf 6767586187497616)) (node (lf 6020685853485732934) (lf 11980305882156) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 67490481) (lf 8317823746088968) (lf 67490481) (lf 67490481))) (node (node (lf 15897) (lf 17480959458328) (lf 15897) (lf 15897)) (node (lf 64843431) (lf 6345164579691544) (lf 64843431) (lf 64843431)) (node (lf 42519) (lf 7472304398303278) (lf 42519) (lf 42519)) (node (lf 66976507) (lf 7329775907523598) (lf 66976507) (lf 66976507)))) (node (node (node (lf 43855495) (lf 218399) (lf 9023990462998576) (lf 43855495)) (node (lf 5372024291182269986) (lf 14183106911304) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34276212399) (lf 7259821627168798) (lf 34276212399) (lf 34276212399)) (node (lf 120551) (lf 17479744679994) (lf 120551) (lf 120551))) (node (node (lf 21378702987) (lf 218445) (lf 21378702987) (lf 21378702987)) (node (lf 32124526247) (lf 11564230922256) (lf 32124526247) (lf 32124526247)) (node (lf 5912387943877872648) (lf 8954169058195486) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61707947) (lf 14315953102886) (lf 61707947) (lf 61707947))) (node (node (lf 14588969297028) (lf 211325) (lf 14588969297028) (lf 14588969297028)) (node (lf 32662973107) (lf 14038132103184) (lf 32662973107) (lf 32662973107)) (node (lf 10892382737) (lf 8949360573836332) (lf 10892382737) (lf 10892382737)) (node (lf 65922739) (lf 5991532539160588) (lf 65922739) (lf 65922739))) (node (node (lf 85667) (lf 17475986556446) (lf 85667) (lf 85667)) (node (lf 24474898584) (lf 7260370577680408) (lf 24474898584) (lf 24474898584)) (node (lf 23374409) (lf 7471892886746164) (lf 23374409) (lf 23374409)) (node (lf 67500789) (lf 9023985899595790) (lf 67500789) (lf 67500789))))) (node (node (node (node (lf 34323) (lf 17626477223102) (lf 5992772710976548) (lf 34323)) (node (lf 8033879178167428) (lf 13426113413166) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 50689709) (lf 8879264022688792) (lf 50689709) (lf 50689709)) (node (lf 113363) (lf 14592719759412) (lf 113363) (lf 113363))) (node (node (lf 7047339141565572) (lf 220461) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14641547789) (lf 28505337940) (lf 14641547789) (lf 14641547789)) (node (lf 33849919) (lf 12390743697438) (lf 33849919) (lf 33849919)) (node (lf 26511909) (lf 17480549986368) (lf 26511909) (lf 26511909))) (node (node (lf 6581132813) (lf 217431) (lf 6581132813) (lf 6581132813)) (node (lf 6589012521) (lf 7471063421180944) (lf 6589012521) (lf 6589012521)) (node (lf 14649955909) (lf 8949222598010920) (lf 14649955909) (lf 14649955909)) (node (lf 122479) (lf 9017388024473608) (lf 122479) (lf 122479))) (node (node (lf 6564361) (lf 13424763366416) (lf 6564361) (lf 6564361)) (node (lf 47539877) (lf 7047752515075096) (lf 47539877) (lf 47539877)) (node (lf 54891153) (lf 14041890199596) (lf 54891153) (lf 54891153)) (node (lf 17350255036596) (lf 7330050516997132) (lf 17350255036596) (lf 17350255036596)))) (node (node (node (lf 6836920372497540) (lf 131777) (lf 8177090014781476) (lf 6836920372497540)) (node (lf 8104935117636742) (lf 14044993460278) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8740697655) (lf 7473126079240216) (lf 8740697655) (lf 8740697655)) (node (lf 64093) (lf 7473130105772086) (lf 64093) (lf 64093))) (node (node (lf 44899979) (lf 219447) (lf 44899979) (lf 44899979)) (node (lf 62216869) (lf 6554757911556112) (lf 62216869) (lf 62216869)) (node (lf 5840189336398889988) (lf 12803060560926) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61198023) (lf 14183624121420) (lf 61198023) (lf 61198023))) (node (node (lf 28097979021) (lf 209251) (lf 28097979021) (lf 28097979021)) (node (lf 23802499729) (lf 7190138198191120) (lf 23802499729) (lf 23802499729)) (node (lf 29715958413) (lf 8950871865464872) (lf 29715958413) (lf 29715958413)) (node (lf 67493613) (lf 8385581150655496) (lf 67493613) (lf 67493613))) (node (node (lf 13837) (lf 13216056901656) (lf 13837) (lf 13837)) (node (lf 10911423350197270) (lf 6133920906631192) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 29718055573) (lf 12392891181102) (lf 29718055573) (lf 29718055573)) (node (lf 17487962426550) (lf 8599299261767692) (lf 17487962426550) (lf 17487962426550)))) (node (node (node (lf 43330181) (lf 213273) (lf 9023989120821286) (lf 43330181)) (node (lf 31319216807) (lf 13770118172736) (lf 31319216807) (lf 31319216807)) (node (lf 8470158879) (lf 6766965536346142) (lf 8470158879) (lf 8470158879)) (node (lf 58981) (lf 8880230658773050) (lf 58981) (lf 58981))) (node (node (lf 14038137640068) (lf 198981) (lf 14038137640068) (lf 14038137640068)) (node (lf 14914706987) (lf 7047751441333264) (lf 14914706987) (lf 14914706987)) (node (lf 102985) (lf 14040011151390) (lf 102985) (lf 102985)) (node (lf 29153899) (lf 17483234340948) (lf 29153899) (lf 29153899))) (node (node (lf 6564357) (lf 199029) (lf 6564357) (lf 6564357)) (node (lf 7932765715) (lf 7261194137665552) (lf 7932765715) (lf 7932765715)) (node (lf 6020685853350202382) (lf 6556685815015468) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 16386971771056) (lf 8319473013542920) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 17055257) (lf 13424767036446) (lf 17055257) (lf 17055257)) (node (lf 50687669) (lf 7048852026711064) (lf 50687669) (lf 50687669)) (node (lf 111315) (lf 7473129032030254) (lf 111315) (lf 111315)) (node (lf 66975475) (lf 6697144399978510) (lf 66975475) (lf 66975475)))) (node (node (node (lf 5509489161) (lf 199973) (lf 9021519246172228) (lf 5509489161)) (node (lf 25144679083) (lf 17481641819208) (lf 25144679083) (lf 25144679083)) (node (lf 34275686071) (lf 8948671500015646) (lf 34275686071) (lf 34275686071)) (node (lf 124651) (lf 13769696645184) (lf 124651) (lf 124651))) (node (node (lf 23529857679) (lf 215375) (lf 23529857679) (lf 23529857679)) (node (lf 25681548967) (lf 6345026066995216) (lf 25681548967) (lf 25681548967)) (node (lf 31329718981) (lf 6556135522326568) (lf 31329718981) (lf 31329718981)) (node (lf 14657821229) (lf 5005819820644360) (lf 14657821229) (lf 14657821229))) (node (node (lf 14592728181380) (lf 219517) (lf 14592728181380) (lf 14592728181380)) (node (lf 32664022707) (lf 14175571057680) (lf 32664022707) (lf 32664022707)) (node (lf 23100635779088) (lf 12804939609132) (lf 23100635779088) (lf 23100635779088)) (node (lf 16271074869) (lf 8313701114325004) (lf 16271074869) (lf 16271074869))) (node (node (lf 7125357093) (lf 13216705708072) (lf 7125357093) (lf 7125357093)) (node (lf 8471209515) (lf 8949220450527256) (lf 8471209515) (lf 8471209515)) (node (lf 23368217) (lf 7050092735397940) (lf 23368217) (lf 23368217)) (node (lf 9024618900871388) (lf 6204151675507732) (lf 9024618900871388) (lf 9024618900871388))))) (node (node (node (node (lf 75397) (lf 17347443321) (lf 8385310030842916) (lf 75397)) (node (lf 7394316839) (lf 23396675630) (lf 7394316839) (lf 7394316839)) (node (lf 66418349) (lf 7261195211407384) (lf 66418349) (lf 66418349)) (node (lf 128723) (lf 17478939373620) (lf 128723) (lf 128723))) (node (node (lf 7048439728771716) (lf 208177) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 23801976461) (lf 33865660536) (lf 23801976461) (lf 23801976461)) (node (lf 50691761) (lf 6767927609027614) (lf 50691761) (lf 50691761)) (node (lf 61196965) (lf 8880507415730248) (lf 61196965) (lf 61196965))) (node (node (lf 12853775) (lf 212315) (lf 12853775) (lf 12853775)) (node (lf 6589010449) (lf 6556682056919056) (lf 6589010449) (lf 6589010449)) (node (lf 14651005453) (lf 8949634914874408) (lf 14651005453) (lf 14651005453)) (node (lf 12885122300288046) (lf 8174062599686152) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 56963733) (lf 13770105589776) (lf 56963733) (lf 56963733)) (node (lf 92837) (lf 10878109891608) (lf 92837) (lf 92837)) (node (lf 42515) (lf 8880641096588332) (lf 42515) (lf 42515)) (node (lf 126583) (lf 7330462833860620) (lf 126583) (lf 126583)))) (node (node (node (lf 18092549) (lf 201607) (lf 8389845516341284) (lf 18092549)) (node (lf 5513169417) (lf 17341778556982) (lf 5513169417) (lf 5513169417)) (node (lf 8740695599) (lf 7473263518194712) (lf 8740695599) (lf 8740695599)) (node (lf 66435797) (lf 14180671331382) (lf 66435797) (lf 66435797))) (node (node (lf 72205) (lf 219451) (lf 72205) (lf 72205)) (node (lf 89647) (lf 7258445358575632) (lf 89647) (lf 89647)) (node (lf 7473132551373956) (lf 7190827272011806) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62770855) (lf 8881057708419148) (lf 62770855) (lf 62770855))) (node (node (lf 14317311564940) (lf 199021) (lf 14317311564940) (lf 14317311564940)) (node (lf 23801975441) (lf 8878988071037968) (lf 23801975441) (lf 23801975441)) (node (lf 7754883078391948) (lf 17477328760872) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 62771889) (lf 7330599735944200) (lf 62771889) (lf 62771889))) (node (node (lf 81439) (lf 14182424550424) (lf 81439) (lf 81439)) (node (lf 10915272581729302) (lf 6767239608948760) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 7755433910044820) (lf 7471617203530798) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 13238136269760600) (lf 9023985631160332) (lf 13238136269760600) (lf 13238136269760600)))) (node (node (node (lf 3936775) (lf 212253) (lf 8176266186360874) (lf 3936775)) (node (lf 31317117577) (lf 14594320924707) (lf 31317117577) (lf 31317117577)) (node (lf 5730834862954798110) (lf 8948396622106654) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 58987) (lf 8880505536682042) (lf 58987) (lf 58987))) (node (node (lf 14041896524420) (lf 209221) (lf 14041896524420) (lf 14041896524420)) (node (lf 14910508559) (lf 10877036149776) (lf 14910508559) (lf 14910508559)) (node (lf 14114132551) (lf 14177450105886) (lf 14114132551) (lf 14114132551)) (node (lf 29152811) (lf 10189294807052) (lf 29152811) (lf 29152811))) (node (node (lf 22309397) (lf 213369) (lf 22309397) (lf 22309397)) (node (lf 15450531347) (lf 8950044010512400) (lf 15450531347) (lf 15450531347)) (node (lf 16383207118022) (lf 7471479496140844) (lf 16383207118022) (lf 16383207118022)) (node (lf 124531) (lf 5991120222297100) (lf 124531) (lf 124531))) (node (node (lf 33297) (lf 14044987168798) (lf 33297) (lf 33297)) (node (lf 50687641) (lf 11977621527576) (lf 50687641) (lf 50687641)) (node (lf 108231) (lf 14591914453038) (lf 108231) (lf 108231)) (node (lf 17346914925) (lf 8598474896476174) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 20573393543) (lf 208165) (lf 20573393543) (lf 20573393543)) (node (lf 8245948021818506) (lf 27423207500) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 25683648159) (lf 7189590321421342) (lf 25683648159) (lf 25683648159)) (node (lf 124579) (lf 7473131447949376) (lf 124579) (lf 124579))) (node (node (lf 27824823947) (lf 201041) (lf 27824823947) (lf 27824823947)) (node (lf 32128196267) (lf 7048713514014736) (lf 32128196267) (lf 32128196267)) (node (lf 8177644761352328) (lf 7259822969346088) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12815647313020972) (lf 8172413332232200) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 14433815) (lf 213375) (lf 14433815) (lf 14433815)) (node (lf 8527149196461202) (lf 8881049655355408) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 54894281) (lf 7190829151060012) (lf 54894281) (lf 54894281)) (node (lf 16808995381) (lf 6203738284902412) (lf 16808995381) (lf 16808995381))) (node (node (lf 5263726381306497570) (lf 22591369256) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 50165427) (lf 7190139271932952) (lf 50165427) (lf 50165427)) (node (lf 56994457) (lf 8879680097648692) (lf 56994457) (lf 56994457)) (node (lf 6886012574028586078) (lf 9019313780449300) (lf 6886012574028586078) (lf 6886012574028586078)))))) (node (node (node (node (node (lf 9733) (lf 34560931575) (lf 7331838297147412) (lf 9733)) (node (lf 30781297317) (lf 14041901471788) (lf 30781297317) (lf 30781297317)) (node (lf 49112731) (lf 8949357889481752) (lf 49112731) (lf 49112731)) (node (lf 63069) (lf 8950598598168628) (lf 63069) (lf 63069))) (node (node (lf 22722974341) (lf 208167) (lf 22722974341) (lf 22722974341)) (node (lf 14642600491) (lf 14596229081166) (lf 14642600491) (lf 14642600491)) (node (lf 8950050334534830) (lf 6415946446563358) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 27576901) (lf 14182013508672) (lf 27576901) (lf 27576901))) (node (node (lf 7258857692533894) (lf 214357) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32128196239) (lf 8878300876265488) (lf 32128196239) (lf 32128196239)) (node (lf 54368971) (lf 6345166727175208) (lf 54368971) (lf 54368971)) (node (lf 34019333805) (lf 6202225919532040) (lf 34019333805) (lf 34019333805))) (node (node (lf 48050839) (lf 10464697004048) (lf 48050839) (lf 48050839)) (node (lf 15717393957) (lf 5921852599843864) (lf 15717393957) (lf 15717393957)) (node (lf 54893257) (lf 8950047768608812) (lf 54893257) (lf 54893257)) (node (lf 6705727163172169780) (lf 9018488072980492) (lf 6705727163172169780) (lf 6705727163172169780)))) (node (node (node (lf 83591) (lf 67501821) (lf 8315216164049956) (lf 83591)) (node (lf 5299825134215644166) (lf 14182431890484) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25818654892) (lf 7191376222523416) (lf 25818654892) (lf 25818654892)) (node (lf 17209452237978) (lf 7190830493237302) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 11279883) (lf 211253) (lf 11279883) (lf 11279883)) (node (lf 45438605) (lf 17488621141116) (lf 45438605) (lf 45438605)) (node (lf 101059) (lf 12528182651934) (lf 101059) (lf 101059)) (node (lf 64342693) (lf 14595404113992) (lf 64342693) (lf 64342693))) (node (node (lf 12853769) (lf 207763) (lf 12853769) (lf 12853769)) (node (lf 10700453750265896) (lf 7471475738044432) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 5984586549879670796) (lf 13216719601704) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 62770863) (lf 7329775102217224) (lf 62770863) (lf 62770863))) (node (node (lf 15482395) (lf 17343518406672) (lf 15482395) (lf 15482395)) (node (lf 64318101) (lf 6766964731039768) (lf 64318101) (lf 64318101)) (node (lf 109141) (lf 17340426154028) (lf 109141) (lf 109141)) (node (lf 31254071) (lf 7331424906542092) (lf 31254071) (lf 31254071)))) (node (node (node (lf 37032581) (lf 209815) (lf 8597241167111206) (lf 37032581)) (node (lf 6587435529) (lf 14044994508858) (lf 6587435529) (lf 6587435529)) (node (lf 17062723103) (lf 8881050729097240) (lf 17062723103) (lf 17062723103)) (node (lf 34417520848) (lf 8954172279420982) (lf 34417520848) (lf 34417520848))) (node (node (lf 4830535838627795972) (lf 208191) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8468586023) (lf 5921851526102032) (lf 8468586023) (lf 8468586023)) (node (lf 20746823) (lf 8950045889560606) (lf 20746823) (lf 20746823)) (node (lf 16267907625) (lf 14596209420366) (lf 16267907625) (lf 16267907625))) (node (node (lf 40708755) (lf 201071) (lf 40708755) (lf 40708755)) (node (lf 50684585) (lf 7260781820802064) (lf 50684585) (lf 50684585)) (node (lf 106063) (lf 7189592200469548) (lf 106063) (lf 106063)) (node (lf 67492561) (lf 7331836686534664) (lf 67492561) (lf 67492561))) (node (node (lf 25543128206) (lf 26212364312) (lf 25543128206) (lf 25543128206)) (node (lf 50163367) (lf 11840182573080) (lf 50163367) (lf 50163367)) (node (lf 61017) (lf 7050091930091566) (lf 61017) (lf 61017)) (node (lf 33356411) (lf 8174063404992526) (lf 33356411) (lf 33356411)))) (node (node (node (lf 52236935) (lf 213279) (lf 8597242509288496) (lf 52236935)) (node (lf 7931188747) (lf 17343120734272) (lf 7931188747) (lf 7931188747)) (node (lf 25954184863) (lf 6767240414255134) (lf 25954184863) (lf 25954184863)) (node (lf 124645) (lf 8881055292500026) (lf 124645) (lf 124645))) (node (node (lf 10615537167) (lf 211277) (lf 10615537167) (lf 10615537167)) (node (lf 32124526251) (lf 6766963657297936) (lf 32124526251) (lf 32124526251)) (node (lf 14114132489) (lf 8951420279105566) (lf 14114132489) (lf 14114132489)) (node (lf 62772939) (lf 16787447004692) (lf 62772939) (lf 62772939))) (node (node (lf 28628560517) (lf 221561) (lf 28628560517) (lf 28628560517)) (node (lf 5516420955310408722) (lf 8950593766330384) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 107089) (lf 7260510700989484) (lf 107089) (lf 107089)) (node (lf 64349875) (lf 8383657542163468) (lf 64349875) (lf 64349875))) (node (node (lf 22051) (lf 17343522076702) (lf 22051) (lf 22051)) (node (lf 50680473) (lf 6767789364766744) (lf 50680473) (lf 50680473)) (node (lf 126615) (lf 12531135441972) (lf 126615) (lf 126615)) (node (lf 13378667733375068) (lf 8319473818849294) (lf 13378667733375068) (lf 13378667733375068))))) (node (node (node (node (lf 34311) (lf 17626477227246) (lf 8600949602963476) (lf 34311)) (node (lf 30783392389) (lf 26217607212) (lf 30783392389) (lf 30783392389)) (node (lf 25684698795) (lf 7260782894543896) (lf 25684698795) (lf 25684698795)) (node (lf 38427) (lf 8950873476077620) (lf 38427) (lf 38427))) (node (node (lf 27022140041) (lf 204075) (lf 27022140041) (lf 27022140041)) (node (lf 6588484109) (lf 17345008171086) (lf 6588484109) (lf 6588484109)) (node (lf 98881) (lf 7190002638284830) (lf 98881) (lf 98881)) (node (lf 28625445) (lf 8881056097806400) (lf 28625445) (lf 28625445))) (node (node (lf 7259959083209862) (lf 210263) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8386960926002318) (lf 6556269740055568) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 105037) (lf 6767791512250408) (lf 105037) (lf 105037)) (node (lf 62233261) (lf 8383657005292552) (lf 62233261) (lf 62233261))) (node (node (lf 48053911) (lf 13421542128656) (lf 48053911) (lf 48053911)) (node (lf 21181182010388) (lf 6414433812757528) (lf 21181182010388) (lf 21181182010388)) (node (lf 54893201) (lf 13767012290604) (lf 54893201) (lf 54893201)) (node (lf 34021427893) (lf 8385306809617420) (lf 34021427893) (lf 34021427893)))) (node (node (node (lf 99979) (lf 67501761) (lf 8174890991509540) (lf 99979)) (node (lf 6415535501558918) (lf 26219704372) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 33871718572) (lf 8880226095370264) (lf 33871718572) (lf 33871718572)) (node (lf 47701) (lf 8879680366084150) (lf 47701) (lf 47701))) (node (node (lf 40704651) (lf 210231) (lf 40704651) (lf 40704651)) (node (lf 46488205) (lf 6132545443344400) (lf 46488205) (lf 46488205)) (node (lf 11428729413) (lf 7049677465744414) (lf 11428729413) (lf 11428729413)) (node (lf 29151847) (lf 17481623728200) (lf 29151847) (lf 29151847))) (node (node (lf 23794622093) (lf 202083) (lf 23794622093) (lf 23794622093)) (node (lf 25950510765) (lf 6556819495873552) (lf 25950510765) (lf 25950510765)) (node (lf 31863445133) (lf 13766475419688) (lf 31863445133) (lf 31863445133)) (node (lf 34288279215) (lf 6696731277808648) (lf 34288279215) (lf 34288279215))) (node (node (lf 49100435) (lf 11841667356696) (lf 49100435) (lf 49100435)) (node (lf 32930876053) (lf 11565304664088) (lf 32930876053) (lf 32930876053)) (node (lf 6128983214411523092) (lf 7049267296364590) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64874167) (lf 8177086793555980) (lf 64874167) (lf 64874167)))) (node (node (node (lf 39131781) (lf 206095) (lf 8177090283216934) (lf 39131781)) (node (lf 23800925861) (lf 17343529416762) (lf 23800925861) (lf 23800925861)) (node (lf 8471207455) (lf 8954168252889112) (lf 8471207455) (lf 8471207455)) (node (lf 67219664) (lf 8879680902955066) (lf 67219664) (lf 67219664))) (node (node (lf 27552717445) (lf 215361) (lf 27552717445) (lf 27552717445)) (node (lf 6319525391) (lf 6414432739015696) (lf 6319525391) (lf 6319525391)) (node (lf 60661447) (lf 8950595645378590) (lf 60661447) (lf 60661447)) (node (lf 61182633) (lf 17482429034574) (lf 61182633) (lf 61182633))) (node (node (lf 7400970914441363) (lf 218023) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 91699) (lf 8949631693648912) (lf 91699) (lf 91699)) (node (lf 6020121941324106766) (lf 8878442073316396) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 67478193) (lf 8388192490790920) (lf 67478193) (lf 67478193))) (node (node (lf 15889) (lf 13423693290526) (lf 15889) (lf 15889)) (node (lf 25683650215) (lf 6415533324393496) (lf 25683650215) (lf 25683650215)) (node (lf 36375) (lf 13217524908078) (lf 36375) (lf 36375)) (node (lf 66451187) (lf 8174200843947022) (lf 66451187) (lf 66451187)))) (node (node (node (lf 52252295) (lf 220447) (lf 8317006360119358) (lf 52252295)) (node (lf 5372023466279846922) (lf 14595423774792) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 34276212383) (lf 7470927861274654) (lf 34276212383) (lf 34276212383)) (node (lf 124647) (lf 8954172816291898) (lf 124647) (lf 124647))) (node (node (lf 21378702983) (lf 221517) (lf 21378702983) (lf 21378702983)) (node (lf 25682075279) (lf 8878025998356496) (lf 25682075279) (lf 25682075279)) (node (lf 5912387943877871624) (lf 6133923054114856) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 8812479994762410) (lf 14316489973802) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14592728181394) (lf 212349) (lf 14592728181394) (lf 14592728181394)) (node (lf 25146254995) (lf 8880499899537424) (lf 25146254995) (lf 25146254995)) (node (lf 10891858449) (lf 6768204365984812) (lf 10891858449) (lf 10891858449)) (node (lf 8813030826419378) (lf 6202638773266444) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 87715) (lf 17480961031198) (lf 87715) (lf 87715)) (node (lf 25817600152) (lf 7471476811786264) (lf 25817600152) (lf 25817600152)) (node (lf 31765077) (lf 12806013350964) (lf 31765077) (lf 31765077)) (node (lf 67500781) (lf 8596276678510612) (lf 67500781) (lf 67500781))))) (node (node (node (node (lf 4650039322884967428) (lf 17626476174526) (lf 6203878945082404) (lf 4650039322884967428)) (node (lf 8034428933981316) (lf 14182430317614) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 66421435) (lf 8949632767390744) (lf 66421435) (lf 66421435)) (node (lf 113355) (lf 8881054487193652) (lf 113355) (lf 113355))) (node (node (lf 7048438653193348) (lf 198961) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 10562739784406028) (lf 17345813477460) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 22007429495856) (lf 8878852511131678) (lf 22007429495856) (lf 22007429495856)) (node (lf 62247653) (lf 8954173621598272) (lf 62247653) (lf 62247653))) (node (node (lf 10876100109) (lf 218455) (lf 10876100109) (lf 10876100109)) (node (lf 8737021485) (lf 11976547785744) (lf 8737021485) (lf 8737021485)) (node (lf 10354461197) (lf 12529524829224) (lf 10354461197) (lf 10354461197)) (node (lf 17074804303) (lf 5851894024521736) (lf 17074804303) (lf 17074804303))) (node (node (lf 9857674860046344) (lf 13425300239376) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 47539861) (lf 7188490004479000) (lf 47539861) (lf 47539861)) (node (lf 107153) (lf 8880503657633836) (lf 107153) (lf 107153)) (node (lf 17350255028404) (lf 8315212942824460) (lf 17350255028404) (lf 17350255028404)))) (node (node (node (lf 68101) (lf 197891) (lf 8317827504185380) (lf 68101)) (node (lf 8104935922943110) (lf 14182432414774) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740697647) (lf 14039205845016) (lf 8740697647) (lf 8740697647)) (node (lf 113365) (lf 14043232376886) (lf 113365) (lf 113365))) (node (node (lf 53288587) (lf 210235) (lf 53288587) (lf 53288587)) (node (lf 31855037069) (lf 6765864145661968) (lf 31855037069) (lf 31855037069)) (node (lf 5840189336935760900) (lf 8879264827995166) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61197991) (lf 8880645391555660) (lf 61197991) (lf 61197991))) (node (node (lf 12114126772360) (lf 199017) (lf 12114126772360) (lf 12114126772360)) (node (lf 46489257) (lf 7260506942893072) (lf 46489257) (lf 46489257)) (node (lf 31863442061) (lf 14178792283176) (lf 31863442061) (lf 31863442061)) (node (lf 62773969) (lf 6697143594672136) (lf 62773969) (lf 62773969))) (node (node (lf 7088653) (lf 13426107645976) (lf 7088653) (lf 7088653)) (node (lf 10915272581735462) (lf 6345027140737048) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 32941386389) (lf 8878854658615342) (lf 32941386389) (lf 32941386389)) (node (lf 17345866345) (lf 9021511729979404) (lf 17345866345) (lf 17345866345)))) (node (node (node (lf 51718789) (lf 214297) (lf 6697148158074922) (lf 51718789)) (node (lf 61166247) (lf 14044585826368) (lf 61166247) (lf 61166247)) (node (lf 17062194735) (lf 7470652983365662) (lf 17062194735) (lf 17062194735)) (node (lf 51779) (lf 8950599403475002) (lf 51779) (lf 51779))) (node (node (lf 7189451020506244) (lf 200005) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 14910510607) (lf 7188488930737168) (lf 14910510607) (lf 14910510607)) (node (lf 10890808901) (lf 8880501778585630) (lf 10890808901) (lf 10890808901)) (node (lf 28628555) (lf 8954176305952852) (lf 28628555) (lf 28628555))) (node (node (lf 13906453) (lf 205173) (lf 13906453) (lf 13906453)) (node (lf 15450532403) (lf 7472300371771408) (lf 15450532403) (lf 15450532403)) (node (lf 28105870991) (lf 6767792049121324) (lf 28105870991) (lf 28105870991)) (node (lf 17624191836336) (lf 8389841758244872) (lf 17624191836336) (lf 17624191836336))) (node (node (lf 17055249) (lf 13425303909406) (lf 17055249) (lf 17055249)) (node (lf 48065193) (lf 7189589516114968) (lf 48065193) (lf 48065193)) (node (lf 111303) (lf 14042158635054) (lf 111303) (lf 111303)) (node (lf 66975467) (lf 8598062579612686) (lf 66975467) (lf 66975467)))) (node (node (node (lf 9804456457) (lf 202021) (lf 9023993147353156) (lf 9804456457)) (node (lf 6556273527833738) (lf 14183643782220) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 25684696735) (lf 6415534129699870) (lf 25684696735) (lf 25684696735)) (node (lf 120515) (lf 8880231464079424) (lf 120515) (lf 120515))) (node (node (lf 27824824975) (lf 216399) (lf 27824824975) (lf 27824824975)) (node (lf 23533014671) (lf 6415394811697168) (lf 23533014671) (lf 23533014671)) (node (lf 8177645701663940) (lf 6767241756432424) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16805841485) (lf 5216926054750216) (lf 16805841485) (lf 16805841485))) (node (node (lf 8139287) (lf 221565) (lf 8139287) (lf 8139287)) (node (lf 32664020627) (lf 8880637338491920) (lf 32664020627) (lf 32664020627)) (node (lf 54894285) (lf 8879266707043372) (lf 54894285) (lf 54894285)) (node (lf 15733664309) (lf 8595176093132812) (lf 15733664309) (lf 15733664309))) (node (node (lf 13569905189) (lf 13426111840296) (lf 13569905189) (lf 13569905189)) (node (lf 11056284949046298) (lf 6556820569615384) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 31765017) (lf 7190830224801844) (lf 31765017) (lf 31765017)) (node (lf 130687) (lf 8596688995374100) (lf 130687) (lf 130687))))) (node (node (node (node (lf 83589) (lf 17347443265) (lf 6204153822991396) (lf 83589)) (node (lf 7394315783) (lf 26218131502) (lf 7394315783) (lf 7394315783)) (node (lf 50686637) (lf 7472301445513240) (lf 50686637) (lf 50686637)) (node (lf 108187) (lf 8954172010985524) (lf 108187) (lf 108187))) (node (node (lf 71179) (lf 197939) (lf 71179) (lf 71179)) (node (lf 31856089771) (lf 33874049144) (lf 31856089771) (lf 31856089771)) (node (lf 67470015) (lf 7049402587835422) (lf 67470015) (lf 67470015)) (node (lf 64346853) (lf 8950876160432200) (lf 64346853) (lf 64346853))) (node (node (lf 21242383) (lf 215387) (lf 21242383) (lf 21242383)) (node (lf 8737021457) (lf 6767788291024912) (lf 8737021457) (lf 8737021457)) (node (lf 14649952781) (lf 7050091124785192) (lf 14649952781) (lf 14649952781)) (node (lf 66969323) (lf 8385168833792008) (lf 66969323) (lf 66969323))) (node (node (lf 14863981684872) (lf 14044983498768) (lf 14863981684872) (lf 14863981684872)) (node (lf 92821) (lf 8877339877325848) (lf 92821) (lf 92821)) (node (lf 109267) (lf 8951009841290284) (lf 109267) (lf 109267)) (node (lf 31780467) (lf 8174887770284044) (lf 31780467) (lf 31780467)))) (node (node (node (lf 9705989) (lf 201987) (lf 8390120394250276) (lf 9705989)) (node (lf 14103629349) (lf 17343528368182) (lf 14103629349) (lf 14103629349)) (node (lf 8740695583) (lf 14176644799512) (lf 8740695583) (lf 8740695583)) (node (lf 66435789) (lf 14592988194870) (lf 66435789) (lf 66435789))) (node (node (lf 11805197) (lf 220475) (lf 11805197) (lf 11805197)) (node (lf 6589011495) (lf 7469551592681488) (lf 6589011495) (lf 6589011495)) (node (lf 8036082504795268) (lf 7261196016713758) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64868007) (lf 8951426453121100) (lf 64868007) (lf 64868007))) (node (node (lf 14317311564936) (lf 200045) (lf 14317311564936) (lf 14317311564936)) (node (lf 46488233) (lf 8949356815739920) (lf 46488233) (lf 46488233)) (node (lf 8317833031813260) (lf 6345167264046124) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 67493553) (lf 7331424369671176) (lf 67493553) (lf 67493553))) (node (node (lf 16530959) (lf 14590446446616) (lf 16530959) (lf 16530959)) (node (lf 50163379) (lf 7048714587756568) (lf 50163379) (lf 50163379)) (node (lf 8600134121530516) (lf 8949360842271790) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 13237654830239832) (lf 8595176361568270) (lf 13237654830239832) (lf 13237654830239832)))) (node (node (node (lf 10228231) (lf 215325) (lf 8177090820087850) (lf 10228231)) (node (lf 61170345) (lf 14594341644352) (lf 61170345) (lf 61170345)) (node (lf 5733016363415923758) (lf 6133921711937566) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 54851) (lf 8950874281383994) (lf 54851) (lf 54851))) (node (node (lf 73231) (lf 211273) (lf 73231) (lf 73231)) (node (lf 14914706959) (lf 8877338803584016) (lf 14914706959) (lf 14914706959)) (node (lf 10890808841) (lf 8880639217540126) (lf 10890808841) (lf 10890808841)) (node (lf 32298539) (lf 12113708605454) (lf 32298539) (lf 32298539))) (node (node (lf 11422411269) (lf 214393) (lf 11422411269) (lf 11422411269)) (node (lf 5514450355327091730) (lf 7191375148781584) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 14321487285390) (lf 12392622745644) (lf 14321487285390) (lf 14321487285390)) (node (lf 30729779) (lf 6202226456402956) (lf 30729779) (lf 30729779))) (node (node (lf 17052177) (lf 14182426123294) (lf 17052177) (lf 17052177)) (node (lf 48059033) (lf 8878439388961816) (lf 48059033) (lf 48059033)) (node (lf 126675) (lf 8881053681887278) (lf 126675) (lf 126675)) (node (lf 6849983639570143324) (lf 8177087061991438) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 22720877191) (lf 197927) (lf 22720877191) (lf 22720877191)) (node (lf 8245948290253962) (lf 27431596108) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 34275684015) (lf 7471065300229150) (lf 34275684015) (lf 34275684015)) (node (lf 8530729332999330) (lf 14044574554176) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23529856647) (lf 203089) (lf 23529856647) (lf 23529856647)) (node (lf 32123999887) (lf 7189451003418640) (lf 32123999887) (lf 32123999887)) (node (lf 8177645701663880) (lf 7470929203451944) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12814616116631596) (lf 8313150821636104) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 14429703) (lf 215423) (lf 14429703) (lf 14429703)) (node (lf 8527424074368146) (lf 8951418400057360) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 28105872017) (lf 7261197895761964) (lf 28105872017) (lf 28105872017)) (node (lf 16271059509) (lf 6696319497816076) (lf 16271059509) (lf 16271059509))) (node (node (lf 5263725831013024772) (lf 26216558632) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50165419) (lf 7260508016634904) (lf 50165419) (lf 50165419)) (node (lf 111305) (lf 8950048842350644) (lf 111305) (lf 111305)) (node (lf 6886012574028577854) (lf 8597238751192084) (lf 6886012574028577854) (lf 6886012574028577854)))))) (node (node (node (node (node (lf 34309) (lf 34560931567) (lf 8598475701782548) (lf 34309)) (node (lf 30783394469) (lf 14041878660652) (lf 30783394469) (lf 30783394469)) (node (lf 65894067) (lf 6768201681630232) (lf 65894067) (lf 65894067)) (node (lf 42571) (lf 7473129837336628) (lf 42571) (lf 42571))) (node (node (lf 27017941637) (lf 197931) (lf 27017941637) (lf 27017941637)) (node (lf 6051088909) (lf 27691642958) (lf 6051088909) (lf 6051088909)) (node (lf 8950050334534814) (lf 6556683935967262) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 27576869) (lf 8880643780942912) (lf 27576869) (lf 27576869))) (node (node (lf 7259957204161670) (lf 217429) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8386960926004390) (lf 8948669620967440) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 61709003) (lf 6767379195386920) (lf 61709003) (lf 61709003)) (node (lf 66444005) (lf 6694807132445704) (lf 66444005) (lf 66444005))) (node (node (lf 41758355) (lf 11221713563664) (lf 41758355) (lf 41758355)) (node (lf 15717393941) (lf 6062590089247768) (lf 15717393941) (lf 15717393941)) (node (lf 54893257) (lf 7191378906877996) (lf 54893257) (lf 54893257)) (node (lf 34021435093) (lf 6203875723856908) (lf 34021435093) (lf 34021435093)))) (node (node (node (lf 99975) (lf 34560932545) (lf 8385584908751908) (lf 99975)) (node (lf 5299825683971458054) (lf 14592710305827) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17343126792364) (lf 7261744967225368) (lf 17343126792364) (lf 17343126792364)) (node (lf 113245) (lf 7261199237939254) (lf 113245) (lf 113245))) (node (node (lf 19668491) (lf 214325) (lf 19668491) (lf 19668491)) (node (lf 62216875) (lf 5569595485728784) (lf 62216875) (lf 62216875)) (node (lf 102083) (lf 8878989950086174) (lf 102083) (lf 102083)) (node (lf 60132005) (lf 8881057171548232) (lf 60132005) (lf 60132005))) (node (node (lf 21242377) (lf 220075) (lf 21242377) (lf 21242377)) (node (lf 10699422554935312) (lf 12388864649232) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 5984586550283110412) (lf 8879678487035944) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 66969295) (lf 8174200038640648) (lf 66969295) (lf 66969295))) (node (node (lf 41760403) (lf 17480957361168) (lf 41760403) (lf 41760403)) (node (lf 47532693) (lf 7048439709847576) (lf 47532693) (lf 47532693)) (node (lf 15725791765) (lf 17477865631788) (lf 15725791765) (lf 15725791765)) (node (lf 33353271) (lf 9020274779388940) (lf 33353271) (lf 33353271)))) (node (node (node (lf 39129733) (lf 222127) (lf 8175853332626470) (lf 39129733)) (node (lf 14105727525) (lf 14182433463354) (lf 14105727525) (lf 14105727525)) (node (lf 8471211567) (lf 8951419473799192) (lf 8471211567) (lf 8471211567)) (node (lf 57782480) (lf 7190831030108218) (lf 57782480) (lf 57782480))) (node (node (lf 23257750155) (lf 209815) (lf 23257750155) (lf 23257750155)) (node (lf 6589009423) (lf 6062589015505936) (lf 6589009423) (lf 6589009423)) (node (lf 54366919) (lf 7472852006637598) (lf 54366919) (lf 54366919)) (node (lf 12674634408839208) (lf 8881057976854606) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 47000211) (lf 203119) (lf 47000211) (lf 47000211)) (node (lf 46486161) (lf 7471888054907920) (lf 46486161) (lf 46486161)) (node (lf 14919441991) (lf 7259960945171500) (lf 14919441991) (lf 14919441991)) (node (lf 67492529) (lf 8176261622958088) (lf 67492529) (lf 67492529))) (node (node (lf 25543126158) (lf 17339225536536) (lf 25543126158) (lf 25543126158)) (node (lf 64847543) (lf 8878301950007320) (lf 64847543) (lf 64847543)) (node (lf 45591) (lf 7190829419495470) (lf 45591) (lf 45591)) (node (lf 32831035) (lf 8314800894396430) (lf 32831035) (lf 32831035)))) (node (node (node (lf 43851399) (lf 215327) (lf 8599304093605936) (lf 43851399)) (node (lf 14376787499) (lf 17343530989632) (lf 14376787499) (lf 14376787499)) (node (lf 34276212407) (lf 7048715393062942) (lf 34276212407) (lf 34276212407)) (node (lf 117443) (lf 8951424037201978) (lf 117443) (lf 117443))) (node (node (lf 4865508142411944966) (lf 212301) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 25682075303) (lf 7189176125509648) (lf 25682075303) (lf 25682075303)) (node (lf 5912387943877872708) (lf 17338547105822) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62772907) (lf 14525353983012) (lf 62772907) (lf 62772907))) (node (node (lf 28635902613) (lf 199555) (lf 28635902613) (lf 28635902613)) (node (lf 25146780339) (lf 7262018771392528) (lf 25146780339) (lf 25146780339)) (node (lf 10892384841) (lf 12530061700140) (lf 10892384841) (lf 10892384841)) (node (lf 65924851) (lf 8594763776269324) (lf 65924851) (lf 65924851))) (node (node (lf 26147) (lf 17475986540062) (lf 26147) (lf 26147)) (node (lf 25817606312) (lf 7049264343574552) (lf 25817606312) (lf 25817606312)) (node (lf 16934037458070) (lf 8878992902876212) (lf 16934037458070) (lf 16934037458070)) (node (lf 13378874294458460) (lf 8389842563551246) (lf 13378874294458460) (lf 13378874294458460))))) (node (node (node (node (lf 9739) (lf 9024756340350142) (lf 8601361919826964) (lf 9739)) (node (lf 6345029317903492) (lf 17340436379692) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 8809174868251802) (lf 7471889128649752) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 63003) (lf 14180402895924) (lf 63003) (lf 63003))) (node (node (lf 27022144137) (lf 207147) (lf 27022144137) (lf 27022144137)) (node (lf 14642600485) (lf 17482447125582) (lf 14642600485) (lf 14642600485)) (node (lf 17071665) (lf 7260371382986782) (lf 17071665) (lf 17071665)) (node (lf 30722629) (lf 8951424842508352) (lf 30722629) (lf 30722629))) (node (node (lf 74257) (lf 213335) (lf 74257) (lf 74257)) (node (lf 8386960790473870) (lf 6767375974161424) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 14651005515) (lf 7471478959269928) (lf 14651005515) (lf 14651005515)) (node (lf 34019330733) (lf 7328538151626760) (lf 34019330733) (lf 34019330733))) (node (node (lf 78361) (lf 12388846814736) (lf 78361) (lf 78361)) (node (lf 21181182003220) (lf 6555171302161432) (lf 21181182003220) (lf 21181182003220)) (node (lf 107209) (lf 8880228779724844) (lf 107209) (lf 107209)) (node (lf 34021419701) (lf 6204150601765900) (lf 34021419701) (lf 34021419701)))) (node (node (node (lf 83603) (lf 131837) (lf 8315628480913444) (lf 83603)) (node (lf 8104935923207842) (lf 12806293058614) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 33873291436) (lf 8950594840072216) (lf 33873291436) (lf 33873291436)) (node (lf 32815693) (lf 8950049110786102) (lf 32815693) (lf 32815693))) (node (node (lf 44898955) (lf 213303) (lf 44898955) (lf 44898955)) (node (lf 62218925) (lf 6343651677450256) (lf 62218925) (lf 62218925)) (node (lf 11427678725) (lf 7190414955148318) (lf 11427678725) (lf 11427678725)) (node (lf 27577895) (lf 8954174695340104) (lf 27577895) (lf 27577895))) (node (node (lf 28089589389) (lf 204131) (lf 28089589389) (lf 28089589389)) (node (lf 23802501777) (lf 6767925729979408) (lf 23802501777) (lf 23802501777)) (node (lf 31864494733) (lf 7473128226723880) (lf 31864494733) (lf 31864494733)) (node (lf 8953285932850350) (lf 7330049980126216) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 49100427) (lf 13423423281176) (lf 49100427) (lf 49100427)) (node (lf 93751) (lf 8878027072098328) (lf 93751) (lf 93751)) (node (lf 6128982939130169364) (lf 7190004785768494) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 66973415) (lf 8317824282959884) (lf 66973415) (lf 66973415)))) (node (node (node (lf 43326085) (lf 215313) (lf 8319477040074790) (lf 43326085)) (node (lf 44388005) (lf 17479754382394) (lf 44388005) (lf 44388005)) (node (lf 17062196783) (lf 6063278089326622) (lf 17062196783) (lf 17062196783)) (node (lf 52837) (lf 8950049647657018) (lf 52837) (lf 52837))) (node (node (lf 27560059533) (lf 220481) (lf 27560059533) (lf 27560059533)) (node (lf 14910510631) (lf 6555170228419600) (lf 14910510631) (lf 14910510631)) (node (lf 54365831) (lf 7262020650440734) (lf 54365831) (lf 54365831)) (node (lf 16042568028328) (lf 8954175500646478) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 76309) (lf 210291) (lf 76309) (lf 76309)) (node (lf 7933291059) (lf 7050087903559696) (lf 7933291059) (lf 7933291059)) (node (lf 6020685853485732878) (lf 8948810818018348) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17624191848656) (lf 8599298724896776) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 33311) (lf 13424498599966) (lf 33311) (lf 33311)) (node (lf 25683644055) (lf 6556270813797400) (lf 25683644055) (lf 25683644055)) (node (lf 60951) (lf 8879679292342318) (lf 60951) (lf 60951)) (node (lf 66451179) (lf 7330050785432590) (lf 66451179) (lf 66451179)))) (node (node (node (lf 70153) (lf 205089) (lf 8177093504442430) (lf 70153)) (node (lf 5372024290913567754) (lf 26894725192) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 25684700847) (lf 11840987879454) (lf 25684700847) (lf 25684700847)) (node (lf 118467) (lf 7191381591232576) (lf 118467) (lf 118467))) (node (node (lf 23526186631) (lf 210255) (lf 23526186631) (lf 23526186631)) (node (lf 32128197295) (lf 8948394743058448) (lf 32128197295) (lf 32128197295)) (node (lf 31325523653) (lf 6345029288220712) (lf 31325523653) (lf 31325523653)) (node (lf 121453) (lf 17617721009726) (lf 121453) (lf 121453))) (node (node (lf 7471476828873860) (lf 213919) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 32664021683) (lf 8950868644239376) (lf 32664021683) (lf 32664021683)) (node (lf 11827525788405776) (lf 7049679344792620) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 125557) (lf 6695219986180108) (lf 125557) (lf 125557))) (node (node (lf 91811) (lf 13216704909347) (lf 91811) (lf 91811)) (node (lf 25817075864) (lf 12389938391064) (lf 25817075864) (lf 25817075864)) (node (lf 23374361) (lf 8879267780785204) (lf 23374361) (lf 23374361)) (node (lf 66448109) (lf 9018489146722324) (lf 66448109) (lf 66448109))))) (node (node (node (node (lf 69253) (lf 17557085609150) (lf 7329778860313636) (lf 69253)) (node (lf 8034429470852228) (lf 14591925725230) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 49113773) (lf 7050088977301528) (lf 49113773) (lf 49113773)) (node (lf 128733) (lf 8951423231895604) (lf 128733) (lf 128733))) (node (node (lf 7048439726935172) (lf 201009) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 23801976485) (lf 17483244043348) (lf 23801976485) (lf 23801976485)) (node (lf 99007) (lf 8949221255833630) (lf 99007) (lf 99007)) (node (lf 64344805) (lf 7473132521691208) (lf 64344805) (lf 64344805))) (node (node (lf 4464137) (lf 221527) (lf 4464137) (lf 4464137)) (node (lf 6589012497) (lf 8878438315219984) (lf 6589012497) (lf 6589012497)) (node (lf 14649955853) (lf 8949360036965416) (lf 14649955853) (lf 14649955853)) (node (lf 17074789935) (lf 6203737748031496) (lf 17074789935) (lf 17074789935))) (node (node (lf 40185493) (lf 13216054804496) (lf 40185493) (lf 40185493)) (node (lf 64318131) (lf 7258858749180952) (lf 64318131) (lf 64318131)) (node (lf 43603) (lf 8950872402335788) (lf 43603) (lf 43603)) (node (lf 16868812368052) (lf 9018900389843980) (lf 16868812368052) (lf 16868812368052)))) (node (node (node (lf 3412485) (lf 199555) (lf 8388196248887332) (lf 3412485)) (node (lf 86569) (lf 24470417462) (lf 86569) (lf 86569)) (node (lf 8740697631) (lf 8880500973279256) (lf 8740697631) (lf 8740697631)) (node (lf 113357) (lf 8880504999811126) (lf 113357) (lf 113357))) (node (node (lf 44906123) (lf 212283) (lf 44906123) (lf 44906123)) (node (lf 62216845) (lf 7047339124469776) (lf 62216845) (lf 62216845)) (node (lf 28642218693) (lf 8949633572697118) (lf 28642218693) (lf 28642218693)) (node (lf 64872167) (lf 8951014136257612) (lf 64872167) (lf 64872167))) (node (node (lf 14313150027912) (lf 202089) (lf 14313150027912) (lf 14313150027912)) (node (lf 50684591) (lf 7471613176998928) (lf 50684591) (lf 50684591)) (node (lf 31867640461) (lf 14591109146664) (lf 31867640461) (lf 31867640461)) (node (lf 62773937) (lf 7330462296989704) (lf 62773937) (lf 62773937))) (node (node (lf 10765) (lf 13770107686936) (lf 10765) (lf 10765)) (node (lf 10915272581735446) (lf 6415395885439000) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 32939281045) (lf 6556823522405422) (lf 32939281045) (lf 32939281045)) (node (lf 6777925770117435480) (lf 8601223407130636) (lf 6777925770117435480) (lf 6777925770117435480)))) (node (node (node (lf 51726981) (lf 220441) (lf 8315629286219818) (lf 51726981)) (node (lf 46486181) (lf 14044996081728) (lf 46486181) (lf 46486181)) (node (lf 17062194719) (lf 11566109970462) (lf 17062194719) (lf 17062194719)) (node (lf 54887) (lf 7473130642643002) (lf 54887) (lf 54887))) (node (node (lf 14041896524426) (lf 202053) (lf 14041896524426) (lf 14041896524426)) (node (lf 8468057615) (lf 7258857675439120) (lf 8468057615) (lf 8468057615)) (node (lf 14112034373) (lf 8950870523287582) (lf 14112034373) (lf 14112034373)) (node (lf 28628523) (lf 17488603052152) (lf 28628523) (lf 28628523))) (node (node (lf 22295061) (lf 203659) (lf 22295061) (lf 22295061)) (node (lf 7933290003) (lf 13213498376208) (lf 7933290003) (lf 7933290003)) (node (lf 32132404879) (lf 7049267027929132) (lf 32132404879) (lf 32132404879)) (node (lf 17624190787760) (lf 5780013988191244) (lf 17624190787760) (lf 17624190787760))) (node (node (lf 12817) (lf 13426109218846) (lf 12817) (lf 12817)) (node (lf 48065177) (lf 7259958260816920) (lf 48065177) (lf 48065177)) (node (lf 126681) (lf 8880503926069294) (lf 126681) (lf 126681)) (node (lf 66975419) (lf 7331837491841038) (lf 66975419) (lf 66975419)))) (node (node (node (lf 9808650761) (lf 204069) (lf 8319482677219408) (lf 9808650761)) (node (lf 8245948290520738) (lf 14595952257100) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 34275686063) (lf 6556271619103774) (lf 34275686063) (lf 34275686063)) (node (lf 120483) (lf 8950600208781376) (lf 120483) (lf 120483))) (node (node (lf 27829019279) (lf 218447) (lf 27829019279) (lf 27829019279)) (node (lf 32123999911) (lf 6556132301101072) (lf 32123999911) (lf 32123999911)) (node (lf 7614145052117128) (lf 7048716735240232) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16805829165) (lf 6202088480577544) (lf 16805829165) (lf 16805829165))) (node (node (lf 14430743) (lf 210303) (lf 14430743) (lf 14430743)) (node (lf 6556824359486610) (lf 8951006083193872) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 54894285) (lf 8949635451745324) (lf 54894285) (lf 54894285)) (node (lf 16808995429) (lf 9017388561344524) (lf 16808995429) (lf 16808995429))) (node (node (lf 13566757381) (lf 14182428744744) (lf 13566757381) (lf 13566757381)) (node (lf 11056284949042202) (lf 6767926803721240) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 111317) (lf 7472305203609652) (lf 111317) (lf 111317)) (node (lf 17347440239) (lf 8315626333429780) (lf 17347440239) (lf 17347440239))))) (node (node (node (node (lf 99973) (lf 17347441217) (lf 6696735035905060) (lf 99973)) (node (lf 13838868007) (lf 17340704815150) (lf 13838868007) (lf 13838868007)) (node (lf 66421429) (lf 13214572118040) (lf 66421429) (lf 66421429)) (node (lf 128715) (lf 6768205708162102) (lf 128715) (lf 128715))) (node (node (lf 3938827) (lf 199987) (lf 3938827) (lf 3938827)) (node (lf 45438629) (lf 34134097016) (lf 45438629) (lf 45438629)) (node (lf 98993) (lf 7190140077239326) (lf 98993) (lf 98993)) (node (lf 62245573) (lf 14183087250504) (lf 62245573) (lf 62245573))) (node (node (lf 4463113) (lf 217435) (lf 4463113) (lf 4463113)) (node (lf 8737020457) (lf 7049263269832720) (lf 8737020457) (lf 8737020457)) (node (lf 5984586550283113540) (lf 7190828614189096) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772911) (lf 5992768952880136) (lf 62772911) (lf 62772911))) (node (node (lf 79387) (lf 21915299856) (lf 79387) (lf 79387)) (node (lf 125621) (lf 8947708622027800) (lf 125621) (lf 125621)) (node (lf 108227) (lf 14591646017580) (lf 108227) (lf 108227)) (node (lf 33354359) (lf 8315625259687948) (lf 33354359) (lf 33354359)))) (node (node (node (lf 18094597) (lf 203659) (lf 8174478943081510) (lf 18094597)) (node (lf 6587436553) (lf 17479217511478) (lf 6587436553) (lf 6587436553)) (node (lf 17062723127) (lf 8880638412233752) (lf 17062723127) (lf 17062723127)) (node (lf 48719) (lf 8881054755629110) (lf 48719) (lf 48719))) (node (node (lf 20193805) (lf 197951) (lf 20193805) (lf 20193805)) (node (lf 8468586027) (lf 10464719286288) (lf 8468586027) (lf 8468586027)) (node (lf 8036632260609156) (lf 7472302250819614) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 60657319) (lf 17344721121356) (lf 60657319) (lf 60657319))) (node (node (lf 14317311563912) (lf 203117) (lf 14317311563912) (lf 14317311563912)) (node (lf 25950509713) (lf 6768200607888400) (lf 25950509713) (lf 25950509713)) (node (lf 8318658068976780) (lf 6415536008748076) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 62759601) (lf 8175849306094600) (lf 62759601) (lf 62759601))) (node (node (lf 5155429569463331854) (lf 14594741413912) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 48064167) (lf 7189452077160472) (lf 48064167) (lf 48064167)) (node (lf 8600133718083732) (lf 6768204634420270) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 13238136269754456) (lf 5851894829828110) (lf 13238136269754456) (lf 13238136269754456)))) (node (node (node (lf 10231303) (lf 218397) (lf 8319477576945706) (lf 10231303)) (node (lf 8174891678910600) (lf 14594320926272) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5733016363415919646) (lf 6345027946043422) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 6381115388755739682) (lf 14181208202298) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 6316368399) (lf 213321) (lf 6316368399) (lf 6316368399)) (node (lf 23802500775) (lf 8947707548285968) (lf 23802500775) (lf 23802500775)) (node (lf 14112034313) (lf 8951007962242078) (lf 14112034313) (lf 14112034313)) (node (lf 28087851) (lf 17611278558734) (lf 28087851) (lf 28087851))) (node (node (lf 24333593235) (lf 215971) (lf 24333593235) (lf 24333593235)) (node (lf 5516420955310679586) (lf 7472850127589392) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 16383207117966) (lf 8878854390179884) (lf 16383207117966) (lf 16383207117966)) (node (lf 6669628066400871474) (lf 7328126371634188) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 19799807111184) (lf 14590448019486) (lf 19799807111184) (lf 19799807111184)) (node (lf 50686633) (lf 8948808133663768) (lf 50686633) (lf 50686633)) (node (lf 108183) (lf 17340694589486) (lf 108183) (lf 108183)) (node (lf 13378874296035436) (lf 8317824551395342) (lf 13378874296035436) (lf 13378874296035436)))) (node (node (node (lf 27017941639) (lf 200999) (lf 27017941639) (lf 27017941639)) (node (lf 88621) (lf 17344731347020) (lf 88621) (lf 88621)) (node (lf 34275683999) (lf 11978426833950) (lf 34275683999) (lf 34275683999)) (node (lf 117349) (lf 8880506341988416) (lf 117349) (lf 117349))) (node (node (lf 27824823943) (lf 204113) (lf 27824823943) (lf 27824823943)) (node (lf 25681546895) (lf 7259819748120592) (lf 25681546895) (lf 25681546895)) (node (lf 8177645701662856) (lf 11842330056744) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6561611424266754092) (lf 5780013451320328) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 40185491) (lf 217471) (lf 40185491) (lf 40185491)) (node (lf 8527424342803602) (lf 17336668057616) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 107215) (lf 7472304129867820) (lf 107215) (lf 107215)) (node (lf 16807930421) (lf 7329638200133644) (lf 16807930421) (lf 16807930421))) (node (node (lf 5263726380768838660) (lf 17339899508776) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 50165403) (lf 7471614250740760) (lf 50165403) (lf 50165403)) (node (lf 111257) (lf 7472854959427636) (lf 111257) (lf 111257)) (node (lf 6886012574026480702) (lf 6909213512072212) (lf 6886012574026480702) (lf 6886012574026480702)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32f87fa4959e7a41d876243f8445860c70288184fe12c9e921279e4a357a1be1029e7611b841a79b83d202784120299df278785221c382867a59e9e3708fde13d87fa79e87623c984463ad910686086c9379c70288184fe1279e4a86f840a79d846e0f48dce13c85fa17d9e1279e80be1d8844243e90fe41b9076469926a41c913e4958de610b806a02780ae0299df27a29e1e04f89460a18029379c4b27a4849e7928d5e1029e7611b8cfe3508d4e3529e967a29e9e2518eba3638cbe1b28efa379800a25a620713f841a79b83d200c815e10b9df235085227a561bf106a1be127a16987dcdfa2868a3a8539e8986fc5761069e6e0f4a1be79e849e79290df164858e7a69e1237381661fe84f935cd2924374ab325380d22ac8d7226861bf1069e6e162849e792440b1c083d21029e1e029a1f610b8cca86fa0f9880c50a87fc80679761bf0a3870286f61fb36b84d587dc40a787846e1c0841a0f4853e797849e12ca1ee792a16a7a4875e15a8d5e83e91124458eb63b2907641f9e9e43f925a341844a0068cbe1e6cdae1599e9515ac4fe106856a79b457f7979e6e85a857e1e69e7987bde5e13f846e106a1ee79b61e743e92ce44a61bf1ee82d1102c40a797853e1c083d286f8cc633288061be805213d61bf1c083d210b803200d88061be8ce613d618b0279df200c841a79b83d21489e963c1c80686f440b1c0841a79b83d21028f064a9c5061429df27a5809e350842d3c1c702879875e10284b27a484c2106849e85a9e4a11b9e6e0f48f063328d42353841286286f67a59e8a286805236b8a3a1359df244381aa41b821e44a864d3c1c70287c9e9e3418d5e1069e6e0f4842e00d806a02780ae1bd9df27a28ce63ada1de2518b4e867910e2868a3a41b9e964a98e223ec8fda3c18f6a7a861f30f48d4a3b2842e00d86f5102c4c211b870210684fe102849e12c9e4a85a9e9235785667a58dae34084d6443906e49a9276363a1223ec8ef67a78eca3c961e7130846e1069e6e87984fe87bc49e12c9e4a85a9e92357844643f9076444856b87784d677c8dae15a9e9587acfd63c961e71c0a1e3130846e1069e6e0f4849e12c9e4a85a9e92357844643f9076444a1de77c809e10b8d427a58dae14284d5877c14214184d1106c55610661db43f8a874b49111126c49a0f485be87584263308cc62a161d700b80321188cd613c61d30a186b9873c1421388db636b9e9a872ce6e7a5618342091451ccc3d21cca181871c94a02b8d4e25e61c325280ae353897d86fcdc213d61bb4b3910d86dc4461afa1b343f92d244f4a87118804213c4a7b2a18c2a29e61ab4ab91ad12bceca1be441b12b83d28699e8a86a841a86bc736108441b0299e1e0279df201a803600c89460f48cc63328cfe34d8d42352841a7a49e967a78a3a2d3896a46991ae41b907e43e910e494927e86b9e5e0f28dae05085161378dfe1f88fb221661af13c857617285c616f9e9a7849e4a3698d5a02f83c632f84523ae875e1bd9e7586ac4ae0f4873610761a70f480ae3538425868d27e864d2ae43a59f33468082100540b6ac940a1c19e3267c842e1089e6e12c849e5019e9167cd9f278784ae108841e3318d4a00c9e9e13d870e2019e7567cc0a612b841d503c1661888d82502842e3318d4213c85fa3a954078649e4a360862212099f21cd9ab23578576501940a503803601a809e02b84120299df285e9e8a7878d0a8679e5e17e8ea63ab8dc23f68e21867c142866906e43e910e11184d21d7869e1f886ee79d619b469a1970ad8969864de4a50286226a2a16a863c58e1649e127a6816637384f1862ccfe3509e9636b84d6861cdfa44392ce49d61831fda17f1bb86f200d8cca10b617b77c8622784827208995f985dcc6a2fb8c8d85cc3ca02f859a11250c74bc90c57a0cd4625c5e6734f8fe5085cc4229d421308480420855e5b59396f23bf96fd795de8e7a98a3a77d5e4702e8d5e1125e3f0de958d786de1a78f9e561629e59786de1a791857e7905e1b165857a79a5e077a09e0678685a27995e0716e85a67815e837969e0e16a9e8185bd2ba4af91994b0cb3a2de8b763b789563e089da4b091c74a691c585ade4a79b857a79761672fe8b2232361632ce8bee2f3615f120847278d615b27989de2f34ecf2f38c4a3b38cfa3ea8f65855c3520196153264899611a49ff357844d27cc9fe2ea89f1853c94a2db8d46260614b15d81be8524dc73728dc6312614b5c481c65cb61474b79205850d20a4af90b984fca06290613b2bc898e2b061372638af22ae61333eb902584bcb0a31b8c8984acdce13e61273d8891147dd0d6493930146ac3461fa416f204816e13d4ae727089622b991aa4b491f5848cdae37d4e1f1818469382ce0a3878cf9847c3560e1611b219a1171a7876d844c2ee0ac8329843c69e1c65457516945633e610b2fa8f75841c33a04487cd301cb2e2e18c062d66103056816231260ff33b8cc6029842d83ec28e1bd60f70f083f9) (ReplayFast.packedGroup 6 0x3298cb63ae9e1e0059e9e029875a1138d4a10b90fa151854241b9e9677c927687d401b10284b27a4849e7928d5e0f1846e1069e6e44f907643f801a79e858a1d88445006c40a11b849e79284b27a48d5e44f907643f85f21069e6e0f490de102846e1279e4a12c9e92357913e41d90fe17c807e0069e9e1d187fa6d5401b102849e792913e41d90fe0f1846e12c9e92357844a02f9e12059801a17c9146420925e0f48d063ae8cbe368853e13c45f30f18576111844a1d880be79e85f278443cf102846e01f841a79b83d213f91ae3318d363508d4a7a49e967a785221429df2797815e13c84f615d87e288087fa79d9e7a0f38eba1279e4a357876286d51af13f83d246b9df20278a613f4cfe23f4a101501c236784526729a898146bc4fe42bd0ae0db9e1d42bc3d2029874e10b4a631cd842d294ca622948c49102c3d210284fe86b840a1069e6e3509e961489df2379c736379508f42390ad405d0162424d1f17f9e11342c94a26044af0368bcd102c73612b9e9e01fa1827a28d1e3428d427a58de677c8a7a28e9ab214f9e5e1028415379c3d20278562107441736b83ca0508a3a1054d0b12b9e9e8609e8a34789460f4842210a853e158856601a80a6797840a77c9e9678783ca0508dae28e8b4e136896a44392ce46944af0f48d4a12b875214f84211c3c0ce11846ab4b4912d15fcd4a0f4857d12bcd4a0f484ae15fc74610844af79785667a58dae10283ca1d485628609df27a2814228e8d16105e186136440b797841a79ba16a160840a0339e11102de5e1069e6e0f4857685a85861188d767a6407f12b86aa13f807e7a78566379407f1c084ae0f4807e10a80a6787809e77c806a00d86aa13fa1827a28946862840a1f8841a347870e79d86ee14f856615f9e5e7a592660508a3a136a1ba866407f1aaa1be1aa84fe12b8d428659e5e1069e963529e9e499841633f8cc21c0a1827a2894686283d201f814228e8dfa49d927e41b907e44391ae136896a15da16a2d28b4e1189e1e01182e11aac4ae1c0841a79b83d2108841e350809e7a5a1de50144af876846e862840a1f887021069e6e0f4849e12c9e4a7a48d5e1aa8d4a10b803601a809e02b80a612b9df27a29e1e79d8946342940a797a16a1f9850679ea19e24b8a3a2138fde7a5540b0f4a18a10287e21c08d4a10b803612b9e760299e1e0279df202b80321069e6e13d8dc27a5852250246ab7a786aa85f9e751aac4b27a48d061279e4a357a1da11ba18a102870210683d21aa869e1c39e1e029842e3508d4e7a59e8a251a0fe797a16a36b844632f90fe4b4925583fc70283f80a6862840a1f883d213d815e88192a585fe1da862840a1f8870285f8702876a18a10287e21ec884985fc3d285f61db11ba18a10287e21c0841a0f484fe14f9e5e8829e7612784b2792a16a7a48d5e158856677c9e960508dae340a1da136875e44386f241b8eca49a92767a78d8e3bda121882c53e79784fe862840a1a785621599df27a5814236ba1d987bc9a625f61db797846e106849e12c9e4a85a9e92357844687684d9878d2ce43e618b0f19e4a12783ca79787020f4a18a8658d421518421862c3ce79d83ca79783d213fa18a107619714f9405102c7021069e6e0f4840a86584fe108841e350809e7a5a1df1489df1865c70210283d28658d421598421865c40a3799e9e501853e79792667a58d121c0a1827a2a19686fc56277c61970508a3a86184dd860c3d202b8d4e10a617b344894601f8a3a25a8efe37f54073799e9e7a587021069e6e0f4a1a6108841e7a28cc234d802e02780a67a49df229e9e1e28ea17a1c394063a99e761df8e1d499de961c0841a79b83d23688da636b9e9a797853e869841e7a2803202784f277c8a7a17e8a3a85e4de77a587020f48d4a108842a01a809e02b80a677c9e8a7878de636b853e7974de77a58d1628e894637e927e41f91ae86544131b28016110440b104853e102456b49d8df9102c41237984b27a4849e7928d5e86f840a79d846e797a1ee15a86a2444907643f844a006a1827a58d024996183159841337984b27a4849e7928d5e86f840a79d846e1c0841a79b83d2860803200d806a02780ae10480a677c9e8a7878946342870e7a7a20a797a1e2877a19e1a891162868a3a41f9e964968fde32f8da2388620b0a19e8a3428946357940a3708fde13d8e221fe8a1a79e876211190fa43f906e41d91a644f896a1b28b4a3ad8f2d502de8a77c9e9629e8a3a502618337984b27a4849e7928d5e86f840a79d846e1c0841a79b83d210b8cc633f8d423538d4a7a59e8a7a789463ae926679792a605784f606887fa0879e7a193876244c8446503d07e44052a70f4842e3539e8a3509e961069e6e77c8a7a28e940e85e526787e8dae448908b32f908a4994de71c0841a79b83d213f8de64a99e5d379c4fe12c9e921279e4a357a1be1029e7611b87020f4a2063799e9a860842e3318cfe3508d4e35284f67a59e8a7a78da62518eba)) (q (ReplayFast.packedGroup 6 0x158dbfa4088fda21444b315384f5106cdae3699e5e17e9e99105c01a78c83c21d7877e792847211143cf050801a78c807a79e83c243883ce13684d23288dae1f887e683d84027a59e7611b870215783de79b848e11c9e927928d6a1df846601186ed0f3d0e20069e3201e83c2445907e45083ce792841610083f23468d0e11c84b27a54417445907e45083ce792911241d90fe49d91a643884c20069e3201e817679e9db21c0841a7a5857236b8d1a83d846e11e9e9224f84167a7870a1c4a17a79d9e1e7a28d321f387de1e087860cd853f8568bce3598d9d105de4a0069e32438807a346a0f611e9e9211b870249d8d2e1f387de0c2853e79d87a21c18f5a78784163cb8b6e7a2453f34b8eca3c98fb2848441b1c0801a78c83c21069e9e34e853e83d8c9e111875e1d89e760f78eca3c988361bc453f0069e3211c847a12cde6e127ce867a4441b0069e32348a0f611c855e79b43cf43884c20069e3201e817679e83d60f39e9235a841a79d849e12ca0f611b8702006853e15c877e24f87cd14fcd6a0f5877e157845e11980ce398861512cc7020069e3233f8d1a3488d267a59e9e7a28eca2528e0a3c9449f35a83d60069e320f0840233f8d1a3488d267a59e9e7a28eca252844f3818cf9106c3ce7a48d6a0f590e20069e3201e83c21f9841a10083f23298d1a3488d2611b86be1b19e967a79e8a1d782861199e1e00b8e1a853441b0f39e9235a9276469801a78c87021c1870a7879e9e12a8d2e36789a61069e8a0278b6e3868f327a58fb236b8d1a37d441b0069e3201e894634984162599e962d2840f3f78f310f3d276438801a78c807a0f08d0e83d840211b848e79b855e24f83ce7a5440b0279e890f3cdae1c08dfa1058a1a7a2809e79d877e1f3409f0069e321c1870a7879e9e02aa14d006c40a1278019008c4da0088cbd01fc35e0d68065006c40a11b83ce0069e5e792841a85a84b27a48d5e01f854641b912a79b840e0278649103c40a11b83ce0069e5e792841a85a84b27a48d5e01f854641b927649a85661589e9677c8d021058d9237e9e8a2698a1a871409f103809e1de8731027c41a79b891e79e407f1038726006841a85a9e5e0f3807e79b8dae36d9e967a6844e69e809e79e853e6aa89223999ea114fc07e103872611383ce10284b27a487b22509aba87c9ea23da9e9d113c01a1e69e5d103de4a10284b27a48d5e006841a85a9e5e0f2846e79d844e444907643f8446112a1721d880127849e7a1038db67a6860a41a853d103de76102846e006841a85a844e443906e44a83ce79b840e193824686f440f006841a85a853e792840a11b801a79783ca106a16a12c9e92357844e444907643f84461d89e7a85c9e1211280b24a2910e41b912a10383ce79b860a7a6864a1938e36246821e2a2820a23a8736212444f792840a12c9e92357801a106a16a79783ce11b807e11387421f887e679e873624b8849027c01a79783d236b8db67a59e9a350809d1d0c3ca13584d232d8012007844a86c86c5113c01a79790de050a1bd027c42e182809e11345470f290fa443844a00484d9103c5461039e76420805200c801a106a16a7929e5e0f2840a11b83d212c87267a4842e3578cca111875e1bd45471039e76420813a00c801a106a16a79783ca0f383d243f907644484da36b9e96350872610b440f420813a00c801a106a16a79783ca0f383d210390fe41d91121368dae7a58d42298440f04e8546420840e00c801a106a16a7929e5e0f283ce102846e01f9e6e0f48446112a1721d787620059e1279e81f21829e9a36d84da4439112445906e41d907e44a928a450864a38c891a3fa890e1f886c61d08eba10b8d4a7a751af4bc92b1437c01a79783ca0f3879a13650af445940e85c45477928546102440f103908304e906b10284b27a4801a106a16a79783ca0f3846e79b85621599df27a58dae34084da443906e44a9276193817e37e474736d9e99151cd5e12c9e91103c41a006a16a1039e120f3841a79b823609e95e1150d06a00a440f0559df210283ce01f9a7a10390ad14fc3ce01f873669e444f77c83ce01f841a79b9e1209c8226579401b14f844e373873600687e210284b27a483ce0f484f600c815e4a9444f1cd840a12c841a00687e20f4844e3a98d42370842e00c84f5113c546420401b102844e12c841a00685463a9401b0069e761c983ce01f8745113c01a79d8726102849e79283ce01f90de11385421d1c8066a94543784807e1069e6e15084e677c82720899635113c44e1508745437cdce1c9840a1279e4a01f841a79b83d205985fa13ca12a150881a77c9e7a162827e0919611420c41a10284b23a9474777c807e1069e6e7848272089858e584444f0f3807e1069e6e0f4a18e69e401b0068742102849e792844e1d89e7a14f90811d0c40a1279e4a0f1807e1d187427a79e1e3ae82861b150830f3807e1fe9aa5113c01a10284b27a4849e7928d5e0f183ce11b807e0f486be87486ba) (ReplayFast.packedGroup 6 0x1bfde5e0a487e2008801a78c83c21fd9e7a3a18e8e39b9e927a89e9a06c8ff23568db61699df238c850e4a584d646391210a5c2920069e3276c805200d82961bf84fe201880e797850e1449df27a581b2206ca5a29b8c491bfc01a78c828e78780820a486da01187e200883de0f0874220187f624f9e5e79e853e15987127a786ee7a5a1fa1bcd1164ab90ea0fe846e1f346ef24f855e1bacfde21745670069e320f0840243892ce443a1fa13584d27a58db6052855e7a69e121789a7914fc5761659e4a12884590a4c0220f7801a78c83c21c8856614f86f21bb8cca33c8eb63b280360a39e9e7878d22020871210090ea43b92ae4a4927e4aa893e212885214c855e3ec9e5e7a58f0a36b8b4a2d38dfe0a49e891b7c4a2119453f1598722008801a78c83c21de877e79e9e4a24f884a15685321579df27979e9616583cf36b81420f3a1ba13644bb12e87de3c98f2e31d8bf614f8b7516cce763a18e967a69e967a88d6236985b23fc8e31162c31e1f445671c88022105c4fe24f88490a4ca1a26040230f7801a78c83c276c9e6e008846e11c848e7929e921df8d6a119804201180d60a486ee1bf87021ca872e3328ce63b49e1e7a787320208d2210090f2367924a269a15a46c9e8a2518b4e259429379b801a78c802211c9e4a11b877e0f7848e7a48d6a11980d6036804676c881a3328ed21b78bce1f58c02367402379b83de0069e320f084161df82921f8858a15d8d667978502159890e11984aa1c887422039e922988cf23ad86ea3b29e9e2d990e24b3910e49484b2008814a7a686067844b670069e320f09db20fd83fa1c4806a021807a78780667a29df28408b660b84a630069e3214085760f783c283e8a627879e9a02086060fe9e12438814a4b3910e134490f0069e323368d7635a9e9a7a48d0e29845671f89db200b804603680d6033890e7848ed23b286de2f385667a74d672018291162c7e21df83de0069e32162890e116846a12a8d767a49e9a343a1fe298c3de0069e320f085021618db613591164ab90ea0fd83fa1c0808283e9e1d243c77e0f78046206c7221bd459305284b1162c7e21df83de76c8cda1ba8ed23b286de11a9e9e00b80da03580ce2f39e1287f85670069e3234883c2160850205284d244592ae43a83f61c49e1e0cd82d10a4c4161df83de0a48566336858a11a45670f7877e1594293105877e0f785920a4858b0118589164c4161df83de33685671c886f10a4de6e105877e15983de0069e320f0846612a9e92343859279785021c886f21bb8eb63b282960a4828e7a79e1e02087120fc90e243992ce4b4910e494912e0089e9a180860679e8392784814a12c864a21b8866642402336d8d5a008459310585921df85ee0f787221bc8ce613d854e3a945931df83de014858b1c886ed159c3de15d8566010805211a8cda1bf456715d83de162846a01180ce1bf9e123398582159458b15d8cd635d84fa7a68586797441779b83de792841615d858e85a85921629e127a69e7a0598dce20684f9105de4a79b83de0069e320f09db210592ce438872224387420fe806a0008006021808201e9e8a7879df2252828e0b482e20cd832e2d98a623328ed63b4a1022f3806626580d225e8a56312880a0d886ee1de838d298c28e0f7801a78c83c283e86fa1d787e2201844279790fe2a184d11d0c7220069e323489e9e3b28741243c3de0069e3213f851a140851e77c9e5e7a5815e3c147430069e3233f8d1a7a58fde3c9441b34e801a78c806a021808201e9e8a7879df22528b6e49944177929e6e105872210646177a59e9a3698df5105d10e43e83de0069e320f0875e105844232b8d6200480be7a69e1218584da7978dce17e816620184f9185c3de0069e3213f851a1409df2797815e20185fa13a441b7929e6e0f7801a78c841a1bb86160069e321f883c287f856344390fa13584d232b8012112441b4439e4a79b83de0069e320f0805200d80620a582920a39e1e020841a15886f23328ce63ad8eca7a78d221c483fe43a90ee4ab929249f92aa1cc874213d854e7a5890e3c28fb23ed9ea22508851243c01a78c8d222d28b4e7a289821e6ca1a37e47430069e320f0871244390fa79b9e5e15184d61368d6200481420529e9a1109df278487420069e3202083c21c48d220ff90ea4ab927e43992d244b856e7a5864a848891a2198fb679e9ea218290151d0da7a1829e7a224838662f47330069e3213f850213d9e5d158c01a78c8562185c50287f45631f8801a78c83c2135a1fd106c01a78c910e43e9e4a79b83c232b8446112801202f9e1210687e287f84b30f08502134441b368801a78c828e78782920a5805279b83de1bc8ed63b48eca7a787121069e9615884be6829a1612c9e5e36d9e9a1829e7a2248386628441b3688dae106856713e9e5d158c01a78c8712368856213e9e5e36d8e627a645630069e320f08da212c9e5e36d85027a684d21829e7a2198892225856225090220e1992d))) (q (q (ReplayFast.packedGroup 6 0x4a082827a586161589e9e3aa893a165c7ce1c0874a67c9e1d158c02279d801a78c83c21c28fb667c9ea2787893a134c73a1f342830089e760069e320f09db20a09e9e1c28402021808201e9e8a7879df229a892e1ce83ef15b861d0a0c78a0069e320f0841a100870224b87cd062d14241e832e11b802279d801a78c83c23298d220fa9e9e0629e1e0a186c21d7892e1cf87cd062c01a78c8d227a78d1a7a58d267a2832e0fb8caa32885760f080aa2dba14e2868a6a77c8142136911e492909206284d279b85ce1769e4a78480be00a874a0a082e1134c32e0069e3211c82263479e490cbc02279d801a78c83c20cb9e4a17385e618085fe79b9e5e7a69e121408db616c911644892ae46390ea4a083f21c087061c29e1e7a7840a33f8d26346840f7a29e962db840d102c02279d801a78c83f21c29e9e1c19e1e0f083fa01a80861069e8a7a5879a853432f15d802279d801a78c83c21029e5e1659e963468dae14484d21c087061c29e1e7a7832e1a780024ab9116136800600483fa1b78441000c3c243a91020fe8002110432f0069e321448d1a0f09db287e856244592ce4ab90e244083fa01a8002021807a11284427a29df23558d5e1d7894a3518b6e8538a667a4897e0b98a560b889e6277832e017828a3b345971029e5e15d801a78c83c216587e217d850279b85da1779e127a6814a36d8d6242b84e117dc59620087fe1f8840a79785760089e760069e320f084d215887061c292ce7879e9e43886ee10683f9165c02279d801a78c85f613487021c29e9e3f7892e21444d31029e5e0069e320fc85964389e124b3860a1349e9917dc40a797802279d801a78c83c213f850279b85da17789327849e9a36d8d6285c90fa43f92ce4b490e249585f61cb9e9e3488eba0ff800f0038cbd1cbcfde21545f70089e760069e321c0870a21385f33f79e9d102c02279d801a78c83da17085f679b9e9a35885f243e92ce49d90e2102851a1479df27a587fa1c4440b7a6802279d801a78c83c20fc87021c29e9e1fe892e1ca9e963468da637e83fa2868086102472b1538fde21343f30069e320f083f20fd806a021808201e8d1a3489e8a7879df27a59e9e29aa14d1c4cdc2057855213d46ff18194051aac6aa43946f73f78d3a38846ef0069e3276c86ed06dc5de1d1801a78c83c215d85da136814a78441af06b803206d429324682911bbcd263469e8a7a580aa294a14d1b9cfb221446e33518f25134cdb613446cf7a69e1216ccdb616a814a136459702f859a0f085961128c9e32b83f62608545165c3c243e90fe4b392d243891120fd8ca215143cf13f801a78c83c2157855a7a583ce77c45670eb95d5151c14a16684d9134c59e358854512ecc6a2de433732b84510a5e1763ca42930de88b5008c2961df9e4a1de9e7a0a486e21b987861e086ce1f880220f7801a78c83c276c8742201880e202893e79785960cd84d27a58dae87e911644892ae46390ea4a0856677c855a16c84ba026885e06c82e231da10112ec01a78c83c276c9e1e02099f21c483fa7a7847a7a48d2e12e45b31568a1a37f8fb221745670069e320f09e7a792859687e91124b4928a44592ae43a807a0fe847a16c9e91134c93e0069e320f09db215785661bb9df201e86fe13491164ab90ea0fe86f311e849d1bbc81a18745670069e3278786ee0209e9e1c485650cdc2961de9e7a0a48806797802224f880a20386ce0069e3276c84fe243851277c9e96206861e78786ee7a787120cd81b20289e8a2d3885e3f88fda2df9ea22499bed187c09a06c83373f4885d0a5c2920069e321879e960a5851287f42971879e960069e320a5872e7a78d220a487e200883c20cd9df201e8722201893e7978dae05086f21374337008855a0cd453f24687cd0cdc2960a480220f7801a78c9db20cd806a02180827a29e1e1caa0fa3b5872a202893e21782e231d8c4a84087f50cdc2961cb9e9e00883de0069e3276c8a5a14f87021c486f67878ed624f809a0b882d2217833631d8c4a8408b721fdca5606c453f0069e320a5872e7a78d220a483c2100a1fe43892ce443861e7a5801a78c82921f880220f783c287e853e1fd9e79296c80a0a4498386e90e1187c292260880a187472f0f7872e3b286f514fc5a2165853e78480ce79249832038291187c022187872224f855e385885d243c01a78c850e87f46ff04e814204f9e5e784853a37085c613c461f008855e0a4880618746df87890e1187c2960a480220f7801a78c9db2797861e00b80321b7850e77c87221fd80a202686f679e9e8a7878cca3398eca14f8e227a78fe21c48b4e06b8b7e19c9b611b7c61e00b9e5e0a5829200883de0069e321c887f61bd9e7a3328cda3398ed214f86de3889e4a3f68e8639b9ea24079e927a68ff211e9a9e19a9a05187de5e0a5829200883de0069e3276c86fe01087221fd86f679e8cca3368ce63b4853e1b78e223f88fda3f48e6e3129ea24079df27a6816a3fc850e1879a9d) (ReplayFast.packedGroup 6 0x69e322509ea20de813a44a92ce443917e22f88b63fc87627a69e4a17b8592797413b0099e6e15d865102cc02679b800e79e802279d801a78c87e6797813a17b85ea784828277c827214682260a5846e1239e9235a833602c89423aa40b30039e7a0089e761f99e5e04e85ee7a685ea009828209c9e6e0069e3277c851a78482260a5846e1239e9235a83367a58da6346807a1f885760f080b2194913244b92ae4b490ea49e840237d87021b940b30069e32003813a79e802279d87e679785ea009828209c9e6e77c851a78482260a5846e1239e9235a83367a58d1a04f807a17b83da15d83c221b88720fa84661f380b21c081ce100a19242543eb7a58d6a77c9db21e487961029e8a29e8a3a56a83ea5b7440b34ca15a36743eb40b83cf31183910cdde1279e802279d87e679783da1f88dc2153816e13d804211987920e49e3d0a5c02679b800e79e802279d87e6797813a17a9e120a09df2089801a78c807a14682720f082960fe8d1a3439e967a4854e12a95c10a5c02679b800e79e802279d87e6797813a17a9e120a09df2089801a78c851a15d90e64b4912e19342830039e7a0089e761f99e5e04e85ea0f687e20099e6e0069e321c4818a7a58da2346851e0a090ea4ab927e37e8a1a152827a06b42830099e6e0069e320039e7a0089e761f99e5e0f687e21c49e961478d1a0628ce6331854a057813a17a85ee0f08282100806a09e81a10a0c01a78c802279d87021c29e9e87a8ea904ec00e79e802279d87e679783da1f8802679b85760069e320f09e4a1d8847204e9e1217e9e9a358844643e92ce49d90e20a09df21c4818a7a58da2346851e10242830069e3211c802279d83c2146807a0fc83fa1c087061c28cfe3498d1a787840e7a7413b0099e6e0069e3279284720089e760039e7a1d887e679787e215d83c206e80be186844237390fa43f92ce4b490e241c813a0fc86a60629df201e813e0fe8caa00a418b0f6815e15284f504ec3da0069e3214687320579df1009c00e79e85760089e760069e320f0813a7a7870a3488eba00987e21f99e5e17185be1729e127929e9a02f8762358845243e90fe4b392d2438913e1b0800a0a18402787873a10540270089e7604e9e9e3ae801a78c8d221c285760f08282797818a79285d617482967a69e1205284e244592ae43a914249686c600280261008cbe1448d5a0f3418b0a09e5e0089e7604e9e9e3ae801a78c870a0039e7a15d83c21d886be4519292441911a0cd9e121789e9a36d8d62062433705280be0cd84e10a0c02279d813a7a78eba0069e321c2800e79e85760f085c616f85ca7849e4a7a6876202f8d621afa1b2114413b0069e3204e82823468d0e0f3c49e7a542933298c9e0f0910245084460fa86bd04eccae04e9e9a157a1c904ec02279d800e79e8296792876232b8cba36885760069e320f08db63699e5e7a583da171853a1069e1202f845243f92d241c82921f884f604e802a0a1866e78787561ca429315d801a78c83c20a59e4a32b802279d800e79e876236d9e5e1719e1202f845244092ae46190fe4b4913e3699e9614e8cb61af82921c086e90a5c5be175874679742830039e7a15d802279d801a78c83c20a082961d7876279285be17585d21289e5e7a69e121f98d5a0529e9213891163a192ae7a5866e43a851215842970a59e9a1759e4a3578e767a4429732c800e79e85760089e760069e320f08d623569e4a7a485be17484a67979e121f9814a138911644492ae4b4914246086be0a487020f387ce3a187927a58e961449ea20e3837a24998c90a0c2827a5855e0a59e99157c00e79e85760089e760069e320f085ca17585e27979e4a78485961d880be445940e11442970a09e960039e7a15d802279d801a78c83c215792d2444859679785c616f9e1279280be1d8845244092ae4a3829516cc3c21ae800a10045970f087e6144a1f9157c00e79e85764a282971578fd61cf85963328295165c73e0cbe1763cc42830039e7a15d802279d801a78c83c23a19e920a09e5e1f9832e79285d61749e9a784814a13891124b4928a0039e7a15d8e8e157ce323fc9ea10cbc00e79e802279d8e867a4841a157828279787e615d801a78c83c21d8847a11190fa43f92ce4b490e244483fe87384e21c19df204e814a7879e12026825a06842830039e7a15d802279d801a78c83c217185be1729e127929e9a02f876211e8e8e27f9ea24408ff24ab928e38c41b71c08f25062c45200484e1003c01a78c832e0629e5e00385021449e6e7a585ce1bc9e49062c32e0069e3217085e679b8472792400f0cb801a78c83c200392ae44581b679b8472792860217f86cd003c32e11b85760089e760069e320f090ea440925a062828217385da1779e4a7849e9a02f8db6358845224d875e0039e9e15887ce7a587021068401003c3c21c28eba0038401158c01a78c83c2165428306290ea0cb846e0069e320f09e6e11c9e4a1e2860217f9e9a78485b2448918e)) (q (ReplayFast.packedGroup 6 0x33e44ab2d08fa63b644a72ce8b79128cb3a2dc449f2628aa1114c90204dce5240a413304c802e04d44473088a9a48d92de47844433e38fc1106ce3a3908cf9105c8ca104c31a0e1440f0d481d60e0440b4bc92ed100cc823d3887e3fe43fb3208f4e22b8ff90fccf4e21f82250fad2de4b643374b882822d6432f4828fc24af92e10a5c9da0a4d2060a1d2de46f42834af920908dc8e20c6a11d089cc823e2903a0088ffa073d2da05bd2de4bd413f48192de429413b3b78fc102cd24e43540874b790b5009d2f2464402340e801f3e28fc1006c30284740170d48385003cd7e35e8bcd002cfae001cf6240840030089e760069e320f09db20099e6e02c800213f8502147851a7979e9677c83da3708712057816e205881a0019e1e02087060a1800a00383fe43892ce44e86c63ae86f67a7400f76c802679b801a78c80021479e961409e5e13f83da370816e1469df21c488162068cfe34885f2388400b0099e6e0069e32000851e7a5848e7a48e620099e6e0069e32000851e7a5848e7a484fe76c850279783da370816e1469df21c488162068d2a3a09ea2388883220a863e0089e76057800678787060039e7a7a6a1323fc9bf9001c09a06c400302c802679b85760089e760069e320f0813a000801679280067a4848e0fc90e24b3910e44e80861b1801e12c8009021c0020099e6e0069e320019e9212383f243a92ae49f90e64b4912e43892ce4a1913a443801679280b20039e7a15d802279d83c232d8cb21359e5e17b9e9a38c864a21fa1d20219e1d027c74a3c940870008016792813a08780b20099e6e15d801a78c83c21359e5e17a9e120899df2026815e06881a61548a1a7a58d1a37e400b79785ea50140070089e760019e9e3ae801a78c8d22000801679284aa35a83d604e80b20099e6e02784aa35a802279d801a78c83c276c875e1e487961af840a4519e8a4a4808604f4007000801679284aa35a80b20099e6e15d802279d801a78c83c276c873e00187ce1d787921e5840a7a28d26021840207390e200782864b39e1e44382820a484b23aa85ee7974007000801679283d604e802679b800e79e89427a8824608d9df278486060339e9a3aa84663fc856e1e5902a6b0400304e802679b800279283d6002875e0018d6a12a809f11980ce50140070069e3204e821e02c802679b800e79e85760f09e921238d0e0279ea20cb913244a92ae4b390ea44383fa01a800601e84b277c9e5e152815e068409f0069e327a48d0e0099e6e123802279d870a7a78706787870204e83c23f589420a59e8a02183fa09190ea77c92ae027856e217400b0009e4a0089e760069e321c29e9e1c19e1e1c080b20099e6e15d83c2002841a3f78d3a0a49e921238d0e0fe90e243c92ce492910e44e91b20a58f263cc9e8a3398eb62d289461b2896a0078a1a12c8e221539e5d0cbc922192429334e8fde10680b20099e6e0039e7a15d801a78c8d6a12a828236782963cc9ea239889a67a28b4a2489e9a2518d263fc896622e91b64639189002c002792802279d801a78c870a7a7870204e802679b800a0a086fe3aa42833f58281002c01a78c9e96346802279d870a7a7870678780b20099e6e0f09e92123809e4ab90ea450926e0fe806a00280861b29e8a32c894a3518b6e87b8d91027c0267a5801a78c8002792802279d800e79e8576445859679785ee3a940030089e760069e321c29e9e02c802679b800e79e85760f0876211c82927a48d0e357800211192ae43e90fe49f92ce4b490e244f83fa002808610686ca7a29e9632d879a02742930089e760039e7a1d8801a78c870a7a78706787870204e821e0099e6e15d9db234b82927a889220cb9e963f78f323c98b6a3b1824677c856e026a102068432f11c8d1a000864a4ab91310a4c02279d801a78c870a7a78d2e0099e6e11c800e79e87621c19e1e1c080b215d83c23f5a1ea0a58eb67a28d2602183fa43892ce43e913a104413b0099e6e0039e7a247813909cc4e621740170099e6e0069e3211c802279d800e79e876202c85760f083f243892ce43e913a11080161ae41cf35a802279d801a78c83c276c875e1e487961ae840a4519e8a4a48d2604fd0ee100413b02c802679b800e79e85760089e760069e320f0813a784813e792860617a9e9a7978db613591124b4912e194413f1d8847219191324ab8292000413b0099e6e0039e7a15d802279d801a78c83c204e9e4a1d8847202f8646879844104ec13e0099e6e0089e760069e320f0813a7a882724ab90ea07387021c1870a7879e9e3f582967a28d2602183fa12382827a442973518b6e3cc428334b832d09cc02679b857644c8651073c0b20099e6e0089e760069e320f090ea45083f21239e9207383f211b802279d801a78c8e827a58d1a158875e16c413b02c802679b800e79e85760069e3204e912a4b3910e45f859279785ee7a68ff20de88bd073de9e3488eba100800a1b1413f02c802679b800e79e85760089e76) (ReplayFast.packedGroup 6 0x3d584a9126c52e12650832fea12d41fc2fe0ce507b07990770d588ea0e250731bc8f7541bc8fe1d84f0f3c58f0e106506b3e58c9d380ce021b9504f25589ed0cdcefe0cd501f4b9924e47543372cb8c660cd4fd329a92e50a1c98a84f89d20a191cd0cdcfc20ad833539bc2922734caf32c9b061279b023f4977632b8e6e2fb9afd39bce6e2fe9af139bc0f2362901d32bce6e414901632c9b0639b90521279b023f497766bc80f2362901e6bf8c6a3228b2a32b501f2fa82ae1e08fe24818b9e4b790a60ca50172c78c993f8cbea3bc87823f6c7323de41d707581da01947832fa8c661e04fd32ff8fd12c2cc6e2c28c8d3f4ce6e6c08cb26c18c6612790523248c6a31b9afe6bd8b2e3f49ada0d18f8e3268b2a2bf8b1e57c9afa6bc8c7e28189d630891ba4bc92313f4ce6e4148c9a2ca95f20e689366324f9f2c981160ce8bc627e4f073d18f7539bdb026c28f3e32c9b0640d8e6e5dd88ba3c19afd3c2c80a3f04f070eba1763b5cb2a57c4e6f6c09b0a3cf8cb26c190363e2849e39b8bd22fd8c026bf9af23a0cef23628e823db4e6f32c9b066c09b0a39b849d3b4cc6e2ba8a713b3cf3e40d8f8a3198ef62398fc13b2d2b63db4e6f40d8e6e3b19afe31aa1762b28b2a2c48b1e3a495f26bd81ae6bc80ee05f8be236292c20cc9df53b1cf3e40d8ebb3e28e872f68ef23dd8e834ad8e774b792da1924e6f5008c923268c6a31b8b2a2c79afe6bd81ae57c9af23bc895a05f9f567a09f75398e16e24a4e370ec9791009c02624a4e3323d838d382cbe23628f7d381d1ae4774dc34af91c135ace0e35a4cb332c8dc21754dff46890c1370cbfe4178646368c3b60ec955535fc0f257d4d7b0ec978935ace0233e4d670c081160ce4d574178d2731c86dd25acf962408969347cf123c68419336cf7e4ac92f232092ee3fe4cbb3e48c822258f4e3fe416f05b916d32dcf922258601040c30219c81e603dc27a0e080f6040834e8554cb3279905e31c861e32bd77632ac3ae57c4ca74128b71328cf463df4c9f23f8005305ce4e07a901a2f085c92deca5646e419b06680652d5cb2e2d54b7331c8a652dbd1c24af909d00ac02a49290852dac1162c982792d9c33a0c287cd2d3cc02045827e09e815606c80a202689ee29bcbc60ce4a6b4939211299cbfe3244a63034820d296deaa78e847a7944a574bc91dd294c0e603b977927fc8aa24349e731c8bfe17449df2cb8bda0ad8efa3168b59275cd8a2f880ee2628ad6275496b4118967394902524ecc7a3858fe524dc8f2006492779aa08211da051248cc82459916249392be47b92fa2a78c16401490f10d8775177cb3a17748e73dd880b20292d922fc3ea46548bb2fa8c662cb82ae3bc8b5a22dc7323dd47832cb82ae1e0480f0c683560e4480b4b792b5201d0be49392e51ffcf8e1fdcef63f0479b3d8879341386b91e1cb2e1e0cef22d6400b23980091d8cc321044747419861d1cce1464ad455f04080f6019449f127855e627839e0e58731157c49e0c6855e1d187b65d083ae57087621e988591d8c49e1058c32418861d1d1c49e0c6855e67a884a0ec87ae5d047433cf82251ccd9ea1ed97411cbc7ea1cad15e1c4d2de45b470b2cb895a2d447073e283f91bfd2f245646f310292b11bbc98a1bad2f24868ba11b9cf563d78cf91b7cb1e2fe8c891b3d1a246746cb4bf86c74a691e91aecf96408449f12786ba62746c33bd8f751afcf4684546bb0e799ea0e597422ff839a57086a741985f5192cc66173cef23f0449f678849e2f48bb22eb85ce67a85966798bfa2ff8bee67b974267e83ae2cb82ae570864a681905a135464b67f82ee3d18c823e488961928ffa4bb92fa4bc92be4ac90a24888f7e0ca89be2e8464b67f903240d9a02191cc72187cb2a32545cf0ec8bfe5d0449f67885ce1279a06236905a3248c2e30c9022178cbca0e1449f67f8f4632086166808f8a319903612795c20eb97420c0859667988963fe92ee4bd92f24b792d645b8fc21808ede3bc85e2677449f67f861668090363198f8a3208f4612799e62258ffa4bb92f24b58fc23bc99fa186cb2a85d449f67f861668090363e28c823d1835616588c20c0838a5d081ba07981ea67699f622a8e2e3fe92ee4bf92f24a692b247aa10a1278ef231a99f9185d06217946031a791a9173d9e267a83b60ec95c25d085fe68185ce1f345ff41485f72ca8c9917cc8f284745ef41285e731c8c91173c30267f8f4640f887e17399e63e484024bb92f24b585d66808c660088ede3bc85e367e8b3a31a85df0b38b79175cc72174d05e32445cf67f903e3208356847838223a81ba07a99da67d8e2e40092ee4bf92f24a692d647a849e3138c6a31c99fa6808ef2008449f323a1662b2849e67b45cb2c18ac1170cc6e2c48c8916cce023e78fe5165c8c284744bb2ce84b9164d1a2436456331b8b16323455f238a11d154c76e153d2be458454b4af90a9009c0264bb453b3938ab5135c8da4088c460e144b33ea8fa6)))) (q (q (ReplayFast.packedGroup 6 0x15492f9679d88640d988d678d82a40d9821677dc8676b9892676c2ee1a788963d3912f32d872a1db4a872a1912d632c3ae5934af77099c2e40d9c29263c98e2bd89f9628cf8a22891620738ff9627ce263a8577742f91750b9cc7a3858a710b6c2e600d82d95d0cef23dd51b72f591b557cc98a49055c30808ac5488cf8a0cd4eaf2bf8e563ab4aa34888aa1503cc2a322540b3e4889e3fe540705784f1500ce562bbcaee2af52f32548c494bbc8c64b7ce5284c52db26b8f794b4c95629d52cf39390294b0cefe1104f2b2358e5a40a4caf2f28391174cf3e3dd41630588bfe174903232b48e312984a23f982ca34f88e13b5cf463de41f70d481f60e045d33b581622ff8f2a31a85d13b5c1623ca8ed60b3885d4aec1ba0e04ed74ae81623ca8c6a2ff89a21298d4685d92c2238808e0ce8302632839a3b552c33ca92bf2c7a1754aecf2a4abcb1285d52ab1be8bcd3cac1622ff8f2a32bc5e632b885d3cadafe3ca9b020588bfe17b9b0a3cf8bda32b9aaa3be88b627751b34ad8f753cadb066bf8cae6aa8f2a2f69b013cac3363e28f29293cb5246c8a4d4a9cc5284f91b22d452a32d487323db529f42591c94a6cf8e42552972ff929331b8b123234caf05887c632b528f3b692c54a2c2f61c18f4e40092f94a1cd4625c52833668b1e27e527f1fa927b44392e949dc17e7dd527305581a149bc98e2ad4e033838e01499ca0642552632eb8bca0ce525f0288975496c0a2351897d451c98a451525725f8d3e29f41fb0e481f307c81fa0194e1f0338e1d494cd8a328456b32f8569493cf4e4674d4f3538d0941ad04a41a524b2f08ac532ac8fe0e141635dd816232a42972568c520a58b55491c8b62d6524332082ee3d38eda4c08ff5482d20a4bf523f2a586ca3fd4dab36a916d48ecc560ac8efe2d652373778ea148ccf6223f902d48bc8f248acfae40852274be82ee40052231b190d13d6cb9e3dd46d73d686d62c2513b2fb9139487cc1a292521b4bd83ea45852132fa8ecd482c6c62a752073e28f3e3fd51ef2cb89fa27c89862558d668518b51413c0520b449db42393051b4c9da0a4c2922d443130c486d1371d04e2d44aaf3718aae25e51eb2638ab9474c98a2a64c170258975058d1d26bd8c162b28cae5dd868e4779af22b39afa0e598ca07a827a09d810606c840e0588bc62ae51df1a3811a366827e09e89f202891d705581b1474cc162b28cae5dd8c6e85d85623259afe2f490326c0868e41790526c19b0a3158ef21e08f3e3e29202851828210292b64b88ff63db8fba3898d823778ea5473cf8a3ee4c172ca8c15470c6ca2a551b72568b5628f91b343e920d39bcc522568e6e2d551af4279301469c30e01951a33cf919f3e28ff9463c3820d589091b4c6d20a6518b35188e1305d7766c08c165dda1760ab9afd461c7322d44c173059b0631c905e3254f332828ab5305e1766bf8bde3bc8c562d692028518a564ad8f3230b8c323b183966c298ca41b9ac62d190323268bae2ec8bfa305901a0e09af26be8e2606e91832628aa13cccc9640c8f763cf8f2b4149b09332cf323328f291aae0f6195c6aa195517f2818a9945ec30e0a6516f00a90c145acf923fe515b4129159459d04a00251633198441457c0ae35383d1456cf621ae5157393914f3e59019451ca062a5514302a88e144fcd3225c408f0238096268513b31a8c8944cca3e2a58ae729591c9251c9462b94f9f3008f9d27fcf4e27f512b2f7a111008cc6600845470f1854511fc47e85751271219e45446c3da87551170f099f1387c3d6387444b0f18449136c3ca13644df0f284dd138c3ca138496325189612d7cb2e2d743f70f083f52a6cc7e2a64b5b2cb8b592d4cb2e2d44b632cb8b613fecc823fe437f321837d3ffcc823ff4ff73208ff5401cc824014aa731f8aa52a8cc7e2a84a9731f8a952a7cc7e2a743ff0f083fd444d1a2449510f4689179441d1a2455509f493909d3b6d24e3b650bf49390bd42dd2d242d50e74b490e5440d2d249e50fb4a691d1400d2be40050f34af92b943bd2be45350d74b790d5424d2de42450eb4b791cd3afd2f23af50974bc9095437d2f245a50db4639271426d24a4264cbf4b38cbd150d2ce1504ebf4a78ebd435d2a23af4cbf4948cbd430d26232f50b74958cbd308d24630850af48f8c2142ad23a308509f4908c21425d232308509348d8c212e8d2262e8508748b8ba1400d2222e84edb48a8ba1359d21e2e84b7f0c083852ddcc824004b473d1a109191d05e1914b433008d651c3c3d61c3442f0f5a1510f4c3d210b442b0f4842925cc94a25c497f252897d2c2cb423b6429b2d18299108c3d210844270f48425107c3d210744670f5846511ac3d611a44eb0f684e9118c3d6118445f0f5845d116c3d61164a172ce8b7d268cb3a2dd497b2548a1525dc94a25d48e325289791bec94e26844fb0f684f913bc3da13b44f70f684f513cc3da13c43df0f786f9203cbfa2c2479b238880d14bc8ce1e644ab) (ReplayFast.packedGroup 6 0x5bb446f2fa95a611b95ad36acbb22eb89de48583ae0e582ee3d191063be82aa4198aa22fa8cca77289be24899965698ece1d1999a33fcc2e0a949234198aa2165892e0e18c321c687461a79681195c9de48390fa47192022958efa0aa90662a88bea1958cca0e583ae248966264e8a971d18b2a30c89ab3268bb226a49234198f522488c923268c2e30c8aca2bf8b2a59a967656696662628a063b389aa2a5967a2f286ed248d0663d48baa2ec89221d18b2a30a8c3280589aa64f994e2b38ece650853a65449ab24b8385248cbb22eb96765668ece1359679195cc5a4198f522a88c7232587466b18aca0eb9662599966a256898a28189ce28f8a9636086551cac7b21ca90660e583ae24b994659b87462ca8c3267f8c991cac02a4198aa21a28bea6be87be1ec89221ca8cca0e583ae26a9d4e5af998e3b387462ca9d5230b901526ac2aa0eb8f522a88bea33f89862628daa2caa01626a89b63f6e00e44fa01936ad6f65b88ece6b18afe5be8c2a14e4cff0aa9dc677282ee3d18bea3b686ea4b190a23b5832a36089ca271a0168038b2a3f896f63b396f91cac2ee00a906631c86161d18bae2ec83ae0e595b213585965be968e681872a32d492300a82aa4198f526be892231c86161d18bae0eb882a5a396d224b88421e481ae58096fa06188967b7492300a8ef64198f522a8868a75d9d4e0eb96f62ca8c9a2eb8bb233f874630c892133fcef62fa80de33f49230bb827a2488396671492306e8f4613585960e181e607a9daa73288626ee9d8e6818e2e2b3892133fc2ee0aa832a42890de0e599c6135859676a8cb673246ef3899019195cdde627446f31f89bd00ad0661a2802a6be87be1ec846e3f68aa20e583ae1958ef21bb9c06191963d1bbccfe0bb8f460ab8c5a3d48bda2cb86ee30c8c72705992a594895a2ca8b563268daa4808bb270e838232081ea1ba898a70846ef3d48bda2cb87461bb96424809c3133fdbce1919631195c3ae0e582ae3168f522a88bda2cb891a2d692021bb8c723329dca19590862568cfe3d19bc1421cc7230b8aa2701991658f8ec62ca9c0a405cc9a2368bae4084cff2f689be25682ee6f046ef2a887466b1963258f96463d182ee31f86ed195dff280389768718972497806a7f68cfe7ba83fe14686553f6c02a31690663d48aa22f687ca1ef87b25f097ce3d197d22568fda30b8c3231c97e23bc8b52480a14629592b63dd90365f9892e40890262eb8bca3898e523938c9a0e18aca2ca91813f8c976871897200b809612f8cc234f846a3948ea13f6caa25f38f525f4895a3168bda32587466b18aca55797d605f898a84f8a060a191ca295822e2a64f5331b9a1536acc9a2eb8bb2135839664a4af73d18fe1054cbfa2c88c99030cbda3f68b5900ac7be00a9bd61f297da41983ae5928b2a3268bb2165815100ac7be1f297da1ec9bc6419802a0308bea3d190f23df83ae59287462ca8c723268daa2bd46af24b8791030c7be1f297da1ec9bc641992fa0308c720eb964a2ca8c9a2eb8bb21ab9c2e2bd8cb93d2cb163254dab2eb8bb21abc4d6054c396648402b1ef87ca5f6906600a92e21a281523608c963ac8c4e31c8dde70a8f8e3f28f6a3f1402b1ef87ca5f687b26f190666be80c231c802a1ab9c2d2a8cbfa40546af1ef90661f297da0308c2e0eb964a2ca8c9a2eb82a724b9021054cb2a2a8402b70a854e43c82ee2fa8f463208fea3e488961db87761ac86ae3578af63dd8cba341802a4bd40c31d18aa100ac3ea1c48346514944e31987ee3f18dae430892e777a00640090920a980c205480292a8c3ae59246bf0bd86bd1d9d10e42142bb07282a32a8837d053cb2e78c93864e098225cd98921a7834a2248c863158efe3e387ea45c917643790ee15380b242792d684387161d9876e0df8fca0ae82a23d28f5205380be3468da979ecefe8004a4f314895a29346bf22486bd79dd09e4b951835f3955e5f59796852918179bcb5a69eda7a1c65e6b37b8fc5797ca064275e533668b2627c5c8b3d18f3e7225e4b2ec8c9167acef667a5e4722588ae6595e3f02983d335283d178ede3a22c889e64c5e3b63a88a26db52db2d7889622b98ed2d7c8a622388aa65b49bf2cb8b5e480921685186ea42392b60ca89be3de4c072dd86f23df4b5f2cb8c062d79e3a0ca90a242386ea4b292d978ec9b227186ea4ac8f7978cc2f60bb9735787cc522d65e133cf8f4659e5db33be8c524915c332568b556d5cfd20075b0b37b895a8365b073be965141ccf8a41c8ff96c0cf3e3d19c816bfcf3e3d198096bec7ca1ef82d96bdcef62f68c562d692160a091064b8871e1478fc96bccbde48e8dee0a092e23f25adb25692a56b1cafe3255ac32508c91154dc3215498916accbda3bc8c564915aab8438cba102914969eca6a4545a172c48c95681c8961af5a033be8ef662259ff2ec838567ecb4667dc6f232e59f34b599ef1028cb9154dc8676b855273459eb23987fd154ccba22582ee1a78f4e)) (ReplayFast.packedGroup 6 0x26dccb605b8cb9257c08a069476b2818a9d1abcbfa4a042f32bf8e4e2ad814f30f902500ad06600a41470c591a500ac7b21ef87ca6be802a051814e1ab82f22a88bde0ab8c5a2d6921642383964808b2e25782ee1da832a0eb95b65b096e646097023208f4e1ba89ba4b1495f0eb96711dacc7e2f782ae3168b5a0e5a1462cb82ee0eb95b65b0918226297023d38d650bcc7b21ef87ca6be802a05186ae2f782ae0538c5a2d692164238396441876a0e58a96054872e66999922b38b2a0bc476b054872e2ca8c9632682f230a8c722ea8bb2332876a2ae81ea649994a669912a664895a2728fd91dadc1e71d99b6165a10e72f46af1ec87be1f29afa00a81460eb96f20e58a9667042f34a38c95053c7b21ef87ca6be802a05182f271e9c2605383ae5bc414f2ca814d11bc39667042fb0798389053c2ee3258c9a30c8bb20e599c246085960e19da6731886205342f31ec87be1f29afa00a81463168bde0ab82f20be82ee11b8396649918270d8f4e0eb86ae593472f31b8f491abd18270d8c822cb8aa23d487462ca9c027048c32326895a2ec8b560e0920207a86ea2629c1d11bc7b21ef802a1f29afa05182f23bf846e76b8daa154c396673446f3bf87b21ef802a1f29afa05182f23fa99de734839667385962ec8c9a0eb837b2ca96fd0bedc863bf9bc90bccc720bc83ae1d196710bccc720bc874663242f331c86162eb86ae0bc83ae1d197010bcc6162ec8c7220a82f20be886222588aa0e39b8207983ae5a442fb0bb814e0eb87465a4414f3d3814d0bccf4e0bb9e460e59966053c69e44b414762197de60081460538efe20a9891053c82a25097de62182b6332892e209a0025e282f26258fae36a90225cd8bae0e6837a3248c9a55f9f7a31b825e05398690bcd78a80088ae22a97365ed8f520d5838a079986a06b814f0619ee9051d7de0ad9802608814640c905a41885526258efe6aa4147608869e0d182b63168b2e4e093860538efe3ba8f026248c7218586de2eb8bd261586ae6258c823d38cb63e48896443917245d909e4c1921615390be4018b561da876e0dc8d6236c895e0bc82fa051916d053d8221a782b6316871a45291524378a6a32d8b5a6258bd236a8616053402b1f287b200a846e26d872e6bd8ed65fac6162eb86ad3f8c39a5594ed700a87b21ef87ca11b89b61cb89de0a092e24858dfe4808efa31682b66508b2e6be8cca7728ed660197ea0d18f8e0dc90963f28f5228b97f53b5c02a1ec87be1f2846e26d872e3be8c5a0ad994233289de48591062f6a10e3b58c6e6814ed700a87b21f2846e26d872e277a1464ad8efa2f68ed63609afa31682b66509af64859106843981624f8aa23f89812256a00d6bdc9de485910648090de0ad8c5a3be8bda6bf92466bd8c726f09bd684398296f5d03632d98256f0d8063b398096bdc2b63168bda3be89de4858dfe441994268183460dc871a1a78f521d197f605f9561681cc962b286de6048f521d19ac66059566606993b2568d5305f92a51cbd7fe60783461cb9a0231c90621858bae1ab8d52623472f0d197fe1cb988a31c90621858c961b78bae2b29a066238f961e48daa40688d65cc8e266f08b0264e5a070d18d533208f9232d917245d854e3d49ac6681986661d8b963189e5d1cbc3463e386be5cc872e4bd918262399e632e472f1c483ea32d9162623903236a46bf1a788921cb86bd26dc46e00a87ca26d8d525cc85962ec8616622894236a988e3b38aa267f4d5326d846e00a87ca1ef87b22f68efa31682b6277921685191064ad99426bd8daa3eb88c684c971a4d593524088ed62eb8f5636086163248c9a3328c6e24f871e2a88fe239a841a0f88d516bdc46e00a89b620a82b63168bda3be87b21f29afe49189de4858dfe4419afa1ef8cca24f892e209871e7fc9bd640d97926bd851a30783716f5e0025ce989a601978e0d58ff222a85020e2a01e5ee85fa7fa59432f690324169afe49154532c08c9526dc3420dd846e00a9afa1f287be1ec868a4198aa265099fe51489b620a8fae231a13233290223898e4e3948bae3268aca2ca82126f09bc70ad9f7a0dea0016f0d7fe61498765ec9a170bd898a22982b967fcbda2f89851514d9423b39451650c82a68054534198f522a8882a514593b0e69579627c39a55b5453332985a622986e0ad895a803839a25d925e5608096513cb2a09f49b76bf8aa2321980a623985e0bd8b2e2f68efa31682b627780c248086ea26289b662092c76b18afe4a3cc72332a015460d05a36a50c323481e60e34dab1958c92135cbae2ec84d5248d28e3df472b2fe8b2227e465730c8c2e23685e2421446f2fa802a6be87be1ec868a4198aa20aa872a3be89de48591061958f460bb83960eb8daa1798c923268cca30b8afe2ca9dca11b89be24896c62f28ece5b29087236902136ac9de0eb83960bb8f4648090de3be82aa4198aa22fa8bae2ec8daa31c87466b1846e135859640589be5b28cb65a050173208c7e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(1,17626477198519),(2,34426681015),(3,15903245291158),(5,25543126155),(6,25550470809),(7,13378874565257308),(8,26130479638593),(9,26336756530224),(10,55673513),(31,6838640511356036),(33,213789),(35,15147331818117),(39,17350255036565),(44,219935),(48,2183901960995908116),(61,984044738856988949684878),(64,3753832705850946193),(76,13766483845257),(77,17626476149935),(78,13386914878256220),(79,174873),(81,6836922120737924),(83,17626474059454),(84,67211921),(88,25814925356),(91,196411),(98,31455794829),(102,1894291770786889143430),(107,27425579149),(109,17350255036469),(115,196477),(117,3500504125148569220),(124,3500961729889246852),(125,27824827531),(126,917894696594268122326148),(132,14179607584911),(133,7754883076798092),(137,2292234781706977854),(141,49114783),(156,8879681051909803),(160,215893),(161,435270817099997948942344),(164,11583642247670340),(165,960818955081270700040),(166,12252775786643),(168,520199608483262426000398),(169,17626477227201),(174,520199608483264574796822),(182,28501422229),(185,17413998744772),(188,17626465930430),(190,13080230442129),(196,12599998097555),(203,12006683784570972),(205,4512205959637557),(222,17345392209936),(223,10066995192540174),(243,17274131786894),(244,16860476164740),(247,16655125145234),(250,213885),(251,4276815209476205197),(252,4477020783280695),(253,10280715588489253),(254,13449243308617247),(255,10280715587439108),(256,13449243308622391),(258,211839),(259,21380014731),(260,25549422234),(261,25952075418),(262,8988677133927586),(263,12392635386500),(264,15692245061797),(265,15691170269828),(266,15692244011652),(267,13839371951271),(272,13378874294450235),(273,295422652465587522251535374),(274,10351220965264902),(275,4367838971611929250),(276,17626476142239),(278,12530342776454),(279,15829952975015),(280,15828877659782),(281,15829951401606),(282,15829952974470),(283,14589766969369),(287,8174062585270823),(294,23801450149),(295,23129511976),(296,16797136956100),(297,16797136956052),(298,34289608370),(299,8670227170405511),(300,8989294401258658),(302,32805857940),(308,25817600149),(309,17626468549279),(310,10492233332577802),(311,10492234943190538),(312,10492234943714826),(314,12805221734026),(315,16105367754923),(316,16103756617354),(317,16105367230090),(318,16105367754378),(331,34291942071),(334,17551438222534),(335,24474898497),(336,7009925527627107332),(337,10492233063878159),(338,215833),(339,215863),(340,17338547105817),(343,3500503712831706249),(344,56728209),(345,11564230922265),(346,539357039721086848620578),(351,32928518309),(354,25817606169),(356,221983),(357,25953123990),(364,17626207213276),(368,67219661),(370,16383070511758),(371,6849983639571445845),(372,13238137075853400),(373,129752),(375,8600134121515673),(376,33201667738),(377,67238616),(379,66976472),(380,34274623126),(381,67219601),(383,66957457),(384,11056284949048885),(389,66433217),(390,109201),(391,67221649),(401,129681),(402,13378874296037973),(405,17626469597855),(425,56722065),(426,923491852253352173572),(427,27029754504),(430,17626478013630),(431,2202017989024562714),(432,6777926045398511669),(433,217935),(434,196431),(435,222017),(436,548755403131451269744648),(437,17212682104501),(439,67221705),(440,17350255020724),(441,8989020060222626),(442,7444104811786046486),(443,17626477227119),(444,196473),(445,16868142848172),(446,15833181032070),(447,211767),(449,13449243309403679),(450,6128983214411520585),(451,15828877659791),(452,213819),(458,15969948344968),(459,67213969),(460,193365),(464,2292234987865408062),(465,57770641),(472,29712019103),(473,5678693757856812054),(474,11759150178277902),(480,23381431069209),(481,6129301867162806804),(484,17557488239294),(486,25146769038),(509,6849983639571445813),(511,6849983639429609013),(513,195357),(514,195449),(515,105161),(518,8812407777735821),(557,12006683246651480),(558,4512205833284121),(559,195393),(568,620167088609134041604657305),(569,13414058130204760),(579,5588619561847771670),(584,605581067188444294843414),(585,1755617073034107052073),(589,34274623129),(590,17626208790733),(593,1804295017032847876),(599,14038137640073),(600,11406618723912196),(601,17626477198511),(602,34291932831),(604,15696548434117),(605,14595962014340),(606,16108059989642),(607,15696547383940),(608,153381),(611,15971963998856),(616,15147331848340),(618,17620154007194),(621,8813154168373),(623,293118359199330689163209748),(629,11548799724179985),(630,196377),(631,45665790517),(633,129689),(636,15970888681608),(639,10915890115400214),(645,16797136160916),(659,1071859813390835028492),(660,3608941865172476425),(661,211791),(662,2199347737119679861256),(664,7261679217876618),(665,67221657),(666,219989),(667,14870156486792),(670,16245767637132),(673,156459),(677,34410413713),(678,11757088458443790),(680,131273),(681,11759150042745870),(683,2208356487244576005770),(684,32130567823),(697,171853),(699,16383072375950),(701,4406375548743193),(706,17212950832818),(720,13833995626641),(721,13238136269205017),(723,3754186338160685713),(724,11970670340647492),(725,11969020535539732),(726,11970670340647444),(727,8949633556180527),(728,11970670339852308),(729,3897877869583739016),(730,13836277326478),(731,168721),(732,67238553),(733,13449243307596862),(734,171849),(735,25543128217),(744,7642263195390348310),(769,1182883714760827777086),(773,14595962014345),(776,7786519121491432474),(807,17626477194911),(808,13238136266076215),(809,66976409),(810,17548070171798),(811,16999253881998),(812,34007504940),(814,26268053304887),(815,7011619336587609122),(818,33887201460),(822,1182883750152432037950),(831,17626476165825),(834,15696548432516),(839,4602590134457166498),(841,67238601),(851,14595961211524),(852,1071499419523797518353),(853,129737),(857,7498148007314492438),(858,8918308121838754),(860,204577),(862,11840182583852),(863,1847777953493333319689),(872,11840188875308),(880,215881),(881,823091510587501315481448533),(889,44124813),(895,221981),(896,8989434124272802),(897,193359),(898,13238136269738537),(903,16454872813199),(908,12599194102926),(909,8948670694720044),(920,25924439669808),(923,960818955081270725652),(925,14680696063324757),(928,605618033333969345614377),(929,4512205968305237),(939,17623378911407),(942,4512343809911893),(943,7444247202308596786),(945,17078481493),(946,7498501710496714840),(947,8744182526005),(948,16245633422532),(950,7732335187937758230),(961,13238136269221943),(962,13273321179768924),(963,4602590134462153890),(970,9024755793232559),(972,16383207119558),(980,131277),(982,13238136269221911),(999,15969936550033),(1012,195413),(1016,6554757911559704),(1021,13449243308649582),(1022,13449243308649534),(1023,13449243308645438),(1024,7588219999861902358),(1025,13449173917031486),(1029,17482433740304),(1031,195405),(1043,12389946037892),(1050,34291936927),(1051,34283548319),(1052,1182883855705551450174),(1053,25144671886),(1054,25144671889),(1055,14863981160072),(1056,67214025),(1057,9024756340327071),(1058,7335878509758284834),(1059,221977),(1060,7516303143849202714),(1061,7444245549811274778),(1062,207631),(1063,7732475925962986522),(1066,7570346339377648666),(1067,7642403933415576602),(1069,7083676930625537058),(1071,219933),(1072,13286388870289),(1073,211743),(1077,7516304796346524722),(1078,208745),(1079,211771),(1081,201509),(1082,213837),(1083,215861),(1084,215929),(1086,217933),(1088,201581),(1089,222005),(1091,222011),(1092,221997),(1093,10281334063778325),(1094,6133923488812677),(1097,10351427123430409),(1100,520458097440493121604676),(1102,67218128),(1103,16040145817797),(1104,15695473642133),(1105,11759150178277961),(1107,17626478013678),(1109,17626478013647),(1110,34291940535),(1111,26488166565),(1112,26130613856315),(1113,34291938999),(1114,13449243307572283),(1115,276136600307031751799606276),(1118,12253447923859),(1119,11757088459230222),(1120,66945695),(1121,13272492107934276),(1122,16863704746628),(1123,2346201994620342971534),(1127,13449243309435966),(1128,13449243309437502),(1130,21594306541106),(1131,6903813594526815258),(1132,14645511153313880),(1133,997784500822728020500),(1136,13483184410629190),(1137,217929),(1139,6849983777411749980),(1140,11757088458445326),(1141,14041896262276),(1143,7332395190669969),(1146,14321487286926),(1147,147315368538553383839426681022998),(1149,196383),(1153,13449243309437550),(1154,13483184410629134),(1156,8744182508057),(1158,26336772286523),(1159,5984586549878076940),(1160,4512343801244213),(1161,3534680502528812543513),(1162,17626476149947),(1163,17626476148383),(1164,17557083483807),(1165,17624190771309),(1166,11971288278264345),(1167,605636479971939107771462),(1168,605636479688952568639001),(1169,1182775522676795550228),(1170,17005708940430),(1171,13449243309407287),(1172,6777925766079606313),(1173,1040879735324729639508100),(1174,16864778488461),(1175,14595962014349),(1176,33191962760),(1177,3811453721503374023194),(1179,16383207118025),(1180,11839114910340),(1181,4620280643154123281),(1182,195387),(1183,13413637878998042),(1185,16864779538629),(1186,605636533169198143663647),(1188,110797),(1189,105113),(1190,3811507764698901149210),(1191,6003093669052716058),(1192,605581067611344493128260),(1193,1071499419523797518348),(1194,2273100447006618365062),(1195,109261),(1198,21381065743),(1199,109257),(1200,6849983635535459893),(1203,17626476158654),(1204,7754883078363205),(1206,4582213493045624375),(1207,17626461468335),(1211,17626462254767),(1212,17209452234394),(1280,14252499361422),(1281,16103756617357),(1282,13449243307570735),(1283,34416468171),(1299,23660402824),(1300,34417516177),(1301,4367733418491965492),(1392,8388132652801695),(1404,310085877600743716355862041),(1488,6777926045398511701),(1501,161565),(1530,66976449),(1575,7047339124473368),(1576,2310320030271698463),(1586,12388864649241),(1614,1071499419523797520913),(1654,8735306836505),(1656,4582211977324295192),(1657,4583126770998618136),(1658,1182847685961388684853),(1659,28398357083703),(1660,26199333828151),(1661,25924455921207),(1662,2310319755110411801),(1663,7472851211039256),(1664,4547097972903799320),(1669,1016014860524095028762),(1694,23448924742676),(1708,4512205833284116),(1712,57782465),(1713,67221711),(1718,1071499419523797520908),(1724,591423154660242770647577),(1727,8949357888204312),(1728,8951423499038292),(1729,2327537420106177227280),(1730,1116289698016074628627501),(1749,12006684053792860),(1777,2253930729770193283615),(1804,6128138514198729236),(1826,8954172278895223),(1900,1182775520751707777556),(1921,4294123577359228424),(1924,8949356814462480),(1926,3428939870916075016),(1927,11970669802986004),(1934,3357093656912494134),(1935,16860476164757),(1938,67221655),(1940,13838965875336),(1941,2180902046927863978504),(1942,4547099900136974864),(1945,4620604877244315845),(1946,6849983639563835949),(1947,2092913248068461588),(1949,6867784797507851290),(1950,2253930728597795400212),(2109,10280714513697284),(2113,1995713540420252805265),(2115,10844765995952660),(2118,5588619768545176086),(2119,25550470806),(2121,4456324981715721374),(2124,17626474052795),(2125,27836125838),(2126,31998186126),(2127,5984022775561750540),(2128,174877),(2129,213845),(2133,3500504126356786308),(2136,33073499286),(2137,57774737),(2141,109264),(2152,187173),(2153,26486067365),(2154,203589),(2158,199467),(2160,28506688165),(2161,27432946341),(2168,199463)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34011,get4 s34011 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34011 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x883cb0225e610384088a222b9659882d88e256985d001d05a233800568bcf463cf9a2d881ccc63398f2168dcf8e3e29a35880cf6240a434b321834987ce1f21c152ef41592ed86fe1be3dd61fb87ea1f587fc28242a61fb0f992e243b871d87dcdee30261f328992f5183ce5607b8abd139c4e618351873628c52256918587bc6f246861eb35189e948dcd8248d61e7231a131174d0f217461df68097e149ee1da1319279876cf8e79a527b49e87ed45ac8a245a51cf3bc8dee47361d723192293eecdee0608a45289c3ea8518c5e2f68ef22d48f822898fb9874c4c61fb61cf0238339202c80a3dc5e9721e886e7105e3b7a59e3a65b61cb00b8032081498f2fe898d1aed04a1ae61bf2028fb986dcf463cf9c5d787de1e3bd8ef26fb5e1f6fd8efa746507f2538b3e2f34197063819601942c32fd82c241f51872f69185350c6da3505c7771d9e1d856ccc63358d9d350c2fe0a6442335084223528fe57b4dee67b4851e7b64a6f2ea8a6d27dc11685689f578ec86e78e61b327e89ee34c8d0986bcf9639490464065db385e8f921a787eb4bd87121fa53a72c78c8d3e0cb2e31490910a4c2922734dc72f68efa76c8f760a792b60cea1462f18dc53dccf722e28f814a6cf3e3178ef6089476b2dd86ca1da51874618f810d2c34a4a653a34e893a6019619f0c180fe0ce619b21ca199792c8ea84751eb0e2838e30c9e492becafa47a619b3cf8c523bc8225865cc5e25688b5864c38e0e28bb2863cc323234e330c68e31862cbaa323618755583aa5c361832c08c8e2ea8bb22ae8c420e05c333149c3178ec86621c9951517cf6251746bf0d286bd0a5cbd60a54e6f2f58e6d36fc8b236f42f341482f14b6de3a3fa92d93afcb323af50d72cc90d585ed03e85e4fbf3e28fbd67fcbea67f4cab0c68ca948ecbde48e617f0c0859567dcbee67d5e3f2ff86151d6c75a78f617b3e4887285c6163858913a2c78ab185ccf3e3fe4a132b08abe2678a1112ccf5e3d584b2106902522dcef222d8b512abcc4a05a8aad85bcf3e239801d44cca0644c616b0d58381857d06269e615b3378cce1228d9d0cbcefe0cb8b59855d2f60fa801d3b4c94a2548ed180dcbee31a84a1428c94a2548c6e2c58a71296d0a22968486124a035854c94a33c8cce2fd89a212882ce3c960a33f48c0980cc39a4d05e732f58be254950a731c90623258a662ca8495428deaa828847681d44970e5839a4c5448b2c9a05911fc49679c847e80c848a79349f7252894e30089f52a3ca0632090a2429840a1ba90ea4018a8e291614f00f805a06881b2852cb1a0b9612f37f837184acd9e04b8d8a03c9e21848cb3e253a1173d8a115821cfa231242e725289520b9605b252894e0458c0227b4a83252895231e8e162a05e731259e72816847682161170c28bcd844d4ae25694c167dcc6a2684fcf05e817e6344fbf40e8401302cfbe3028fcd392c1c65634dcf3739a8e06f95fd373c1ca07095e117ec16637385f9328cbea67d8ca125fc97e29c4e3f3928e3e33e610b6929a463bc9a4d840d69a224967983fdb3238b9b4d83edd2638b9d0934dc4ea13b803234d60db6d48e2e6cd51270f1912580ac7222074fdb3f68d8d00ec03a06c4d37331842512dc15e13a409334d84b60248425807c3964da601765f895a65c5edf0e696b57a8c7221e85e9f36b84d90c4c2be0c45e9b033845979ddb92070961d36fc88a22b9b7136ecdba36f9e763f25e97222887e21c99317a2cd5a3645e831e28915358cd621124587052858579ed56a0e595a1799c44a790cd9278bd0da4425e2b35d870d44ac2b679e4dfb01ca0f52a1e1a237e464f3568d0e44a807b01ea0f5161cdb6161864e2a184d917ec5fa13c42fb23482f96f5cbfe158546338b8ffd391d4f253b8065055c08a0958155266ce462668ab5468d0364684a4f2f58a4d3decf463628f79125d46212384821259e29518d462124847a79054636f59e2d517d45e51886e5797c05a00f81b1794c3623125dc73be9dc5791c18605e966578cc02a1f55ddf4a387d5062cdce0624f1731d8f1679984a11e4c7922eb8615771c9de0ad9c7748591061c75c2737384ed6f5c48680a5bc301482e16becefa0304d4335084216bdc09a0b85aab31881860dc4e1f35d8e1d69ecc6a2fb8c91681cdde3608eb1677cc763838f163f9516b3cf9169650c8da07553873039001055c156069538302980ae2684cf7334803a33d82d23c984a54b1d0d21b190ce32181c226290023038a994a3c02a4a0cbee31a9ac1477c4a212980aa0b451c32c98d9a27e4a132848065469cac22af8bc6310839145ec09a02889a145cce2e2628a064709005075c30e075830e0e3838a0c5a155041c6e640a40fb04180fa01951532299fa944bc156083512b3648fdb43690f5078c99e0788ab93d2c11a7944f0332e99c90c3c34e0c383853bacb2609f4ed70d3917936cc34a3e386bd36ac8c20e24cb73dd880a3f34a9f3be89de0ad869e69e49bb2c991dd) (ReplayFast.packedGroup 6 0x3b19a911bcda9a40d8ef22f6839e86698ba6a082361bc9a7d78ec86221ca11e6a05e332e28225375cdd613c46f33c186f23ef5c3f0b384b970cde321f4490f2439e393decbe23de496723589656f9cbd670c5b6f300a19d686cdd688549bf2f989bd36ecdae36e4cf70178cf5238cc7623852c72b592c545ccace45c528b32092891b4cbd61b442872b38285251c076251524b4929029376ca0e37659df2209615500d5d203a9a554bccf8a3f1496741589654b3c89a70f52a32cf92f129fce1a29f4f2f3338cf23cb4b0f2c38ea52bbcd9a27a4a0b2828aed47dca0a50051ef3d888ce40a51b33d888ce4b3453b2c185393dccefa277a1464ad8f71462de9281984768264f773dd92f5461d1f60df504786c80aa27b4f0f3e590466778f0e347c4aa10642ff4798dc28bf42bf0bf82be0ce4bf30a78b55285cf964118336347901924ec17624e44a71298a162fca1c512cc4b24084f771c487ed3dbe1e2112487b21e9b6d268c9a246284a5336cf3e3364dc788a9815350c64607b4afb0af8d4124ec26a09f81ba2b28a99243c88a7a546bb17b8bae1ae47873b784b90cdd0463e5893907bc39e0cd878671682f61869d1a2f68b2e0e598422ff8b2a17f9d2a22b83422439cea07b9a4e044868e09e81ba0df90ca85189de1f19bf5243c39e0cd878671683966108bfe2ca861a7469bd673f8c5232694ca5338afa787873a045833a0bfa2a107bcf460bd8c864948d8a4ac89221bf8986262890e7439b9e07b8e5617247870cd839e18683966108bfe1ee9a4e7469bd673f8c522ca85fe74a8f3e1e19cea2568d8a87c92a11e1cc5204587ae3719bf50cdc3366f587862f683360e5839e3218b1a0d08c6e8ab98463e28f3e86f47870cd9bd60cd83960e7a2ca60e43370e5839e186878660c9cf62f68bfe17f9d023e283366fa87ae712870639dce764bd4afb0458b222f68b2e2ff8c860bd8f463db4a2737f9aa91e1d1b22ff861a0e78b2a17f8c8e30a878686d8afa2f68a268659185289cbda3bca1b62ff8c5e32181160d08f764ad8a263e28bda3bc8b2e86d8c867178f060bd92b28be88b5461dcee711834247b4afb7479c520d0870622b82f64be930243c80b20df81ba2be9ce24949a46044868e09e4afb06e8b6a2bea2ed1e1d1b22ff85fe186839e0c287ba8a687ae1e19be62f8a1f62f8918668661f77478ece6fb478731781160ce829e87e8bda1e192160a08dfe4b8a1f60d081620dc81768a161fb3179d1e6919bee0d0a1fa00781624b9a28642fa2f56f9dce22f69be58bfc98a2b389d18a6d1b2186839e87cc7ae78751b318683960e7983a3bc839e0e583422ca91b25fb91ee611905217f8aa23258bae60b8c2e4068e26393a23a60d51ef3218f8a87c51b32f68ef20e783960d08c8647ba29a256982e05490526118f8a3cf8a2646c51ef2f68ef231782824b89162603a2666118f8a4738336058882e5f24f6f47b8d823db92a24aca2fb25586ea26189ed8bdc1760dc42c30b08065243c2f6229890d8a8cb260458f9e8678e968a88b4d34fc1968a14d3b34f8d3a12862f33bd8f05686da523b39a196f9dcee3b39be586fcef23158b2e22da1be3dd895637792b229c8a0242562ef74186720729b958bad0224068e5224162e73d182f61ba62e30bd837d0cbcc560cb62df3778eb1892cc5689262db2808a7d494cbe249462d72c6827d8b4c2ea0bd98058b3d6f65b1895a5b64d430d68d41495d25629d62cb2c5a1758b1cef21105b6f2209b6d077c1de06562c32c682758afd09e45d57432f6974188ec95a88e9145896e25a3938afe30a8c2e2ad8bc240651472b391458aecb2a3236213315a2118adcd8a3dc618b0729fa93cccc561104aeb31b8aea8628f318accb2285d6263394a2618abd0523d4620f2c5a20d3d6cb8e3d646e326886e212962ab2ff85fd8a9d052054465f045865e8a8c19609f467719d84be09a857217a846988ee23a8a6629f256a29b2f68c522d462971dd8f7212089298a4cd3e25c628f281898a2b381ca2a6628b3e5904686b890640848bf22f892932dcf4632d62871a18ee979acc5e79a62833c68f1233e627f3958afe2af52a32f692a189ed05e69e62774179ac589ccf6223ea25d89bcdd625e5dbf2b4a13d273cdc227352df69e9839111c98a76f844523bc8ee41492dd12ecbee12e626b2fb917a88762674148009898cf6223e902d04dcf6223e8135897d05204d625b4149ac5895c41a414901984ddcee84d9d11078cb02078625341486dd893cede80d624b0ac832d891cf8a3e39c9d890ca063e061db317a1d949ecf8e317927988fcf9246ba17988ec6c64834d4b3848d4a15c527f49f844188dccce33c8f2588cccde33c8f6641f622f3628295491cbda4914eeb0458ee9353d75603b957902bc0ae353622b256981d889c63678250ab40090a90a3c28e0f76223871a0353b0cec23c98cc23d940d7116845e035800d887cbee12e918a67d621b0e89609885c17213e62132f68785)) (q (ReplayFast.packedGroup 6 0x5bd8ef633287ea8758bc2002966e3eb89660bc918258996e208495b2072915155ecf7e59296f216196aa16491f25be88c61e496f63bd87ea3328fae00a893e20995d28359602189896658951f33df964a5bc859216196aa5a3882a5bd8f8a3bd92123198fc255e92d685f840a56c870647c568f5bc859216196aa40d882a5bd4f7f164858620896a91fac58641996a9164d6f23df9a225be87ea164903621196f53dfd6f25af968e4be90f268896fa3cf8f7e16196aa1fa8bea68d56bf68a95d216196aa36296be68cd0662a8568f68896fa5a385865aa9a321fa5a2b161802a5aa5a2316196aa1fa918269695b10aec98a0ae56d32eb8c91164c5865aa87ea69885865aa9a2a5bc90365be918256c85922ff9a21164c5865aa9a2a5bc90365be918256c90325a385c25b48c923268aa230b8aca2bf96be00189665b88be259b96262628a062248f460bd81ca1648a9968ac7ea16196aa68a9a6320f96f568ada2a56c87ea16196aa696c39668dc7c255e5a2b580968e1fa85865aa91825be9a2a5b4a1da4b5840a68cccba1e9966d68ac5865aa911f4198f5136cc89e46a816e50247eb1fa964a5a385865aa96f236c95b2447903268a96f63328ef640d96fa233a20204d8e4e58996e2084889a8625a2b5bc85865aa8db256c9e3e688511f5bc8db256c87ea5a396f2592911e688c39655e511f16196aa44796fa4168006684cc2e299511f16196aa78f96f63bd8f3e6284db31fa968e16196aa2328db246096fa1d887b659285865aa957a0b692120aa96f641886de00a8d4e04c9e2536cd03259285865aa8346232918247a96fa1d881ba40d8a661b78c965bd957a5af8aca2c497760aa96d25b88a062628a9a47880866aa884258047eb592968e16196aa59b911e36c95b20d196f278f91825bd96fa3e3889640d87e9681cafe4264db359b968e447964a16196aa78f8db25bd511f55e911e59b957a592968e16196aa67691825be4db336c96f11fac69e1fa8cb962bc34687451f31ed966d46acf8e8744c133e391a92e4cc9e2abcc4632a4a6342486c62e48aa5161c5860e795b1164cc8647991f24008592304458716196f64178b7262b45875bc8a6259b90420ec957a2ff83024a496d22ab96fa161887e3ef968e4a69306792964a1b3962624a86321f195d12abc3b255e8bfe4a496d20c08c665bc9042298966e3d1905224d8a664268aa25a38c322b28afe5af83462198f8e0e183825b8898a24081ba31f8a065898a9a47891e647c8712424854e1b387ee2e5877615e89292aacaae40b4a6362b8bfe29885d65bd4a6362b82362468fb21eb8851182cbfe0c68f6223f8caa41b9a7e0058c3a3238bce2aa8a61036c0da118458759b96f22198f8e1f8891a5be924e4bd92fa4bf93024c1839e1c483ea43c86c61b395b224a83b255e8bfe0c0834631987ee34f8dde14286225be8c8259b92925b485863238c320e18382242860a0808ea65b88d822818cda2e0909d161caca2bf8b1e5b896be2628a0649491461618a9962bc3b255e575b130857149fcf8e49f55d73e3869e49f54031b9914d32bccae40b511f0e595b1023cc6a023a21d442cfae3e5884d353cd4e50080f203996bd353cd4e614496328c89c2258509b2ff8c992b7ca922b744df36b84dd136ce1a29e412b010803204a41d3074909a44743ff34383fd004d10a448844a00484d934fd03a4bc456734f975a57585655ddd0666b155d734f975a57583b269255d74198d3e5d6839662ba18269a9a7a1cb815269b9a6269682ae3168a062b3898a46d8e6e2ca869268153fb4809be54fdc8da1e44d3f279a2fa69c8bfe30c8c4e31b8c6a6989a6e2cb95d64fd9a7634f8c823e2977668a830a1ed9a4a0e798ae0e0a18207982361d89a6a6849a322188a060d191ae51853f78aa95d534fc75e69c95d631a9a6e31b9a623138c322ff93fa4fd9a763e28f4e5dd8b2a3269066692839e0fc840221f98ae3bf92f60c0838286083060799a220fa838669a9a1279a890a45c849e2be8d3e696577740c85f5575cc6a69b8c6e6988c4e30c95d60ed817e0e69a4a62ba17e46084162df9a3268d9a2a21883461f09a220ad86025dd83718c0c0c644b62fb2ffa2fa57583b66b09a498becbfe8ae61832c0a1810c1c3060768381861e1868bdc3ba0e9958d8bbc046014820d8a8cc022c8a29b4198c9988ae12e485621705984f904ed13a12e903204e620b3cf8f466f461fb4b890f25d061cf05984e90b2cbf60b2a1cd03dc30203d61f7031812687cc03208361e32ab8cad177cbf617747870a78785871d05a69e499f2ad8abe267820586fc48e01e52ab00392a986ccf4e1dd4dd337484ed867e20a61c518f0c0918e69f619777787d1860c1ea8608c2a30c8aba7a5cbc60e05a83419872d304cc120df46cb2dd86ca2a95a7f0c0838d14ec53a0eb95e114eda8a2caa1766a486466a68ef269f9a9e41485fe3258aa22ea8bae30a8c2e6a1853a4069a8e389a23969fc6466a6a176) (ReplayFast.packedGroup 6 0x220ca8a15d87b60ee849e40c821223e8882233800630b899e56380e618d86de04c893e782499f12783a257b86de226813257d80f2783492758283a263848fb40c800a220c7266399036638484f583903658247271c9903688647270e8960d0e9c3ae581413740c8f0e002813623f8e360e9891a86187ae21343a740c8b2a42683a512ac3965e341370ee849e40c8f0e04d853a18c8f62246a2024088e4e30b84aa38d888218787251f7db364109b311c9c2121a58dce7e944ab3d8902230b86de311a202393849e04d853a18c8dd2002891a0c6861e0e48696182a1f678a87de1e89e1a1c98a52249886a57b43bb40c83ba12a87b21ea816226788fa38d8f0e4428c9d23ed15a23e903e19183b658348fb19188f93c3cf0e40e903e6d2499f0ee84aa1ec87ba26781620e9c7ca41083a65e3499f058899e45683a65e4499f058903e64547cb0e5978912ac4aa1f287c6267885d3c3db4e4109b5138dd8de41098e1267d8c212a45870ab9ab512ac58612a903238d8f0e6d4903e2674f0f40c9042267c99e0584e3738da1c600a4e3716184aa05890421efc3b25e345875e2924a00a940d12ad03212a9a7a70c44ab1ef816212a858640f8e35161c7be1e344ab1ae83bb40c899e40c81620ee87c61e3904240f81620ec935a4d7978e5e48c723e587221cf84aa3f98e0e1614d7b0e598e11e3cd7a05843bb05890320ee87d21e3909a2ca88fb0ed96051e3d0320ee87d2058904240f8bfe0588b726d4877b0ed85fe58243bb05883ba40c87ba1de878e23e904240f940e5da935a4d7978e5e48d56455914e5de97823898f0e5e18efa88e8f525df540f0ec816123ec16240c9aba5e2924a6cf82b25039b4e40e9b4a31c8d566c688fa325540f23f940d23ecafe2c49b326c984e338b96f50eec53a1389032267816223e87c65b4978a19183ba58156d3058903240f96d25e486460ee960d5b4cc725b4a1ad23ed032267816231c88fa40f98ee6378a66645c3a65e258ef23d8b721f448fb24698c21f488f623e97920e998e5630cc724bad03229944e314e84e21f281624ba903a4109b4e24098bb0e798dd4badb4a40f9b52240839e63844e34ba84e21ef816240e90425e29b4e240940f0e998dd4bad78e6d292ea058903e6d489020e998e14bad03226744e340c84e2267da7a00a44e305887d240e904223e9b4d074c99e084414b05285aa2a481d213851271218d5e2718d16790912502fc47a35780be7994d8f3578d8d3d6c17a06195713b9c17a06196d53afdd82047c11e3d646a33d18ee61a88ebd047c11e2799d85047cf5a31990423ec811e70692ea72e87fe4b98a6a277940d047c7ae71c811e3bc98ba75e52eb7618ef6047839e71c823666b4f5b0ec9871047c75e3d6811e6994f5b0e799ae4108f5a6309cb93d6cf46410916221992d64b892ea1bf90f21b38f5a8a558c33d183020069e4a2189bb218c843624a919246686fe43c8f5a1dd411f71c8f46410811e74e8be23c192b685183b65b78b2a1f1a17670689de75e411f2ff839e66b83023199042047833a0a79246503d40e75e58bb5039282740540f85d8b2a0ed96dd2bccbfa2bc940e49b56f75bd9be548cccaa31192315d9c1e638c493b2628a0624ea13d3eeca063ee56fb38b898a28186c941ccef23cf90713e6c8ea00646d73e686d52d5c2ae2d556f74808a56451524b40c9a792aac5f223c8fae2f28aaa0e2414f05392495bcd06232556e3318817e76f56bf31d8c49201c8060dc56ab2f88ef26b653873e38b2e3bc909e4b98f31462c98a06e91e22a64dcb3728979434cf922279005433c89e38b8f92401502f40ba02e121918940bc3e21249189363c44a78b8d8d30fd03e3cf8b75301c88638b903e3cf8c052b1c902080902e30f8c462b18bc60e447433158ef21d04aa7415813526cd0d21b190ce321898a07293862a9454b3cf8c825c3a15e2fa98da2cb8c5a0ab968e62f87a663082ee31c906220c86de63198ce32e92f64bea14615290022d589b20ca568f3be9245056c15a069487b278887959bd9162569921592c3020e056270e79599580cefe75c55e3278992521ec87a64a49e327899ce3bf99c1278cef63be99c521bc86e278993221a98e9278c86621d98ed21ecef2648486f21b88791bec51680e46f379686f20bc46137879d227458efe6fc40cb27880ca1be43db0f583da18455d33bc8ef664855b36df98f22249b711bccef26c1453b14e92923d4911e8ab8bb22fb903241781626a79a966a49a9a0e78f3e62e974278ea1ed14eda961bc853a5d946f36a58bfe1bc8c8e3248b2a41995e2482c3b605846f32ff92926a285d631a9a92482906641481621bc9a9d482cbfe1759a9a31a9a923bc8bda4a49a8a4268aa22b28afe2ca9a866a3993a5784dd30028dd27099019454cef24588fd28844a5f29781ad3dfcada25686d101ecd1a1498079380c30285a47eb38b81c64828ff5161ce0289542f33df964a5bc85865aa859247c96fa2318792))) (q (q (ReplayFast.packedGroup 6 0x414a2591efc77a5e382ee6d28f461ef83ae58247bf6d284d22f881368609b3631f898a1869b422cb8922362849e1ef928e05847bf1ef877b1de960a2c892091dec77a0588b232c887c26af4b236d281361c086a6582911e4199b2a69e9b4233281ae3be92751a9cbfe1a9478f3be89bd1ded422507839e6389bd6134a1826d29b2a6cd878e6ba877a6d488723e48f3e45c9a9a264cb2a040477b2ff87791e3c39e638893624681366d49b4a3cf9bd61348d426ca98e28608e02006907a6cd81ba2189a9a2628a0683686c917dc87e76c44d31e385f62649a3205883b668c81620e79a322c88bfe175801a21889360588136134960a5838b1e581a1761d09579134c2362d0880e26e84d12c8cbfe563a1668ac8c7263698e217f98de3b198e5264c78e68c8991291d1ca291499317d878e264816220381360ed95fa57b8aa23558b1e4149606582a176583a19a55e49938598c722c8880e2d3862230a81168ac8152058a2a626e867239e8e96127853a49b8f9e1ca89f20a7899226580ae1188a5a836a0fe3ab888621a9aed3abc13624a9192465840a85191a28849b451e3c78e05885f62ff8eae6c885fe0ed95f53abc78e0589b1a17d8bfe1759b1e0e798ce4a49b0e3ab886221c801a6b74eaf3cf8c5e4a687420899aae6c588d33b79c3d1e3db1a17d813678f9b1e44790666c3909a2998aca2ca8afe30c95f66c4839a28198ce46083020e19b222348f3e3e287ea14e45f71e3977a17d940d32dcbda3bc8cb51e3c5f61e3880e2fe81622a88d562c7905285d8c8e3138eae0ec90270e7970d3abc3b25e3977e5e497868668ef20fc977208d976d17dda325de85f63ab4f7f2bfa29917dd0660e598ce3df9b1e69e9b160ab85f604d8bb21659b1a4549add3dfd1826c88c828609b1204d86164189b1a2ec8bee1cb8f3e16590c26c59b0e6b7853a2cb8c5a28183463e491ae5024f7b8bf8f2b03789393c3ddf23059f513abc3ae57d4e4b3d388aa45c4e3728190964fe4e2323fa201374c6ea480a29d373c17e5aa4d7f69e97850a8c2f60a8484f2c090990f6c84e5e243d34e083d1082c396555404b012805608283d912bc4ae4aa42932f5895a2b3898a0a44d2b0e7958d349c39a57e4af3018803e0b4a21d05bc16e401492731589252a2c2ee27f4a531bfa119273d1e63da89cd249cbd62d643bb394890211483ba40947df5dc83966314287256828502ac0aa25d46d35e483ae58345e3236896611483bb31185e10d8c38e0e28bca311908504fc05a01883624a841370ee81361b4813e78f883e1f543a70eb82f10a9c0f20ab829504fc6d240c9a7a04d83ba12787de2a8911e24982a66b49b1e6d09b2a3d18be22568c5a23e9abe1f0813e5e342a71b487de249903269e81360ee90360a99b4646098da0e9899f2ca87330e682f10e9da7a46098da42683965e142a74478aa23bc83a61d18b2a30b909a3268bae0a99ad62bd97910e9c49e0e995ea57e873257d43a70e6899e4609b220e99b2d267d8d263383a703b83a5249d0322a883ba1278d8a6c790366c8918263383965de8bfe17f839a57d48fb0ad88f91f7d0321f78c6e1cb8a660ba48830eb97891f7db4a31981366b390320ee849e6c99a7a6cf8aa26c68bd625687de426978a04fc2ee03c82ae04f8b551f7cb2a2bf96062209b311b4d03269e81360ee849e0588cb21f686d22998bfe426a2ae17f8aa22bf8c4e1f7899e6cf9b1a6c996062f58925267d0426c79b426ca960a2f88927256888305f80ee0a147333de87328a746d30588cb23c343a73148f7d04dc13640c8d261b487b61e981360e983ba40c888123ecc5a6be488331c888269e8c962b2858612787464478d7e0eb82f257da22e57e45870aa8585220c49e5da8646185911e55581322fb977e06b8a520b6978605f82b677a47270e695551b4ccb204d43a704d8cb204d87b631c87460bac3a65e2413704d81621e987b60ba853a22086d223e884d1b4c13605887b60ba853a22087a60ee9032267892623e98e22a29b361b487252a2c16219b8e562bf8eae3aa8af28568d2a4478e21249c13605882ea14e87b6220899e40c8f624608f2a6cd86d2249499f40d87a62a988fa0e598e5220d78a5e390362a997910bac13605887b60ee849e40c85760ba978a5e390365e488ce4608006880970e30b8e4e1d186de0848dce555813224f8a5288942eb0ba88820e982ea220813605890322a2899e1c98f62233902a39383a257f4d7f2948d7d2a2d03246088ca2a287626b14a8b6ce90366cd499f40c98e2635903646c98e5220c13605887a640c88fa213839663898d640d8b026398882325484f0e598dd0bac13605887a60ee849e40c884e69e815223e86d26ae9b4a6cf9b1a63782b248e8bde03c82ea04fc13e0ca46d340c813605887a623e81521cb9a7a0ee849e0e586d123ec236216488330b80051b4d8e2636887a63498ce3158ace25680f236286d1213c13605883a621388820728e49213d1820eb884d) (ReplayFast.packedGroup 6 0x4a485d652b81a653383de2b4817e5308f221d58ef22c79f65049c12627d90524fa94c6252803e3378cce0138dfa054872e69e936a5298d9e04ba11236280f27a349f753194d227d903636849f70b794c65348a1a3cf8f920498eca27d83026f58bfe52994ae88c898a2b38a065d9923e38b94253b2d4c64da94d23cf8e132ca864685d94ce22e94c1286d3ae35093ae40c8dfa80741270499332286936a5318bfe1ee8dfa40c8d424eb8302414a23137ecb2a4264a1b049933253182de2528f4a5298a1a52ba14a5338c6e8b2861e530903237dc2ae4544a1b2ca94c62528cf23338a1a2b38646533a176530a1123c88ef28384da319194cd1d6d9f61d6a03532cc3ae4da4a733f083ea3b241270b7812653483463e4821e252803e254805a2bb94a632c905e1d5815b31b8b1229c815a29d4cb30878cb269e94ae3188a0631f94c28448b2e35fd29e5b84af3252913a8449f512bbc94a2538aed049c21e1f882de252894e414812632c87562bbcbfa2c78aed1d5d4ae05f8ad253394c625294a65aa94c20f799f680d87562bc4cb3252803e254805a31b85c24208b122fb925629c815b38681a1049c2e652b8d5652989523e58b3e31c8c4a414821e0b7803e016804e04f815a05f8b7225a936a049942608380ea0719de50f3c8fe327831a0f34b9f2e7900526fccb2814a03e1419ef91d7c3ae4ce44733178b2e2568bd60d291ca4808a3e3ed8b5110acf923e395490c9c3b64c542ff2568bde5bd91460c982fd0b7c2de52c842a0ec9375119cbde89242e72c482e510ac42a11c946a544875e542846654782de52c8236523a17a4bda14627787ae512475f69e905e0f744732ff8302119875e88c44672ff82de52c842a0c085f217b907e523951a54483de3cd904254297423bc92b60fa8f3110ac2de52c839e4ee42df0b7842a5468fa2119937626f92a20d5847126fc42a31c9519119c2de10a8da2546442b3ec82de252842a4dd846688d839680d93ba1f9c23670c446710a93760b7846651a823611cc3964ee4467252874a10a93760bb95123d18d7e3ec803e33c8062333950a3c882d63bc9dca26f9a32535442b1f082de3ec83de544950a85f93ba0d08bfe51282b627792166b08dfe0b78c6e53a9aaa20994110f7cc6a85442df0f793ba0e593760b787c251243df11c951a54483de40d84290f7c2de512846611c951a54483de51a8f460b7944a25288ba542874b67d874a80d44735449e3e4dd8c72418806200f8cde333804e35f9a7a1b782d6535802a84a93ed119c7c24dd442b460951d0f7c2de1e994490b7ccf233387020b7950a0f7a15e3c943df252a0350b7c06233c87020f7948e544803e3378cce0138b4a3be8f2e0b7946a1a7802a4fb846610aa08a818843611c83e650aa0ca19694110b7d48e0188cf21c083de37d951a3e38b4a3cb95123be8bda00f8cea01687b64dd82de0aca24a24b9ffa40da00254787e62a984fa7fa4df71c08b4a3cb95123be803e0188cce00a87b64fb842a4dd82de0ac88427f683e65044da385f90a64ee4d7f252829e0ab99f65424d2b3698d1a37da1a237e4cb332c851a143a0a932cdf321409f2115fc55615f4b7b31d84a1113c18605e96dd107ce1211340a7029874e1074a4731f8a064258a450b8c2e200ba1f12a6c98a2568a068bf8b7a2a64c1340d91a23bc92192e8cc7e2b3898a2cb8c522568d661ba8ba243a91ba1b18f7926bd03641c47bf2f88ecd1b4c71230445873398e5d0bac4aa19182e914bd2fe1b191450bac52e08284aa0ba85861aec6162ec8595127c8f21ae42eb1348586460906278f86161529a7a2f482ea1b483ae04d97725e488963e48cda362849d1b4c13657b960e55582f22258c823e48cba0bb8b2e3168cda4bd93023b6a14626b8b55161c1622798da1152cf4e3d19b4d14bc52e12a854a05886460ed95e9152c52e12a9e3e1918549127c02a127420b12a864612a820a78f81620ed8d29082c20a5c383ae563420b0e68209152d5ea0eb976d14bc4aa152858614b904a3e5816232786d2191a1851b4d16614b87ae212458732c8c721d19e3e1b4454b12a85862798d7e15283b20e583ae05887be5d99605152d02635f89e604d9086058839615250870ec8d7d409cd7e279976640990863cf813618587a62fb95e63ab91f1409c3ae35f4eaf0aa8c5a5a34d7f2798d7e0588eae55597664094eaf4828d7f279813641887a669e976a5e297861dec2b61de4d7b2569f551b5cf121b5458712a8c724178a6612a858635e864614e8eae5dc8d7e5da87a6421cda20584d7f3cf813650292f685184aa41789de35f4eaf368882a0584d7b12a85865e29e3e32c458712a8d7a19185868bd4d7b12a858612a81620c783961efc13615298dd161c31e14e81360ec816241888ca08d9a7a1e985860b6a0062279ae26b99aa61decc5a3cf968d12ac7be6b484aa638877a5e383b20eb816258288ca1d8874512ac77a12a47bf1de978e1ef8d792c8c0ae12f4923)) (q (ReplayFast.packedGroup 6 0x52281564048a3a7dd42632ff830241f8a66323901269f83b609893290b4c12204988e652083022ff907e0b78cf233794a23d985d64a4949a0f7948a52489f63238aca2ca8b1e4ca94860b496a927dc7622188741239c3022ff907e33c8cde46087b63d946eb3d182ee1ba481b08da2311d7ce2e2218b75163c9f6534446b3bc8c09027d22e2f285f1013c04e4f2905e01393ca31c809e4eb83b22999355013c09e4eb8fb201383de0ec9355086d0423cf88e6008405b2218741013c09e4eb93c2049904204893aa0ec93562ff8ef22f68fb233c8cce3c8803e018805a337804e19593da84893a23c192ca1b3905223b821a4e6846a7f58876829858e24a46573bc90423cfa1fa008409f19593c202793ca78f8cb1027c6564f0894a80d99f633c8cce3ec809d195c656056cc6e1d18159195c1224ea81260b793b6195875e2064a773bc9f6d1d7e23a5bd8ef20ab93ca78f9355195ce261d793da195881b68c93b11d7d05a87946572b3898a3898a063168e2e4e6906619b86560ab82b64d587c24e7465746d923639b436b45191e243a8c622818c7e25696f63e0836a29044732548b3e31ca0850b4c17e5224127048949611c93c608d9472049907a50e8b3e0b483560b786564289bd61cba2ca158880e206938a40c90525498bd25378f865508b2e2628e2e490465704982d2254894a2c68c6e29d447311c83964e242d30b4847304894962ff84724f1830208d893688c4473049839e1a994c50b4c2de04994fa3b294c64198b2a68c9a7a5378ace4e2894a00f806254982d61d741274d081260eb938904bc35636a41274d081260e693c5049c122525805a0138e023e6820d048c12e04990a6049812e04893c678f8122049812e4fd95423e482de31f803e33a8cf20188cde333938a0d1847251c87a60b494560aa8842506a14e2a094fa2818c626aa818642c9db64254473048812604b93f655099da20f945904bc122049812e11c938a19587460eb9341195d38a419894a00f806231a8c6e54982d653e82ae804895a68c94dd11cc12641981222998bfe30c909a3138b2a80c93c504bd03269e812254e81260b795262cb8c660d18f8e31f812e4e282ae4479a3253e8e36537412f40c8a662ff8c6e04b9a3242694fa4f194de2b28a0611c442b2368b7d04bcc321958429048c12641981222ff909a69e8a664479a322ca8c3204b8aee0bc839a4f08c4f460842b10584292bbc1264268aca69e9e3e2ff82de1ed8c4e2bb918210a4c4f0b78a0633c8cce3c8894a0e693364d2895a3bc847283a4aef4c693b237393c904bc12669e94f21ed94662a787c2511412304990660b7803e33c8062333812e04881521cb87462ca864669e8c323138c9a3c882d62ec85922bb93b653c8f320ab918245490365414aef2bb93c2536952a46090c210583863e3953250c9b0235fc86245c4aef2818c7e2cb8a1a5388f8e1e0834687f4a1b2528ace1d7c95a0aba009164c94a4dc936e4e4937e2b38ef2256a0e1048c12e04990660b78c7e048815a16493564dc936e4c583463189182281939669e8f924df8b2e2568d7d164c12200f815a04b812641987e20b7806269e82d61d782ff4199a7a25283ae4c69336164918225682fe0ab934e8048ff224b9ffd04bc12604b8692125412f1258a1a0499a324199a7a00f804e2ca827e00a812d286c03e049906669e9a32447805a3378cce79781a61a08b2a15b8eb200a8d9d274c8d6897448b4198a650c9e1fa8b14127286832604989d22c7848a2bb4f2b3bc8a712bbcaee1f6448b12290524264da331aa251274cda2274a2a6048c94a00f894e0138bfa2bb8b1e04849d335583b22744da32cf894e300a116122c48a3684edb10184bd391c3b60bc4a1b0498326391938a1228a19391c3b20494cb3252803e01899f680d8f1e0b449f70ec939510ac30288c432704982de27d803e018805a01383263cb8eda417842a0ec89d26f583de540950653e8cb239149d34e293923198f7910ac3260ec8c622b38a063cb8eda417842a40c8b2a0d1898a1f88c7e409938a0f79e725498b2e2568f8242b885646f91e243e86863ca89d1409cc62281842a0d18c7e3de8bfe35083de3238c3240995324e19549409ca0631f887285e8f3e4bd91723e094324f08fb707996493dec94a4e5939221c8f3e3048226893937d3cbd0523b6c6462ca909a1f88eda0ec8f2d3ccc72e5404f2f252937213688553b6d13a426834631f8a063188eca0ec93923cb937d3b2c3b24e243272868eda4148eca0c99a7a3188a060d18c7e0ed87e2688934a3cbd0424e1432732983b20c94ecb0568ec93b6ca1a368c3b60ec93162ff85d60f78da13b2c3b64ce4da34d3934a0bc8cb321c8c11286c3b64d0415b252803e254805a05649f704994de27d83b64cd49f72ca89f6539905242683b24db49f721c8b2a191a1765388c1253644db2c6819e136412304889ed1d5ccb24cc4127049933232c81264cc94c60b7803e33c805a3338bfe) (ReplayFast.packedGroup 6 0x3e58c2e3348f261289c31013c04e2c09c328718c011aac1765d6428f12386a9013cc020138c2e2ec9ac1013cc2e30d8fae3e58fa63d88c02233905647b8e4e396828e300905647b8e4e2a98c4e38d8e5a2338b02235804e3e58c2e0b68cca1d182121ec839604c8e6e5ec8d4e621889a3bd9e8539bcefe6f14e5b30ba25138dcc022c08c2e1d18e130e5839a5574c4f3008b0230b8c4e5c58746375c3ae5654c4f300905647b8b020138c2e37587463bd8e4e389905631383ae56ba2524479a7a56995aa88e82f1313ce4e38990565cba2524479a7a5c9972a88e97310a3cbee31384ae0a34dd73008b0230b97361d18dd30eb95b52c0cc2e2c08c01202c80a4584dcf0ad82aa60e4dab00c904d367c39a5c84d4b6608d2f0e696ad235cfae2358f9621448d7235839634b436323690563e98faa3e58fae3118c2e650869232a82fa135830e0d8802e70c91de885885a0658d4a3c94d2f3eb8c2e46087460eb959d235cfae30b8cea34b87463f8442b4158faa30b88d6394842a0414d2f460971d32cd08a00446bf0c7a195128c8da0c384d6477442b34e84a23a8404f31186be013842a300cf963eb8851013c6be3e58c0232c8cea30b9d220138d1b0e696b132ccf9630b99862c0d05a29944a334c8d2e12846bf1af8b0241691ee8719c311afccb21af8c023e58d170e5998532cd1823118caa1f446bf2c08cb23008f9661086be46097391afcf963eb98263e1905a47b98061af98912c0cd164038c023e58c2e2c08a666104b0330b8f863e58e264038d1629991825ce839a3259a7a1b795822b28b162c0988a616986e0da987d345d00e30b861e4038f963eb8c2e324885213583ae0e595b932ccc023e59bf632c918264a4cb33e58cb23e58c026fd8ceb4169a11337c39a5944cb30e597e132bc55e0ce4c4f2fb86e130fcc660d18806458428f0a387a1302c3b25ce4c033eb8f96246885123ad03235041fb23a81f90bfc9760bf89712a1cd1a2a191152fdcf8e0d1a2be1fb4bbf20b8161260c9827a74b571078571099cc262e982663234b3f3bf8ef66cf4b1b6ae8ef26ad4af32e98c49258c23228c8961148caf21468522141a0492bccaf27c185027ca4af3142851e7bc4aef0e699c52b7cebe740470b2f587092b1d6fe40e97012a0d0426ac420773a895a7464047011805208149c38498905258c962270a1aa47e8add286cef28a74a1721b95b127dc2e628547f740d87f51d5cc561d5423f093823d0b4cc5e0b442933148291178d0561784363236836125fcbde2d5408f2fb808d258cd16258494b146a1bd239d03648148e331ca27505cc17289b48b705c8dd5206ced200f465f816865d1fdcc5e47347572f688b51d2cbf623846c341086c1181d0421fd45f331491b517bcc564b0459304691c1163cc6a89a44f70229271125c2ae5f944731819e290f7c3ae62443ab3128bbe0e142ff331803213d42df3bd96010b4cad23ee424b300810e0ce423f092823e7cd426366181ef65f8ef2660415b8b28c6e203897d053c90239682020538ac64028cad049cb16864404f4ba8d4100fc126013803e056839e0e683964cc936a07b820b40c8df9056c03e33c8cce0568f2231a874633c803e333815a3c883de125804d056c03e01381260b78c7e252a0360e68396419815a68c820a0988b2a12593360bc933a1ed898a2f88b2e3bca29e4c9a2e64804263252a0364268591082d34a37e9391018cbda2cb8c7e2628dd100fc06200f8fb201383760b78c7241782e63558836082a14e09887462ca94ae52981862b38af1098c04e018839a4299331048cbae453403f00f906600f903201381263508122520804e0ea932900fc12200f9482018c39e013403f04981220b7803e33c80623339a32521826269e872e1918b2a524948a3c8909a16482d6286426301381220e69329013c1220b782620b4804e11c858e5208c721b7803e0188cb20b5936244786460bf9489163c26204882d20ec936111cc26204882d24d8804e4188471013c2d20488126013826216394a24d8803e33c8062333949a40d85f25248f220b58ef20ab83b217ba02117cc1220b48126013826216394a24d88bea2528bee80d8c6a3b78c9208685ef4199481163d36246084730ec94810b4c04e08d847204982620b48bb216385fe2ca8c9a40c90664daa1b6384458f09884721d5906669e882270c4473049826201385f2252891a1f4874a0d58472246858e17b83b23b1939117cc04e0b48bca23c905248a42d301385f2013835611c812688c8bd22fb82d2165a11e53394c2534886226b42d3049804e88c8bee2fe8bd20d5847209882de792a11e21882d2218891a163904241c85ef0ec937d0b4cc7e4e4952a51e944272294e25528b2e0bb8e2e26290024be8c3d098c04e0c082620b48bfe20642d30138936098c04e0c081260488cea33c8cce2ff907e3cd88e652082d217b945e52683de31990425248f226ac8cb62f68ef20a788b6498826230c8c6e0e18382)))) (q (q (q (ReplayFast.packedGroup 6 0x51892f629892fd224c3aa68c918244780f6318988e7339d520d18f8e38f9d9231f8a062628ace0e99da668c91827548be6419861e2ca8c3277884164249c826c082ee359441b22791710eac3aa5cc8c86622981e3e38bca44780f63189886419841a5ff82f63d188920e69a320bc98521d18b2a30a8c2e3268baa2eb8e16623916a236930261d8a062b39de24274e174198922259901a61d97b238982bb2b382b9106d88a0e682f21d18c2e001988e3cf98a268084190ead11e03d8c620eb839611b82f265899c63e38f7a67283aa38599464bd8ca20fa8d823f190661a48b2a8b74f7b0e599c66588f8e11b8bea0eb82f22f2911e03d8c62416815266383aa65182ee3d18b2a24899b231f8a062b3898a77890a92f2c3420d199610eac3962f28f7905cc1720ea4fbb19183a5178cf8e87692d6437840a3c98cba5ec85e262344b3250a021041c10612c4f033c099213ebc1e60494f773dd82f13ead9c60e598893e1c39a5cc446f11b98853decf021e999213ddc39a0eb97313ccd7660e94f2f0e699c92f2c7a62f24f035cc99ca67192126704e173c099451aacdde1aa4ddb18a892931ec30e07c838d27dcf4e33449c3225886674746e7870857113acf923e39da9106c7a65f6433721a889e74742e721183363c48f1a3e582e63858c7a27d84b21068bba1b989c22838dda312835213a4f2722398ad3c2d7fe26d97d93b4c87e2219b753b2dd1a7459b967419d1e3afce2e239419b0648199396c62a20b9785172c39665f40f7172905203d48f341e83a503dc5ca03d906673d40f723c9d7675e8e5a66894f253b83b261983b603d82f22649ba5135cfae13545cb1728e5a66888f275d8ebe73d918275e903675c4ebf17288f275d904275c45cb39699a217282f2860861e0548b2a7588c3274b9d724268c9a2628be26198bb20e1838221881ba0799ba63af83b273d4ebf39699a223c9d76460841675e9b027198f8a38b9242303cc0e1b245cb1728e5a66883b673d8e6f24b8b01396c7320e79cf60e586a661948f327986460bc85cb0eb9865135c35623c922e135a1310b7cd420bc40f70b780f639142df0e799a103dc0f63898e2e1729d6103dd03a3e294f253b83b26198e5a3ff92f60fa802239b86220b79ba60798b2a03d42df18c9a5e0b787c67034e6f0ec986640e8f8a39680263ff4e5b21888720069cad38fc3ae0e582f286099c9371cc725bc4d230e599c92a9caa65d34d1f12b800e3d94c4331a87452dec81620481723124b6f30c8b3f1059c31233cbfe2334b1b2cf8b19022c27a0228275297ca5e1a380fa09e45cb07a8b062af85ca3109e952c9cd1e5004a5f2548a5d17ec94e2548ab600f418b3aa85fa06282751c2cc521c24abb3719811052cdb60524a5f253850200f49bf395803e38f403b0158039189cc7e89045232ce96bd140cb062ae43172c98b4d0a5c2b6277825f8509aa9094c646097825220f82950a9c2b6316a22a277429778f8315097c83e09483ae0e5959631c8745094c92e31c90624a3883e1858c962b2825e47a820207981ba1b79e3e09498ca4188c721b7928e3258aca20f8bee0eb95c60bc963e36282a63d49641094d7de5f3955e5f5974605e864203b89d62db8251097c93e78f8b7a20a884220f93f63968c7241886162fb91ea3258bb20b6a1ce4a3838631184220a584c60979c2e68982ae1899fe50a5cc724188c962b286de6d99a0a1489b626d680f236282966d78982348425f131889e80fa0aa26f85020978a5d396d7e65e597de0d18f9222798ae3cf871233492f640c90ce5f58c726b14e370eb9655348c3ae58445236d882ae5e541a314881a133dc346334cf92131889e31dcf765024b7b20a883e4188c7278f97c60eb861e58d4983418872d21bc89622b990d0f4cc7645783d22de46fb0ad82aa62345071be85061459fed1bededa1429ee5068c86e06885261be41a37bd85127c7407b050898201e403701480360684503147850100cc0326f04503140a0b1313c896304412304885e511cd23211c838d020cd22020916d30dcf8a855a171300c34649f4bcb01380051f5c00a1f54b032df8c322994aaf2c08aae5c24b030e695522abc3960eb95892a9d752256975515acd1215a4a171cc98a924cd1aa44392151e2cdee3f2442b30c8c2e1e28429236cab62ae8e2606e918640142e38bb82e1235cfbe073c1ce79a48cf0c08339226c92e2df486f148a05e82b850e7cf47933cf877f3bc8f0a5d044ef24c87910d7c4f222d84ee0d78c491b8c86e28586e222388a665546e34b39935135cbba87844a318c8929114e03645084b9059c166083442b1df881d0e2cd0e124a0f50d8c2361f643173849715053cbee477404f2c08c023e98f963118c2e415804e236814e2ab84a213583860e28bca0c5902a393803e0d8820e36a86e270c414f3008b022a99c32300905601384522eb8c46053803e19b8b023e58c2e33d8429041cfa63ea841a04144a33e98c020138aae4158b02) (ReplayFast.packedGroup 6 0x22182263bd97da40f919e4c186ce3968929046c11a1ab842e12f43a72c48a7d0a8c0820ea8082022812e0a8833660780fa0d18c664108f8e248987631f90520eda2ae2a882f203d98522ca861e17f8a062b38c322ec9de20e090ae06e86c647443370ec80810a8c3b20a880fb03e98890a8c3b2607988e3e483465ec888685e92f61c487ee0fa930240f8f3e3198d3e37784c260797b2623834633497863e4888632083b60bc8b2a860868661d814603d8a62281917206e8582166909e614a192774818e1e78909051c68606784da20386e5020c12e60e85ca051812e60e90523ee809e04b9c920d18146022983a7468c660e9812e7249d1a3e389227418c7e4149d1660e8bea6e594be52d8b2a18781528ab85fe30b8c3241b9ce203d8bae2ec9c522628a062b3901a10383820bb8f4642a885238e8e1e13e8b322cd9dd677687da1cf87361ce843a10f84ce132857a1a3a0ce81580827704147022812e745983a0518fba04b83a67479d1674692126fb8f8a40d83563cf8bea6e5a18208d9d063b29c5238b92f64be88aa0bb83ea15389fe336a1b26918d8210c868e0a880f63929e6a73884d20468ed90a8c80e4a49ce22ec898a0e0924206e8c0d051c12e60e8fba7479c923e49b960cd83463cf9d1a319903636c921246881624bd92fa1c483ea15387ee1108fc61308ee23bb8dde051831a0e9a1821a19d060639ce245c80f6136819e1b9418f859880e30c80f60e081ba29841476e59c921339bee058833674794be52d890a71482ee2a28ca286c9a46357857a19e8406422a05243d83f5022c08a0a884ea41483b9022c08a0a8846e0ec82a1022c2a20ea82a202280fb1918e45022c2a218082a20229766391408b0ec937a4df988e622981e5ff8c8240f887e3198f8a3ef83464bd92fa4c093060ed87120fa854e1b382f21fb8d3e24a8b2a86081e619c850a61d827a02282765e1819e06380f60518a060e0909e0d38b962e080fa86c8cda12097550a8c54640c856a0ee82a115ac12e1519d1674790367468fba60e454704b9d1660e86420a8866671488f20bb812e7478f3e3209c9232e89c267e8f9232892f64be854e1db87761ac8fba35783ea1c48d0604b9c920d194be52d85767468c663f187ee36b908a44d91220eb82f286081e619c9d0619b856a15186522819dba424466f04b84fe215466704b8f3260e464341483ba17246372ff88fe1d88caa48c9a7e8598c3a2aca115183c2f25d999c109ac112199830207988ce0e0826a1f1834e6bd460341e8e450a8c12e0a8997d13ac3b211bc39e5cc43ab0ec98850a8c39660e412f04b9e3e04b906668c909a2bf8b2a11b83aa04b82a285f873267199c267299221ef998d0ead11e03d82f205f812e0a8a17e4bba1e6332821239f8e7200a882628583aa06b86367ce9f427ae9f463da81be578446f1f0812d107c41e3aa42a304b82a2111c89a30c84890bec6d24bd42a304b9e3e04b82a2658906611142a304b82fa40c909a2ca82f22bb82fa0a8812e11b99ca40d99c111bd032111c99e42642a304b90324268b2a0bc8afe2b28bfe3248c2e68c911e03d80060a88aee3e383aa0e6998e66c994628181c622391d247887123c9860204d883a648441b2c1860d0bec12e0be90664268b2a0bc87b60e6812e65189b61f099210becbca04b911e03d82fa0bc8bfe4199a32324909a30b8aca2bf841a2598f2d106c2f20848aee3188f8e0ea839a66399b231f8a0607184450eac39a63e42fb1a9812d0a8ccea259412f44780f60a890660ea82fa0d588c21ae812e0e19a3262281ba2ec98523268aca2ca8afe0bc987628191d247890ea20982d25e142fb0ea82a25cc873241986462ca988a0be8c9a621988e2f488223b397d90ead0660a883aa0d588c20e18bb23268b2a0e943ab3ee82a20be88220e58f010bed05a208802a1f542a30a886460bc889244780f60a882fa19182f205f8c724189ac61b791820ea846e614988e62198763e48f3e13a841a5ec44eb19182f24188c721b7911e19b884200a813606b975635381321909ded11bcfba0a843ab0a882fa0ea8fba60743ab19182f2460911e03d8fba6239886275883e3c242fb0a886460bc8fba3e142a344780f60ea90320a8918211b988a73284ea0e9861e30c841671f918276aa18205482fa7639d4e3929bb911bc2a20ea918267990322a583a50a8cfaa0ea846e0a848930eb981d11bd03611b42a32f283aa44782a203d45e31a08ea10a8cf7640c87462ca815230b8c9a2eb85e25cc988e61489222748006408901a61d97b25ff8862389898a2b381ca0a845e334890322ca8c9a2eb8cfe1d143ab44780f60ea91824199a32178988a7329daa75384ea0e9a1821879da27638c323cf8a062628ace0be923e38b9bb9178c3aa2248be617883a660745e30bc911e03d83a662189d65ff8f0a178883a5e149d768c98522b69066232876247a9ac606e987628191d24798dc200a89d65d54be74198a95298cc822818e2e)) (q (ReplayFast.packedGroup 6 0x10f48d70dea27a279808122fd17a4e08571157ca06157440f0c0840e32b47d73338cf21f546ab1fb86aa3f1488b0c0a1051c6da7a0bc46e73e4843d164c63262a456b3198c01157cace474446f0a78719119cc660fc443f38b852e518443b6f8916270e437b078903210f83b20ed843a40e84662dc837a4264467078843e0ec83b610e903a11b443b40c970237e98950fbc3b210e43372ca81e61878c323268bb20e0426b0ec8335078c55e0ed839e078870209a83ee2ff8466294856a17592922859bbe7349d7e5bfa1820d18f9215e9d95119c3ee2ff826a07883b615785d61198aee5bf86e65a4446709a81e20e7855e2408a7d0fbc26a07883b60ec855e55f982221c856a191989109ac1e20ed855e09a8bfe0fb888a15a846617596fd119c1e2157826a0fb888a15a82b61c0839e119864628544676f58bfe1c08b4a246a18208d864675f9bbe7658e2e5bd859275543ef09a8bfe07882b61c0839e0ed855e3168b4a2468f9a56d9bd666986462ca867233289e26738c8e3e2832e15a8fc23098bd624792e66649ff28338a6a3ba83ee2d88a32834426b078839e0ed83b22a288d61199891078c39e0ed83b21578b4a24681e259399265f79bd609aa1822ff9c126d99c1e22188be6f6899b0d18f9215e48bf6d98e2e70483022d28236841829e5bd859270041e322f81e227981e20ed83b223541e30e783b6157843e2468a962ff8b222948b3256d88f267398fe65989126f58b2a3e299a61f18c8e15e927a1598c2a66d98de18c899a0788686118a08210d89bd2ccc55e2c88a522a583b610f8c5a2468b325bf96923e283461eb8b352d6c3f63234b372ff92925b5962a242918e2df81ba30c8a623238afe5b94b332ff8b2a2758c8d2a6cbd62b38a99275cc322758b7d2c8ca962ff839e0ed855e2c895b623c99ce6599bd62ca8f8a6698c8e30a841a66d86264bd8cba26f4b232a58bfe0ed855e3208c5a2cb92922bb96fe5a496d61eb8f8a0d196723ef92f6424862628096e6080a27d2bbcbfe3ed8b2a8634a970e783b60ec855e3168b4a55f9736608989286083463e4887261e8a965ed94624bd87120fa862646a87ee34f986a5e284c237781452a5c3b60ec957e316855e0e79736860987a60888723e483466248b4a24697666008fbe4bd87120fa86261fb8d3e61a84c2377814621548bf0ed83b222f89e623549bf1eb9949235c64655f48bf0e783b62bb88be26f96fd22fc55e2a5888a0e783b63e288d656d98fe6f599a61f1856618c88be79a882e63748d72be8bfe0d58236380929220b855e3e283b610f8b225b5967223596052c8e1821f183061599e9a17b8ce233b946e50d94f6505803a5438b0739784360618e2e7c6488b218801a2224aef2a5839e0ed83b2157957e5cd97b6624a1822218f8a61e94624c186ce376882e5e24a970e783b60ec855e2a28bfe3e695b667385623e299a61eb994a3ef92f60fa9e6a20b98b92a2d57e41e973529fc56a67344671578f8a119856a22197b50e9cc6e0e94a5322188726e04a1764999ce2228569275c7ae24249bf2be99ce54d8e02254c1da17bc302103a18200f8951157c43e24683b20ed839e6259702674855e8609d9a6f58ade2ff8c5a2d28b2e70d826a2ca864676b8cca3bf89be08d9cd60d185ee3e389d326792d526fcade0c08b4a84189be164c7ce10bc1121a385923d28d9a10b49bf2d29d5a02a895a2b3a0e109ad76609a87cd157c3021038bfe54f954224687ae26f8b2a3238c322df890a2be855e270c73a23349bf54f9542264499f31f9265254c55e01982c6233488b221888a63f490321c888a65948f30d0834665948c30ed95b91acc8861ac488f2239c4221a9b79224df2e7c285127dc488f21d88666e147d726f8952570803d1e7c88621f96151ddd62e59d96ea3d3875d1dbcbd648846ef0ed955d1b9c87215a46d35d7863e12a41eb07a8e011acc91a21f8dbe63a46af58c8cba595466f656895a657466759b9919194c3b262646430e7959d180c3b255940db0e795b9003cbce00380d9172c3b2560459b0ed83b256144970ad8495160cf920d18cba26d92f67058626708457b51886264bd441323d841115ad03a3168efe78c9221151c88621f9799142db562d644cf3b783f110fc43e0ed839e329a2aa13395b513ec98a2b38a5645f44eb41485c1132c3b613244cf24d83025a496fe0d18f8e41489228ab909a2998aa25b996d62b28c325b08a06189918a0e044cb0e795b5120c95a66444435a4886a58a443f0ec843e110846f624864610e44430ee98223e3892261e90520eda2ae2a8957e61a985618785fe2b3836a30b8bae1bb443f0e7973510ec3b655f4433316955e5588432559442f10b8b2110cc2b61a7a10e79b914a2e38b8a29443f730c83810ead73a0e695810cdc3b607f42a30ec83b656041ff0e7954d03ec9022c0408b07d81fe019408302284ea020408b02083aa0a88082022833603e988e0eed05202740fb03e8f3e31997b2) (ReplayFast.packedGroup 6 0x6f58b2a1918bfe03d8c8e3188c2e30c81ea21e99c60fc8ece4a680226518be2218888621c92e20c2998e63e996243b811609c833a1a6846d07acbfe3238c326f580f63cf903e0c0a1823ed8b7e0e0886206e929a7639bba2818e2e14b86ca75389862d08116411411304489e608641131c0891a0448851078c3f6299411306380120ed821a04482c22f689de85192b6078a2aa56e90428bca26656641e306380120ed821a0b089de0a092e24858dfe77183c20ad8c5a0e487023328bfe67595be4f58b2a4a490426ac81e2181811e3dc8f423ce8dee37a8de230798e632f83721a190e228d85f6833411306380120ed821a0e48702332830224d82360068f9a21884322f68c5a0ad9e6e1a6844207a9bd606389de48586ce77183e22ff80122ca8dfa32390323098c2e3dc81a624a8d821238f3668b86222c2811210b8d1e12f44435c19e122a0443338081ba3e6823624d8bfe0ed818e1c080120bc929676a9c8207a811e4109d9214f842e7548be21578e068bc43931c08efa1bc8ef68aa9da90b0c2f28aa99c9086c3b60b0821a0ec839219182690e4cc7206380120208efa1c08392412906a3258b2a10c43931919585086c0121c0821a70c42c31c0891a1f48852086c3b208da2665cf41a731682b65a340cb2ce8cd633b8ce63d98bce03480ca0b0401389e8011036cbee31a917a0698daa16340130048442086801300487ae24680da214421b85d8b2a09a861a69e903285d801203683b606383922c786023e3821a0ec958655b88722f88cda36287aa554432731583251abc87a578463717e8a11040c6ae040460b18d860901ec51201e407701d8961195c656063440331584011b0cbda26b46af25387d5048d04a048438b01c838913dc25613d460f316897d17dcd0e25245df3908e3a393803e33e45cb2b38939056cb160564327410832511acc5632d44672fa86e9078c46a078436b2b38369100d0428b140bf34380bd0fbc0de40b41ff2b396a9004e1762ca80120ed839e56e83b218381fd089c7c6562401385d8b2a03683b631a82260c082ca69e903285d8aca2fb818e4a48b1e2bf9052268829e0b3801259d96965c196520d185f5004c18e004966259e87be58c401306380125b2963e10096b9004cc660639e124058be20fb85ca0d18f8e21999ea4c7932259196561ab898a281846645c8cda4bd92fa48f8ee23bb8d8a36180861c490921538e2a4229aaa00487ed172d69a58d840321f92990fbd68667a9641089e1762ca83b61728c6603683b669e903285d8aca2fb818e4a48b1e2bf9052405860278483463e383b255893124c2957255b957656188661008a063928be2262846633692f64be923e3b88eee3628d861c483ea424854e38a908a1fba1da004cb96004a1b1086c3b20fb40db186822608d83b603682261b082360ed9a7a85d8c6a063839e177818e2c79052569821a56f46c3186822608d8269089c2261b0861a0ed80d91b0c3b669e903285d8bee063844224d801a3e68e02722886206e92922ca8b1e2bf96da5c1962e5b196fa5ba44430eda1762ca85c9089c226110860f063839e0ed9a7a85d8c6a2ca905256f962611985df3b78ef61779595110c2260e783b685d8b2a0ec954d089c3b669e903285d8c6a2fb818e11089360c0801a3e68e020b2886206e92922ca8b1e2bf89a278482ce089965658f964259189025844227319818e3bd822604796ca5bb8be21578e061b044430eda17631a8b3a4ab860e2ca8b1e2bf83b2561956e55d956255c8f8a3ef8e4a4bf955a1b1844241d473f1cf85dd12bc79612b463b5a6863a6e1475b22188725e7421b2f8821909cc27220745d7175839e21d9591175d9de566443f0e7971d0fbc18e55795861ef956d0ded15e1d6418f0de83ee0208bfe06385d6768418f0fb837a391843e0de83ee0208bfe0639522549891a17f8b2a3238c320e799c226484cf2428b7d10fc3ee0de8e460de818e0fb9c7a13380f60208bfe17f8b2a769820a323839e21f8fbe3e28c3267093063ed81ea1b39bb676284a210f856610b9d49133d29602043ef0638bee31a83b685d9a7a23585d62ca929241483ee59c96d65bf97021778c6213348d769e903285d839e0ed8bee06385d62ca92922c78afe41483ee59c95b659396d65bf96e65c096c226d887e3e2969210f88d5285d8225f789b662549bf63f81c666d48d73e6962914bce2e14b875d183c3562aa44cb1ce88d5063c37a06384ca0ed839e18348d71cf84b9132cc6a06384ca0c688f65d983b60fb8e320c382ca4cf934207c46e70808e562bf91a5132c61a132444306e855d063c37a11080822ff818e4a49d71063c8d60de84427688c66020830a6ed839e6708236731834621a8f8e0ed82f2860a2aa0829d8a769818e10f9d49110d2ae0ed84421869629110cc6a2fb8c9240c8c8e0e783b6247823618683922c78afe5b5969211097025b086e65b9491f2ca95b50e4c31a3d888fe4148c9e3888c468588391240cf8a))) (ReplayFast.packedGroup 5 0x11f082811e2bb9952086996d047c20a6f5811e4108ef241e83c264b93d23d1846a2be87564918dee256829e639999a2ca9b6e197420b56f9e123e683265a6411308981020ec83b6561811241e9766082422706390420408ef20ed8c5a2f6802200482c2089843210e8bfe182830a1109bd611b840245492e60a78a6a1eb833a2d48116199446f1eb990d110c1020ed82c2089843210e860a00887ae565443b04083b60b0822610c83b20638ef23168bda2cb802210e843e5c4971e21a83463e384024b592e64378a6a46a8b525c3895624884da5cb899e5ca443f4148b9110ecf620ec818e4108ef2557954e55695660c688fe21a856a1a687a21ea847110cc4328aa8432063843a190821a566443b0c08c5a2cb818e24890528ab8a662a88c320e081ba10e965a59a96660d18f8e274840110ed0423bc8bda3d18f060c992b25a1968a13e968110cc3b2063827210c843e086971910cc18e0ec8012103e1823bc905217fa2ae054861e2eb8c2e4068e2610390423d187560c98ab9103d7fa5fda23a5fc4273558821a55942270b081020eda2660ec818e008840e8aa818e00883b210389364108ef22f6959256685d6565827218c8225103d0423bc8bda0ee97165c4971a21d827218a882e5c342c30ed810200882c210384320fdc4420fd818e6f5811e040802210e92e629aa212286829e1eb8b42702443b06390423bc87ae10e44431eb965510cc2c204083b20638ef20ed8c5a2f68b2e56181125ef982a86083463e3840221a98824b592e631f90de267909629a91aa0478a022d4979231b8b1606792d1103c18e4108ef23168bda008891a082888e2428bfe10c8f4609c92460c9863a0a7996e52794a20c3840d10cd67a6549bd251f918e0c389510b0c1020ed83f206380222f68ef241083b20b08c5a004891a10c8bfe0f08f4611a8f0649192b60a7a1464a4811e2868dee134844220b992d110cbfe110882e222444320b965510cd04256197be6bf862a18c87565e497622558f4a136a19d0fcc0220fc82360fdc7ae64b43f308d81110b0c2c20f08f064b286ce24a886221d801a64143c359e99526f4947e38083932be89510b0d7be602887609cce623c1421b3d18325082c18e0ec9afe0c99829044c3b25cf41030088012063891a0208bfe0ed82f28aa8b2a044952e6729c2e323810230c87ae2df830624281eb2be85ed008c39e00841130828d41008c1120ed818e1c08012246903e3cf81a60bc8082)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(1,34291155639),(3,4439156312191880854),(4,109121),(8,33333),(12,28501420683),(13,23124058253),(14,27425588877),(15,105667),(17,11978433962127),(18,4294686944065830032),(19,66975412),(22,4477021452534319),(24,1118157802722487996950),(29,3912966614556169),(30,3838263435479565),(32,55652436),(34,1912738515754624294532),(35,14664681465993),(36,31317904009),(39,34426680991),(41,23129574037),(42,14595962014357),(43,28507736741),(47,3699313055910415),(50,82576929485806968466335647231972484),(53,7614279934628007),(54,3844258262520242317),(61,28507678796),(62,17626457521817),(64,33073217),(65,9024753373904034),(68,4584534145479508510),(70,2143449622324460210321),(71,82543285843895506503413677941603344),(72,66976494),(73,14113035854478),(74,13766481745545),(75,55673428),(77,45154860),(78,6852980018406290524),(79,17209448297630),(81,8318107902104721),(82,2002452160196910598),(83,8600133710196882),(85,27417975433),(86,8319207421321860),(89,7259960828305030),(91,11091820987079742),(92,2309813438910749818522),(98,2365441970637945001617),(99,61505),(101,3500891359399975558),(102,3699788614818142854),(104,8315629300946989),(105,8812364343861),(115,13484427412281901),(116,2198916658883004014218),(117,6838846670840452),(119,1792492792937546325645),(120,17613566848142),(122,3375072046557241990),(123,3825818757936480286),(126,917867026478157557998724),(127,2256062974486942220),(129,2328115855856634202688),(137,8878435899572766),(143,14317310190089),(146,13833189533829),(148,34007705645),(151,23443688141844),(152,4547100726648930334),(153,28366414477),(154,21246320705),(156,450581280147553688704266256),(161,850138490570293909512),(163,970257758893682991108),(164,4088545417140809),(165,4263160526952986),(168,17337747044417),(169,8326479098892),(174,520190349187983817323542),(175,14867740567176),(178,15146913442949),(180,11689812091492881),(183,3825816695806639632),(184,3826312857559310479),(185,1211282344352865471257762),(186,45152300),(188,28491950096),(190,26336353089074),(191,3826243866301388971),(193,10947106513543),(195,49888915),(196,12599998100115),(197,7191448188433041),(201,4406377427796539),(203,2310249451334429204),(205,34405695121),(210,7444350964144305695),(215,4511847916955588779),(216,13219282370200),(218,4300063966534217),(222,28635650213),(226,20080191621641),(228,3375072046557241999),(233,27567676044),(234,8877339882616856),(238,66942623),(243,17626459618958),(244,8916518181099685),(246,11840996306988),(247,17337741799441),(251,4186670233060135433),(252,8949705647620638),(253,315046948642375904228369513488),(255,10281059184822788),(259,161888345398772605286210193359384),(260,24607800986),(262,27836112529),(263,1211162171181118603221666),(264,2365749695493233004709),(266,15212151133351),(267,1021990197193541645841041),(271,66940575),(273,50675353),(275,8950868644223501),(276,16798209906888),(281,7444210364093853209),(282,4512205830662711),(287,8174891275718697),(288,3608447090452367902),(290,57770649),(293,8949220450544149),(295,34291938975),(296,11267803901877801),(297,8600133716494996),(298,33868019756),(299,3898512979290574486),(300,8598269546522644),(301,12805221734029),(302,64072340),(306,109237),(307,2346201818698482529433),(308,45125676),(309,9024752302782111),(310,27566103185),(311,10492441101620746),(312,2290824721524350484),(313,4294124750164023974),(314,66957517),(315,34291942065),(317,23123008137),(318,28391767314958),(320,14252095644302),(321,4257600687010240020),(322,1182883855358457063956),(328,17419637986458),(331,1182883606523214594607),(334,23398997036),(337,3284753071892364824),(338,17477863763500),(343,22962928652814),(345,44101672),(350,605636478808724117937690),(351,32929829029),(352,610273305396243844713182775),(353,8953561481845934),(356,1958386855674768547358),(358,17475185998913),(370,809131899105242688649466436),(372,14821433819850840),(375,17556010027170),(376,9023586226504365),(379,3266316945465090694),(380,1948551218563944980),(382,62496963),(384,6554757913408528),(387,45656344601),(388,8881056112503360),(393,14680278366460442),(397,4294759441364491396),(403,2003297547340237325),(404,8954168252889153),(405,17078463041),(409,1959036858374294890526),(411,1885177330382583133214),(413,292715878677718151929741250694),(424,14539545719369269),(425,50672273),(426,123516289830948886958134323751695373),(427,8881054496123422),(428,6415534148846143),(430,34007774879),(431,47802393),(432,8744182524478),(434,605636407630738981682190),(436,2327394151267565855256),(437,34020880053),(440,6768205737049151),(441,27832966815),(443,6343651680872472),(444,8881054492453392),(446,8951419473783317),(450,23380213668425),(454,34397530128),(457,6062176698646040),(460,28491950111),(463,29583829657),(464,4477021452534334),(466,2365749697146938036377),(469,4512205833284164),(470,3356810665930292760),(471,6886012573481468463),(474,605636407630808374082574),(475,4512343800451637),(477,473503368109389800673402454544),(478,8813170436661),(479,2310249455772285013),(481,55896597),(482,6849877879483832877),(483,572496398676731095165972),(484,2310320030809897045),(487,3284752522136550928),(495,8744182518325),(498,11840182573087),(503,6556134204797996),(505,14593675050648),(506,605636479969877387927057),(509,6849948455055694381),(513,26194475493388),(514,4512205832769595),(518,61971139),(531,34414080657),(539,3357022184479157812),(542,4547099902016285214),(544,11840182573073),(548,2365440632115133700620),(550,25945781401),(557,27291900075),(559,2180686582855100617861),(560,8877338803601950),(563,21380802696),(564,28635902581),(566,257992979207228885844251915286),(568,129743),(569,26267918594670),(570,17686713397791),(571,66942639),(572,25005977627),(574,8330921683509),(579,8949636802314815),(583,14383608511504),(584,130767),(585,11971292036370964),(588,6147312206783207962),(593,3524013705142281),(601,34291155631),(608,34010923665),(611,31192879752),(614,1182882445438932776495),(615,7444245411029359130),(620,1356409523169436475604502),(622,14045796192913),(623,3717099047488070159),(624,24335168136),(627,1583184770618934664924228),(629,2346724447637311405721),(632,8881051532552734),(637,2310315486312421914),(642,31998188174),(645,2346093519133424512536),(646,11971292707461705),(649,29765880001556),(657,577126495305366597022732),(659,2093475991198667276),(662,4295601049061874729),(663,3752952201044368522),(664,310085877276167537950471182),(667,26749511816),(668,605618033333973108701272),(669,2254759109459098774028),(673,1967304210646059541),(675,91270360705634554757042844217125900),(678,2996110820121608),(679,8326480686645),(681,1959036857548855857176),(683,11566118412328),(686,1959036858785806447640),(689,4584533596125037072),(695,17482177903692),(698,62496461),(699,23529861777),(700,17209454072986),(702,25146241683),(704,34409627289),(705,42279072242983316549557387371269085737),(707,8390129546007216),(710,7471479506922028),(713,1211282345727947841299618),(719,7472373942793368),(725,1144937565420602396853388),(726,14871366020238),(731,7790340711988888),(734,7755020652082859),(740,34426678943),(743,13449173914909719),(744,832476018731502141739542),(751,13219285729324),(764,11972938083379780),(765,1154618100673915942442),(769,2292093078384443951),(770,8877339877343774),(772,4477021452532795),(781,2310320030674368574),(783,4512205146695692),(784,55935633),(787,4477021452531255),(797,605636479968637745910810),(798,3501490389229841540),(812,141381939357200680925007990306),(820,2310319541298420250),(822,2310319824512790590),(823,8878850632083487),(829,4512342854098477),(837,8879677144858649),(838,8879675265810463),(841,7189451003418655),(842,2237698376816675337),(843,13213498376223),(845,6556273527836837),(846,16317309628629),(847,13378805572876353),(848,13213634720287),(850,13215383744576),(856,10351839440555526),(862,2364718998162295263756),(863,1763956188262882906671),(867,2165429058339360262),(871,6766277536264209),(872,66955977),(878,1155014946033760753178),(881,66429121),(882,16451657373322),(883,7472301440264725),(884,10877036149785),(885,6344063994313753),(893,4512205824620057),(894,67187345),(896,25140474510),(900,12389944682527),(904,17626474049183),(908,24607800974),(909,8949219376785433),(913,28491950145),(923,34410413721),(925,13484427412304469),(939,4511930544056857),(943,13449174320455215),(944,8954181034798260),(948,3825468013987004991),(949,23932512403),(953,14038132087309),(954,13836277326476),(963,1003063837735832412755976),(965,9024618896928981),(969,11056284545343021),(970,605618033333971494940757),(982,7188076605747213),(987,13693736313703942),(991,56729281),(992,7516303142908367898),(998,25144671897),(1003,14113040055953),(1007,26267918565943),(1011,7189452870394381),(1014,10317281478887464),(1062,67215513),(1066,295536007888346133676176406),(1075,13449173369910831),(1076,13449173378037295),(1077,14680282805364274),(1095,105153),(1097,3842321375841801),(1098,4402208454292569141),(1099,7259957204163206),(1100,1016519721563463126084),(1108,4512205824620052),(1114,13449243308357151),(1121,13479879285156878),(1123,4582425151189889678),(1128,26267918594622),(1146,34409627278),(1149,27836898958),(1166,23381421615641),(1172,13238136257932841),(1182,1182846133996286138906),(1184,109249),(1186,1182883853432964804127),(1201,2649236575264828042257),(1206,6556823548657215),(1207,9020413817421848),(1212,13378874565253212),(1257,57782473),(1396,3825396545472490014),(1397,605617924223379307260442),(1464,22825489696785),(1469,3876132708717076),(1488,13238136807418965),(1497,24607800977),(1501,57777857),(1579,11056284949044781),(1661,55937172),(1663,14595412521561),(1665,67215001),(1670,27295046827),(1676,103105),(1694,131285),(1695,25543127694),(1696,53838481),(1706,19526677967892),(1781,53818001),(1785,23376050819604),(1801,16448965138603),(1804,28501960856),(1821,2092772303347927060),(1903,5984022706571452940),(1905,16262654500),(1911,25951824024),(1927,4547100729602796096),(1935,66421401),(1937,7190138192419341),(1940,2309813579510258934922),(1946,13378874296015405),(1949,1903479536090854473231),(1950,6766277557256208),(1952,8950050331381406),(1954,12674015933009960),(1958,12530342776463),(1960,8668436843809942),(1972,2179892115261703333900),(1975,8950044010512415),(2053,1958964517782580133918),(2058,8809174869038234),(2088,23450554263660),(2110,4582918412333514799),(2112,4582214040905596432),(2114,4547100727991107624),(2123,29767888283660),(2125,2346382171034567086144),(2133,13484427681523804),(2135,66431681),(2138,25140472974),(2139,2310320030674368600),(2140,13449243308651070),(2142,26267917517371),(2143,25953123993),(2144,54345361),(2148,27967176334),(2157,8950049109503552),(2162,11978433175173),(2165,17626476151483),(2166,13378874284209709),(2167,2328115149420424915480),(2169,17626474054331),(2170,4421706174953525958),(2177,33887213268),(2178,8949361646300724),(2179,16108462350986),(2180,23381431069204),(2181,16105367754383),(2184,16796194279589),(2188,17483789331606),(2190,2183831177381321289),(2191,600858267936971439765018),(2193,8950049647425088),(2200,34291150511),(2204,66940591),(2206,129749),(2208,4566279105339288226),(2209,13835874673292),(2210,4602590196866313374),(2211,11757019470257695),(2212,16315023724741),(2216,27028435601),(2218,66925201),(2219,130765),(2221,13238136269214249),(2222,57782417),(2224,14111153134732),(2226,55941777),(2227,2328115997146575047184),(2228,8878989144768023),(2229,14111153133704),(2230,8318658068944971),(2232,10066998415078414),(2234,2365785726078572653726),(2239,5911824375046506504),(2240,7259957204163209)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x417864600480823168b2e0638c8231c805a0ed83b26b18f5255c95760448a06559834688f411f839925e7da411320c8025016c0261918059040cc1602a88cd008c022191802500ee28235a8fe5008c02600e810232983b600883b2009896a553402304483b60048082316818e2f6802600883b22488d563e5904a31c8fb2246955a4c3955e55b95760b9884655c82ea2568ace3d6862a131a13e4a991da3b791123f98dde14a41130ed8601040c026279859900ec02627983b20ed802609a849e56140270e7802200e8112047992a09c803a047801267181120098102320818e0519bd666a819265a83463e4a17a4bd8f821898a0210699b9064c112051803a0478022009818e040992a064822618f882e0ba419364a887e40f822624a919a43c9bd649499962ca867220b8b4d051c03a230811f0ed818e004810200e80260448f9a2bb8e464a583022ff96965b683463e4a17a4bd86265ba82020e08c322bf8c8d044c03a302803a00981125d9907a07983b28608012020818e040903e4e3980661f982621f83463e4a17a4bd930618986ce61b892a2c5856218882762ec819e06483821b4834e29741130a8803b009810200e81122bb811e008801219587ae648411f1959bd62ff8f8a063903e008801265193be4f0992203d86723ef87c64bd92fa62a83ea43c9e6a49498da66381168a18b6a0af81dd044c1020048111046cbda3bc8509044c656391405b0ec80221bb403b04080121958081009c1023fa80222468026016811200e990250f9b6a1eb918e07685ee051830d00ec05a0448bfe00980222ca8c8e00e992a1eb802601681122ff8b2a323803a008992a1f198b218c818e3098dfa04088863fa891a245994e03584368208e968238d8a665873a3e7403b30c81022219bd6063903e00880120c0a1822df83060e0803a08d87ae70a9bde708899a705403b06ea1826f581023fa8022004818e246890a04687c62be9e9a20b85ee12a8ce233b94fe54594764ff803a2c1411b2219bd63cf903e70a9c227058bda38b8c06281852e36086ca70189860458729044c026044805a009811a00883b61eb9651046c05a00988c22ff818e0408f3e40f8fea00880122468302463a2324a481ba0ed96524d196da0468afe323811e30c808a2df81472be8909047d6760c082c61f188ce0929e9a5768156305a2ce10d9f120db9fe1046d67622196ea1dd8e2e28192fa1b2854e2e687c627f95d9016c02601683b25ee405b016802604681022218b2a00480823168b2e0638f3e40f8c820ec973a08da182609987e0d18f9285e8cd215e92f60ba986e4248c6e386819e8b6411b0408886016818e00480822f680263cf903e00883b25f8973a860987e301875e36093061b384a224a975e188862a0ba8406046985a14b986e386819e051882e68683a5044c3b658b405b0a88027040805a0448bfe319818e40f80220048b2a3238c3204787ba0098b7e218874246893061b3819612887ae6d841970c187ba68793f20c485ed009c18e195903e63e98aa221863200991a1047cb2a2ff8c8e30c903e3fa891a047890a2df890e1d091a263e99224c187c61b38195047c11e1d0886200686b1047cf8a40f8ed246892f64c183ea1b38d3e377811e63e99221f181971648929047cb2a2ff8c8e30c8c266f5a1823808306047942e07a9b61047d03e3b4892a1888fea0c0a23218c811e10b83163ba93f26878afa065411f0c08ed23fa811e40f892a18886323a98d823368be26ff87c6695411f2ac8bce35b85863d94113004818e02083b21d088861d6854608d9711016c102004818e01683b60bc87422218872586405b044801206382360ed82f20169591044c01206383b60bc879e1d041030e7820a04483b60408c5a0638bda004821a04742731eb994d086c21a8aa8aee675411f082811e04483b60408c5a0638bda00880122468bfe086a2aa2ca8c8e67589d670e421b2ff970656e892241484ea0c096ea299909a5b68aa230c8aca28196c68b3838206e91d22a691e2037a1462fc88cd082c39e09c821a082811230290321cb8152860811206381022f6861e17f8c2e30c8bae2ec901a0e08e2606e83b261f985a61b898a157a23a2568ace2734273082811209c83b210f973909cc21a082811e044810231680122468c0a0eca18261f90522ca85fe187a2ae0548bae2ec8c2e30c986e616901a0e0895a2628ace3898e4207691328398dde4978c1602b897234c885619d87d9086c1120a8420b0448651047c39e04483b60828022044811e08682361eb9929086c11e04483b6008891a08689368aa95b9089c7c662c421b5c199d65519c3a0e4918d047c39e047420b23b970641e99d5047c1120ec989a0ee9739044c39e04083b60898112047a2728aa818e082959a3d1832623b959d082d05203e411f044822604083b206383b6004a272047820a5c68f460c988ee5c7420b41e840d047c8ee09c4113089818e04083b63168022044811e0fc83f5) (ReplayFast.packedGroup 6 0x9a8ef621888b209d961e4b592e2198840a43c88e638984e611595ca38292be5a740d3004984260f8c663e28f3e09a8ef63f098a221888b24b592e64b8980e5e8840a29a90f219888e62778e2660e84e6115974a8ad80d105ac30a00487d20e6834e22b816a35081e90d3dc56350965d0cec39a597430b0049d260afcd427b740cb0af80ca0b1cfb221082e9032c2be032830a19180120b1430b0af80ca89e8309039c0e657280f25a740e703a80e668e430b0c7808219180120c283260b2431785d8452331a20d0c2c0120eb96b50b9c0120eb95a10afc0ca0b982be0c2992664a992e319831604b82ae04643173108dd50c2c2be0c299ce675832604b8c420eb95b90c2c2aa0af831e0c282da33286ae12c430b0af8c4237492120eb95bd0afc30a0af86be23287620eb874659442bf68c8c660c282be23282361d883ae4a0812e2f782ae0c5850a1d186f10c5dc364549be10afc30a0c5833a6a89aba15288ba0af433b31983ae4a0812e2f782ae0469c026f2964e0bb8f4e860867e7078ba26a09c110c5dc3688288ba04b8c4238d430b0c283ae0c488ca1d883164a0812e0c987465bf43273cf8ead0c5c7465c143130c79ddd0c3dc8626d9cd10c1cf8a0c1430b0aa831e4a0812e0b68cca3bf84b10c1cf8e73542e703282e60049912661998a48499810b9c58a08d88510b8c61a0b2c3ae5ab42c70eb963905ac01205a96ad091c3ae85d8b2a5ad40cb09180c90b0ce2e2b481c61da42732679831091cfb20ba89e6210801260f97ca6118f3e89e821b0699839044c2361f440cb032821a12a8012058827213481120828245044c0120588f9a1ed811109cd78a5e4976a1ef84d1086c0ca0868539091d8be639876e636421b12a885a0048162086a17e13498de62f98e62f892220af421b5e297925c3976a09a823622a976d032c0ca086827221482461ed971e5ce97160b29735091c65a5d987b638c8412080833e0b0928204b82da33282c631697e262495820ad9a022779ff2485824684b42c72cb8c663e282c65f797d617392d6267911e5f442c73bf92220ad9ff22f6982255f824630f42c31ed82e25f942730868826237801208d9912661998a6608f8a3cf8ef609d92d64b992e21028a6a43c8ff62778e2665f866213984566298e0a4af9971086c21a0b08272044c2c61118112642990e649992a21b8c120b941130c1994e652993204492e629a89de0b943073d389b665981a60b9c20a04b42c715d844665b99d665493ce4f5992e67483463e3869e0448c663d18ef64b592e267a880a1bf90de1a890ee2e18b8e2e087f21c5877236e8d0e11e8d5e32c427309c82c60b98c663e2928204b8bda17392224b597c267b97c50b9d82660189b65f842c75f998966bf81a60af42c308688510a8cefe09dcc66007421b08688263e6801264499360048f9a661998a3d38bfe6608ece0698be265f997231a93a5086c826004984261197ee3d397ca60f8ece0698be260e80d34af982d032c0ca034821a1ed8851086c0d200482765f297165e597c65f997e2105889e30c834e5f7821a0c1824909dc0d20a88276105831a2328c320cf838e0b882c660997ba6248f92227a1724bda1460b042c706e8c663e282c660897b622782e50c1cede053812d0b9d11e5dd986a29898790b1cc663bd82c600742e3626982a62582cb04482c74b98a6a0b0c9de0afd28204b42a3004980e61097a2611889e09a983d034c01203482360a887b664442a31ed823600498f2662998200482366618c663bd801e4b592e61028a6a3af89de65e997e2bfa175034c0d208d9715034c0d208d82775ce973e5c497363198ef600792d64b9840a29a8ebe277972e04b8afe31a8bee4198c89034c01208d9721032c0ca034827611182a20af994a11182a20af992626d99650afd2da0b0994e0af99290b0c24a08295d10afc9b609a99690a8d9d6654990664b996e3198b5e0d195d63bd99d109dc0ca77780d109cca16600426b3bd8249086d7c630497e1034c01208680d264d995666289b664440d32429a7e2df8bfe30c8c8e299835230e83024a58b2a2c78e9a2bf8e9208380ce03480c61f38bce23384be3b0a2220b8421b004980e5f297ee26d9845032c826032420b31a8489032c012032820a66040cb08680ca09a41eb6f5801218681e9032c01a21883023808bfe0d580124a480ca07add267159d22008861207a426b0868227004983d086c35608692960068e020c08862032801286d9e1e089824a74681a66fd424b3198c35089c01286d9bfa0699d1d032cb3a20080c9082c01264d98f2661998a082991105ac0125ac963a5ad8c663bd81e9032cbfe88c8c6a85d82ca3128afe05a80ca25e421b00498425f297a25fb9846082cc663bd88aa07ae15649341df0c688fe3d89ea1065cbe226c41933868b0d063ca32251414719e87cd044cc661ff40271a1819e8b540130e78011008cc5a31880f5004c02200989e6004405b85a8a0206e86c9004c026)) (q (ReplayFast.packedGroup 6 0x8c82227bf84927d6406f01b961e167845901bc06e7ee82427b0406f36d83ca35684227ef9ebe7e18d0201b8142124807a0e284364f99a4e694864e16990e23cf8f8a46880e286e854232f92f613786b63b890d5108c9ca0909eae1248421116d5ca5ab961e5ad8e2e5a9898e2b0969e2ea8bc62f08bb6362800e7e6445708c82227d844431109f2608c9eb5110c2220909f9d095c48611da04506ac2568c040534cb96a618d91f601481a9010ccc23318042118443f004961d10ed6b203b9ce9109cdce5f24167033816508bc22e08e800100bc45e1168cc200b842510dcd0e1248fda0e2443310c8ac6410903e5c1404301084f110cd6b65ac90365ab40e70399749108cd0e10883890f1c3c63568da63588d8e43f910242d8ee237c442f14d9405108d0f64369e89104cbd62e8440f37b8469078c30207844030b3808d06fc40279d81be07296a5100d5a265e81c663c43f758881ca5b343f3669848267043c319b99610eed99625699c50edc0e655a43b361b83a70e599a90e7c17a06196d90e4c7521d384a50e3cf3e3e28f290dbc0123188c6673f433b7488d4266142c38059975022d4ca533801a38083023e688620229b9e0b09d0d0c9d1a2493998208d9c550c5cf8a65f8792660426b316a212485828237f92e20dc8c1e17340870d18c6632e88964bd80861c483ea1aa8371067c686136880e386819e0e9826a870857228381e6885431360e8ef260f430b004833a64d42fb32e88960be42e70049986655993667c82750a2c012661995665f99823139935053c0123679569034c012568817e65d40cb03480ca13f8012053828a094884a16282360e599110a2c0d2032830a0a284fe217885a0c4823604b82ae0c782e50c4c31e70c430b69e828b03284fe419885d053c0d20c780ca0aa814e0a2830a250831204b82da0eb83961ec892e24f9ff60db83160c99dc60f998b50dbc4fe10587620cf8c461089fde0f9851a0a985650c5c91e37143134a0814d0c2c28a05380d20aa831e03284fe216894208d9a7a0b9c2da332a0220e586ad0a2c14e0c480d1053c0d203282e60c284fe21282360c7801205380820c98381053c4fe2178bee179836e13f885e31c884a3e8831e3f5814e12e80520a28522859a2ca0c543830e599810dbc2a213f8236212430b13f884a00482360e599890b9c58a03442a30e582e5082c3e61c7416b10d9f0d034c16a03280d2082836e094420b0a8830a0e3838208286a604b8cde2ff90662a88f7e0e6963e591964e590818607f438f0e0820a1a9812e0ad906613f81ae0088cca0e686f27dd81863b9811a5b6430b0e4928204b82da33290660c242a30a882520a8836f4189e3e31ca15e04b82da0ad836e1d184fe3d681ae7bb436f4188f510a8c36e08283820a884fe0e38cca13f86ae0e799190a8c38208282a213f8cca0e386ae66a839f41986a606181ae7dd438f85f88590a8c20a04b82b63168f8a48882a20468b8a2f592d61028ffa218838e68c99910e3d0662c043832ff838d0dbd2824478cca0b6812e4199a320c297e25f797d25f387f60cbcfd2286430b0ada022069cefe6809891034c16a03280d2069421b004817a06196a1069c01260f97ca3cf821a89e84fe217416b03281a60c2832e05a435337b8a4d0cbc36e082839a0e0416b5f9830a05aa15e04b882a0cb416b62597e60c2989a3bd816a33286fa0b684b1069c0ca06997e664b80126fea17e0ec41a703281a60d4839e04b832e0ecde3e13f88590cbc2b6316989660a89de0d1915248582966268dfe61c8372260817a56141a70d483b60ec839e04b82b60698bfe85f99d22f6832e30782960e399ad069d73e62582366bf81a50edde3e1ae973d0ecd9d685f98990e7d2820d4c01261180d313f89e621740cb0328396034413b3e284ba04e8ede0c3c5d24b8426b1a1819e8b040d303280d23ec82ea21089e6004983e350839a55a40d303280d20d4826a032820a04b830e12a84d22c68bd609d92224b5840a1ed87066a8430f1ed812e0e6839e209830e5949bce6f79bd61608942213430f1de830d0e7c39a04b839e20986a61bc964e84082490e7cc5a0ad92223bf811a2f582764b5840a1c196728a89c6109ac0d209a83935f897de3198f8a3cf83921df812d0e4cc42384426b034826a12a978a3198f8a3bd8fc24b98a6a277812e310872509ac39a09a812e0e498922779202209840a45a98250e4c2b631692223bf811a2e298a2209982109acc4255f958209a88a220995650e3d066170435303280d20d497e60dbc6a60e696550d4c0ca03483520db820a0e0c7b604b86a65c09e12069436f0e680c90d4c0d2625989a5e4839a5618c4204b86fa45481eb209982905acc420e69585034c0d20049bf2350839a58e40d3004816205a830a03481ea74882df3508d1907ac8523e28c6600481620d08c860e681ea18482764b592e642f8a6a4a582de2cb82b62778b62425837228a9cf90b7c2de74541eb004861a5ab8f3e) (ReplayFast.packedGroup 6 0xb8e9a00090324148e7a3a38e9600d8162203807b06b821a77e9de608e8139003d03241790664148e7a3a38e963a6802e00d869615685320039eaa7a49e1677d9e6208a85aa10f400f4199032417905239e8e8e3a58e9a00b80361a5855614c800e85d814201c9b9a78180ca20b8912242831a2d68bfe010c3ae60f400f84e8bfa27e8bc62f08bb600380422d681bd010de0211e9dfd00dc68600d804101bcd8a3509971010c68619c80122178856058804201b807e85d8429010c1627a99e3678585261449df679887fa010a17679f9e4e16b80bd01bc06e09ba17601c9d2201e879a38087d901edd167399d266e6998222c839660f9bd61eb925e73e89166c24073362807101be13a2fe872a2f18bc22ed800e296807685a8d4201b407783e9b9901bd97a6628e2e63c40371cd885d00bc01201b8e9a3a58e8e4149066417903201e803615f80a686984ba27c802e05080760269a4e6929a526919a3a2f88c560e3409b10e80ee7389cee02e9ce501dc0768429a3a27289c6838407703b807100be1a627c80a615f84ba087867201f802e02f80767ee85aa16da0ba126a09901de1a615f80767f29fd27ec8d12063407786985aa16d85ba01d849a34d87fa823407782f807682d402f869848601c8d8a03c89ca271983e8248bfe2d987ae00b40737389cee7399cea014cc563bc8bda85b403701e806e41981623a68e963a38e7a414905e40c803619c8072099a17601f805202f80b616a85ba026a0ba83787fa12d40b77e29fca11d85127e680427e8409b19c80be09985aa16d809a02d40bf6e69ba26e79b9602ecc562f6838d02dca9282fa07e01d80d682d925e4968a0a8319d0e7428ef2741409b010809a8278076825409b028842e22d8cc60568d0901fda4a6839a523508e2e629a182690405312480520fb9f8601080d681085aa6e68d8a6e24053121849285d89ca0149f7e01080d67e09b8a7389cee7399cea16986c1014c9ca0878a922b891fe35ca17621580520dda18208d83be7439d0a741a1b622e40532158a922728486124a176087833a0148c2a2afa1367428ec674140730e28035014c9ca1f880b62a4814a01485ba6e2a13a6e4405301488b61fe88162049dce31240538099e8280f403701e806e41981623a68e963a38e7a414905e40c869602f80720149a4e01f9fba83b803637b9a3d01fd06640c905e4148e7a3a38e963a6806e01e8072014824e5724053058869602f807e014a0ee81983ee14485be82e407f7e29fca11d85127e685be7e8405308c8a9201496a6028809a26399f6050407340c905e419905239e8e8e3a58e9a01b816201e869615d8d5a05793e64f79a4e572822201c8d0e06c807e7ef8da61448dee7e785be7e580ba11291260f190fe7eb9fc643990b635183fe3ad81b501fc9ca68ea13a6908ad22039a3d00dd5ca4f885fa2829a4207098a64a580e627c8bfa27e80a22f18996215803601f81f9088d06640c905e4148e8e3a58e9a01b807a05795ca088824e7e14223419903241790523a38e963a6806e01e869605781b308b95c9057c162124815e7e19f8e0938139057c4921a58162057a06a08b813b5ab96b25ad8d8a37b8f3e5a796a227c896e25587560bc40bf02f81b2088824208c95ca0f98139090dec21499fc9088e0ee1499f5904ec2322a496ae5ac96b658e96a6282898e5a881425a783b63178be20b3813906cdf8a8199f0281c8a9208c8a365a98a0a5a840bf15d8d5a09595ca06c844216f83ca34380be0889fbe1499ebd088c9ca0908d927ac926a02e8f6d02fd5ca693815e0889f5e7c58dee02f9a3e269929603943cb0f29f860909ead0f2c15e0889efd06cc1b214385127b1815e7d74257124848606c82560579f8216f9f7d095e04216f83ed06cc1b20579eae1459f8d06cdefe145a069057c2322a489ca5a9898e5a7407b3a6807a0578de609b415f01e867201b8e9a3a58e8e39e9052419905e40c83ca099a17610a8a5a1088256010c15e22d8042446815a06c4423058842283c851281d442b6939a4a6949a4684288e6315a155108c4c285d8a5a1249f9281b89ca0359b8a7389cee7399cea16886c1035e1662fe885610a80d50f2c07a0e2ce9a09b407b01b8e9a3a58e7a4149066417903201e857e029a1a612e89f20508de61159eca0909fc1050d5ca5ab96b25ad82f25a78f3e3e28bd63a0407b419806e1a581623a68e963a38e7a414905e40c807a050824e7f0414340c905e419905239e8e8e3a58e9a058869608b807b57296ae5ac96b629688e63cf85be4be90f201ea0f281d8512830407b1248d8a5d0a07a5a782f237b89f225b96a101bce9a3a58e8e39e9052419905e40c86621a1855a14c8556004806e01e84565ab96b25ad88e64bd83ea0504257830849281341435ac96b63e28c6617380e385d82f101edfce7f09eca7e4824212495c901bc4fe01b844257296ae5ac961e5ad80ca0958f3e3e2882e116967e16e834631d406f01b85aa683961e))) (q (q (ReplayFast.packedGroup 6 0x66540971588bb22c58c6e8608fae04981d60e181aa025821505cc3ae626415f625806e61c415b6038cba5fb414b0e699cd050d5a25ad88ae59740f35ab82f23be9639038d8262289739021c0865cd40d70809835028e0a21e0408762588a2608407f0e696a1009d982270983d000d0324179066414800200480267489d26032807e27099820d0839a1eb96ae0d38b2a09e88ae1c182f606e918501fdd22032807e02182e260f408773e983e3199d263e29d160e599820eb96ae2ca827a86081ba0799d0a6e680760da9ce60219c9620b823626e87d9021c346056407f60f8b1285d807331b9d267488f8a7458b2e2f7839666080720b29d26860823641ea1667429c5601d95f2739407321583ae06796ad009c0120009052419903201c802601f9d0203289c261180860918081021d05e414906674a90320508b1e0359ced01fc072414903201f89c2032407f028802601c801200090524199032032814a1868c6a0e4807e0d5882e05881ae85d8afe3a281a21fe881605c407f01f9032417906641480020048026028814a31a80ca0e48bee01c861a2ce885685d8b1e2bf8e920eb967e021965e0c687aa57284ae11f407f40c905e4199052000801200980a20528c6a032839201c861a3e28f3e60c956a85d8aca2bf8e8a3a4983628187ea5e880e220b816201f9e69038d36a4d98c6a2fb885660380865fb831a23d87aa38c8c7a0389749021cf8a22580861e18249038c8be17a847d028c0720049052419905e40c80ca27080e2009905e41980120db903241480ca73f8f3e01c800261080f2726882e00d82362ca827e09ea18241e9c5a47581ba7439b9e0bb80a228188aa38b84121b29cea2618bfa27b40f300d8b2a8609d0e0d18f9203c9c5a09e976606e9b9e056c89e29840f30d18f9232e80364bda1821899d0d009c0120009052419905e40c8b124a5802674a984603c81430ab826a0eb817609f96b5009c14201c905e41490664a58b12004800240c802685d814b3e28f3e3a18081009d29600980c9038c08202fc61a00d40275328b1200d929209f827a07680262ec819a215835a1b6873a0a640730049052419905e40c80e201c82be662407301c80be31a873e03240bf02680ca02f813b319831502fcd421eb839a0c288ae02d409b0b7998501cc072662809a611407302f80722fb8c6a04e9722051c3ae8ae9e7904ec396350814d01ccf8a0208b2e0398c56192972260c92d6032834226780722bf9835038c012414906641790324a580e204e809a662413b04e80e1050cb122068e6617e413b2c480e603ce17602040e734582ae00740e32c49722032a17601cd8466108f8a319808202e83122f6838e19288ae36092e65fb8a6a1ea8b525d2895627c8071035cef2286a1460a092b64b88b461929c5e08da245026c3a235096b5011cd420ce997265f99763e2804501fd01e0b4407b314828501bd82a6179792623832e87640470cb864900ccc5e03d401f2f68ef23158509000d052419905e40c800206e80120079d227498f8a00c807e66080ca0d087ae71588ae0fe82f6461403360f83820b2868e1a18362215401f00480023a68e963a39052419905e40c803201fa176011867a1a1855a00d801e01b404701fa176020885608da1b6011807a1a3825a00788ba611407b08da1b685d80823ae806f01e96b5011c0361a387d9007c0823158ef22f6801e0e392e629a8b5225589f229e80721e08aa500cc0120008e9a3a58e8e39e9052419905e40ca17600c868e0ce8d4266298a6098997e3cf8f8a3198bda29c811a01b829e0ab8f9e5c8403385d80e2084a1ca011898e2ba809a2ff8c8e30a8032074409b25d82d6035816219e855a15581422ab80720269ea67889eaa78d9e563698dce2a140d702080e674a984611380d5039d9fe020803679e8f8a3bc8c5619292e629a8b520e682c100dc0365ac40e385d85da1718662215885e05880e22ff8c8e30b8c3280a40e302080be79e8052611817a035c2ae09a40bf345984102dd6b202d82f102ed846610983a02dcf8a39d91a101fc9c2214885e08d8145003c00e0e140332ad8a6e1ce8031003cbb23234003419905e000868e19e8012215800e5ab807e38080a70e6998101fc0425ab400f000867a419905e21787c6003402f0e69985003c00219e906641790324148e9a1a3866a0048856003802e85da192020886200d8ef2092807b0eb984500dc3ae610402f0eb814d003c43e5ac96b679e879a59788aa1b080e1000c01240c905e41990523a680026929a520039a3a2f89a4e3e28c66692a176691a10a0c385cd003d05e40c9052419800239e8e8e3a58e9a00b80365728bfa27e8bc62fe8b5a0e698a5000d03241790664148e7a3a38e963a6802e00d800e000807a785807e85d823a050407f0009eaa7858a9284e823a5a9407b419905e003866200b8e9a00090324148e7a3a38e9600d807e85d814201e8a0a01c9ce62b59d0901ec07a058407f419905e0038662) (ReplayFast.packedGroup 6 0x1680020608169005c00e01680f6005882a20f88420328136094817a0eb82a60d19815005c05a00583ae61c401701680f600b9036005402f0168052005c3ae61b400f016800200380160049a7a73e9d16029909a07881ba2c78afe7399d0a256855e2b996e1005c00e2ff80020048016179800200b9a7a747402f74a80020169d0205f909a2c78afe73b81fe74440170038bfe00085e60009a7a0048002003805a0108192011805a0038002004804206480fe067802e005839a1eb8141005c016270402f05f820600b800201681e204089c20559f55064c612032903602e9d1a73a820605f8bda2b692a66819d0d03fc042004800e03f804740d802e016800242681e22708afe06e80de01140ff016821e004882e058821a000800e06b804207380fe0e6819103fc3762c081022189f5603f8205073dcfe03d8f8a02d419f7239cfe03d8f9202d4193058805a000998607b816b37b9f767dc815b88186f5010c0022a8400f004800e01040bb2b7903673f400f004800e01680020eb9832611980e3e48c620d180ba40d984231c8d5660b9a7a6b1808260d8b2e25680d726791ca5b840bb00483ae003980e0d1805a60c817e318821e00080ca0539a7a02080ba31c88461b7816206b982e2569f5602b82fe8a4889102ecb2e69e98463e4984202e864a218889e4b591ea5e8899e03541470d1899d003c012010800269e8012087814600d83ae053984640d800d051c00269e8082087805a31c883620c86de05881ae0b683ae60c97ca3d6982e3738efa2569eea4a19ee104ccf16114411b2628465045c012748410f0049d0d042c01266140bf3078fc9026dcea757903e755408b64a808a64b4097013800670c408f0009a79022d036046407369e812d019da7a020405b0008f51011dd1a73a9d0e2a69cfd00ccc5600c401b56e99c666599aa66e8bda0608079000c012250801a417807202f8066250801a011905e01c98422fa905274a8f3e40c800203780820ab805a73f808a7268036860823641e9d0e7169b9e38b82ee22a832a2768b75022c3463e480368609d0e18992f632e940a71697666e7405b250801a011807201990524179d2a3cf903253294ce0008c6e0228356023a182859809641e92927439cea21888026e78bb22bc898a38b8059023c01a417894201c8035022c856067803501cc9420068046414905e74a8f3e40c80ca532800201981d64a59cfe01c8f9a380823620b8afa6e780c613d9c5a05885ee0e796b2022862e0429a4e1a59e9a05a40734a59cfe74680ca72683461eb9d2a7268f920c08bfe7168cba4bd86267438afe3238b5a30c82021334067250801a011905e40c8099011d05e748401b011894240c807241480ca0068066003808e40c89420118072414801a01992ae003cc660208bda3bc810e007838e09282760ab8d8221892e629a800e2d49832255895a60b8b1e2fe89ea2f1a11d043cef2611878285182364ad8b46717400f2c48c6e0208ef20d5824a218800d019c04601c801a40c90520328fb2250800221580664ab808f85d808e000406789180ca3198fb20208b2e2f6864a4b592e61028a6a1e0984660380ba3cf838e05688e60d1940a2188d8238997a25d987aa1b9866204c98360648271006d03241480ca0dd894200092960758016006823620b8862058806674780f603fcf8a04540674a58ef20929d021039c5d005c0ca1eb80ca89180b67249d1e71482fa1a683327479c927148cba4be90f253094ba0c08bfe3b587c669192527388b1e04380fe2d6806607c890a00540b719292e243c87ae86d974101ccc660118fb22508002037903241480ca7498f8a02d983e0eb96ae860861a74280720209cfa2cb8bde0ab813a0d18366725882e08d907a0589c566e68dee0bb8f4e22a8a8e0ca413b0ab8b2e3e28c6626790b248092d60dc860e28e92f102dc9424149d263e2903203280460dd800207592967459cfa02d801a20b88620588117073832502dd2960c08bfe0328c6672583461eb9c962cb9cfa7498f8a3209c562258cba4bd83ea18990924bc9d0a28b8a1e2bfa18207d8b5a25782022429f49011d0320119052032404741481e63ec894240c80460c7813a66280e60208bee31a8145011c0b60798fb2250800240c813a5c8998a0459bd6076804504ec0b625088ea07940b72508fb2079800240c80b60c7839666280e60208bee85d9292023cb1e1ce808d02dc0b625087ae05340b7250903202d972266281d604e41430a288d20b940b70798fb22509032053839a5ad814202d88d209241e740c905203289420e0800225081e608887ae60f42230e0905240c8b2a60f99827159d262ff81166f581da0d088ae0bd87063d38f8a7399cfa3239d164bd8bd630a8b2e189928a742898623640a33bc80a1085c39660f41fb0e69975079c94235241db6f5811610041d731a873d074c01252a41c3004997d06dc01259f41b300495a106ac01265c419b004969d063d79237d9aed049c396)) (q (ReplayFast.packedGroup 6 0x10483228bf408b3108b3d005c06e0268c4204b82ae6f9920e43e895a0b68cca2f6805a008801e0008826005813606180523068342292887a0229ff21479c7502ecc420e587462db9995029d0363cf8c4204b8b2e01680220008152208883a04d8186029982661683463e48b2a1d1895a3268c2a30c8baa02e80e2035987e1068ab65ee8e2605b98ad035cace26791ca84f40bb2ca8c9a2eca1820cd838661f8d7e5ee40a706182ae029895a0149be630683420d1920e65a90fa8608a422b39cc1029c2ae2cb9ca60d18f920e59aaa66590b2860899e75040a340d805a000986e0289cb620880160e940a31d18c320549d363cf8c82310812e2f68b2e0e599aa86083361059d6a6eb9c6e2629226433409b00380021c6800e0269706319805a5b7801e01b80023bc9a325b28a1a256920e43e80a22ff909a3df8aca5bb8a0607f829288e8a3e0618d823898dde1788135028d7065b796ca286921637f895a3bc8bda2d295860ab80a233296560b6a00e71d893e00a913e7fc95de123a019028c82220e969a0358135026c00e000871a003801e40d8f3e01b9a325b1809a5948b4a23e802a36295d9026c05a68c96c65b6882220e969604d834601487c2560406f0078012003805a00080ba10c8b2a37e913a020806e74a98461e08396480998a295a182054861e7449cee3268c321578bb24ae406f0048002007800e10c8dfa2ca913a020805a0db80ba40d98420ab815202682066f99202028816201b9c9a20b8396044998501bcb2e00483463e48396267806e66140a30ab9be648390fa00481860148c1a0d08a426618ace01be182743401f032801e00386462118fb20ba883231c883e004805a00096a206d8346355819a13282f20148a6655a405325680b5007c0ca0168002029801e014882220e8152310812e040811e1f0806e0638dee028411f310812e05480ca72e8df61f0815d040cc4204b815203282ea7579d86736895a0d180b61f0989902dc2ae097860d014c01e02980ca004805a0008ade74a808e747805237e9845014c0120288df637b8bbe727401f029801e310812e014805a029801e00080ca20e88221f082ea310812e0548f3e2ca874630a8c3202d818626a810261698262568cf604797ba2b3841a61f41030ab81266f98396485996a37f80d70d19aa902dc3b272d833633d9bad007c0a60168002035801e37e8002019401f3e2836e032801200785ce0ab92e629a80b6004983228680e7054982d035c01200080d669e9d19035c0a601680020049cfe0048dfa61082ae039a18205483360439cea1389b9d029c0ca003805a00080a6208883a03597065a6960e5b7a1da4b98a6a69e9a3204b8a1a5b240d700380021c6805203280a61f0800e03280a620e82ea016839e06b800256082ae1ce9eed029c01200380025ad871a00480525ac40335b5957e59396fe1bc82f23148f8a6bc402f803925e305827d005da7a1f9400f0009a7a055802e005800e02988260c181420408bfe04b8b2e016803205a839a23c83f23df80d666d416b0038446040415768c800d029c156032814205f800e04080022ff8c9a2b2812e00b8fb2005885a04da17e37b9a320e680a6649415700387c2040414b2679d3d050c00e00081022998c32005805a0e6889a6694103003812e016802e00c8fb20058142040817e05288260eb98225f781a60d182b60dc90ba68c82822499855052c10205f8fb233282da04b821e06b83ae5f781a60ad9ee9050c00e04b805a00b8032005882220e83060409a322208dee08781ae05f8b2e0eb982261583462b6895a035987a2bf9f528a49f5d040c3ae61a40a766489e2293402f005800e00b9e3e111814900bc00e005812e01680020f7882a2108c720ba86de09482b60eb982261a98560d1825e6f9401700380020058bfe04b8c9a00b80a60329036050844605f8afe04081fe0e699bd050c002016839a39b99ad040da320e6999900bc0a60038016000812e00b8bfe3269e3e39b80ff05f8aca2f69a322bf839a03bc6ae0ee92a666e40a700387c2005402f0008a6630c9e3e016889a0e699a9005c00e087805a000801600b8fb220a883e2108c721858dc60b681ae0ba812e1b78bd22b282520608c5201089de0a9920e306834643e8aba29040430948efa0ac9c767ba893e0f88fde7b4402f005800e087805a008808205f802e01090363bc83ae02997e633282da12582a67ba834607a81ad029c3ae3bc9036003882220e813637b99e23e38fca4b98a6a2869a326174043005817e00380420eb804702097e270c82a60cf83421059739010c172003883a016821e06b88220208b2e005817e00883ae6098f920d19a326168ada25680d661f8afe3c380ee08f868a5d7402f0058082003821e01680ca208883a06b804205c8ef200b818d010c05a087800e032883a06b801605f80820088042016821e00380ca20e81ae20880020eb982624b9f4e22587a660140433e28ef23f092e629a8a1a134802f) (ReplayFast.packedGroup 6 0xe8ba62eb8056017914e3729e51012c0021b78c2e2c7800e248803e259a26239488568ba86623d78f56012841d035cad27af40cf0bb8f4601840c7003892200080fa07889c2031820e1f1812900ecf9631c8c922eb914e8a28e4238e86d600e40cb2fb8f1e04c40c3003892200f80020778c9e38883ce89c83d635d80ce059870e3e9912e101867a2d540bb13e91c902ccf8e02c40b761384d26048a061318bf502cc34642540af0e5983100ada7a00a4077004839a644406f004819a0eb982d01ac01200bc1fa5a8402b0bc839a070401f0eb96a1005da7a03d400f0168002005801e0038152310812e0088b2e00a802e31c883e20a8842371945203281362b2825206182b601a895a6f9920e48590fa37fa13e02c9aa901add5a74f9ca23208a060d18f922898c21010c1860d4402f00a801e0038c4204b8002054801601686a62ca869201a8cca0b6804262498565f7895a0ad8efe00b4043007800e1a98c4201a82da33280420008b2a3268bb21a4802a04b8b2e016802205480160ab806e25680a26f99202483921643e8dfe01d808604d882602c830602b8c827728efe70d40b30d188f28609cbd02bc0220dc909605d8a2209f8c1680240870618dee4879aa901ddd96860855101bcc4204b8b2e7559d5a7008f8a48e83964809992860859674f8146728406b010801e00380022ca8c9a2ea874630a86a600a8c4204b8b2e01680220548016208883a04d818601a989662498226158f8a0d1895a035987a860841a2ad85025cd80865ed8e2606e98ae45d871202c92f62e7837d01ac1860ab806a25680526f98c1a0d1920e73490fa37b8a4901ac2ae2cb9d567569ca23e283460e59aaa66490b28608149010c01e003874630a86a600a8c4204b8b2e0168022000815200580ca208883a01098966249822615978a3e283462568186035987a860841a021927a5ed40431d18c321a98c4204b82ae0109be6480840a01a84aa6b983da86084166d3834632e813a6b2406b0ab9be60a092e20148c1e0d19e6a73440437559b1a728a1da0618346201402b00386460168016760801e0038c4204b800275f8f8a00a86a62ca874661a8c9a30c8bb20109c1248e839648099a6102a18243084161659d666ea9c6a72c8f4e4334043310812e00081520169d322f58c822cb882220e9cb204d8396669a18243084167599baa71a898a3d382ee00cc7663c9402b0168016760801e0038002032882220e9cb26c983461a98b2a1d1986a3268c320e58bb266990c21059baa27d9c69003c00e000871a016801600396d6007800200a8c7220f882a2109e3e1b780ca5a4813655f808a5b0402b005800e5c096fe3e28b2e320805a5b58c62007800200a9a325b08bd600c957e2998bfe30c8f7e5b98a06262836a3fb889a56d87b60d096720bd90a900cd6d65b0895a5bf8f8a2d28c62004831e0ab860e0a092e20108cca1bc80320b68fca04da00e37a868202b913e25d9ff27f6a01a01a828d010c82220e969204d834602d402b005800e2d2805a5b5801e00080ca20e960606b8ee637b9f7268c96c28a48d79007c016004800e5ab80020079d162ca9139007c012005800200396ae37e983e00580120169cfa00396ae00082ae0e5998286081527429ce65bd833601d40170058c7201b8746005806e78f883e0009a7a0b6812e007884204d82521858bd220a800e01681ae00a81860a580420d1956500ac05a005806e210801e04d82520009a7a04b82b63be89de4859106082800e00a95cd01bc016191806d029cb4a00482ae10940a32b3895a2d296f68028e2644fa2923a7409b004982e0e581a901bc016007801200380025ad871a3cf8c720008a6601680125a88d56066895a2d28be23188fb255a82ae183920e471806e03c963a0309c76362809a23896a5026c95a2b38a065bda2fe4a985f20868d2901bc83221180a206d4017000809a37e8016016806e0268c42008812e000815200780a63bc80ba0388a1a25682824b881022ca86920448cca12582da00b4113208883a67881363e38789040c06e0268c4204b80a60168002054801600780ba00880e228682824b8895a3bc82ae040813620e867e33282da803925e305944d040cdee02f8051038cc4204b8b2e054985e2ca87820e58c9a480999a2eca1821659d4672a8f8e05140bb310812e2cb9d3a61c87820e5874648099ae30ca1821059d6e71c8c7e04640a7005805a01b809a310802204b8002054801e7619d5e626895a0ab860e480920e29590fa0298cca70e82da3be839680399d624f8c1686085ca76740a7208883a73680a304d808b0d18051005c09a0008dfa007903601b809a310812e000815201680a20298cca0b680165f8a1de011985a0ad81762ca8692256827e305a00d005c01e01b809a0288c4204b82ae000815240d80a602e9be6480840a3cf8bda2ca87461a48c9a30a8c322ea801602280e2040841a2ad8e260e5996a4349901040c39666e40e36f9920e471895a)))) (q (q (ReplayFast.packedGroup 6 0x6b82a639a807637b8a7501dc12e03f9651011c342061892200f812e0a9839601197d607f839a5f38152557403f8798e3a8758bba013896613f8079006c02e000800e00984fe015818600c885a8798e264608922006992666d9a7a04b8aa20ad96f666440330038026013802e25984fe016800220a9e3e371864609484ee69e812239a81ae04b82da70982b61419ed5006c056061800e00b918200984fe248805a000885a87588c68798bae2ee801a00c9a7a8aa812e33286ae2a8909a06b8bda2b28e6a03b8dee7db403338e8186013896646084fe248803e4d4810600c812e44e8c6a310837a36880da34e8e7e01d403368c8031006ce3a013896613f831e023831e061918213f8b4a00682ae33286ae0b6815206b9ee9015c00e016805602e83960e680e102ec00e009804e00b89660018922016800202e9e3e37186463559a7a0488aca04b8e2602f839661840bb0038026013802e259800613f89220168002216a1d68798f36389839602e9a7a8aa812e2a8909a2b280be0e696cd02fc34202f82a6032c39a59040bf0d0817a791962268596b902ec3420138966001892261897d25ea97f607288a60bd837e4328196851984a0e689de0548da20bc408f04b807b44e8c6a310837a36880da39f8e6a01dc35e0684057003802e5fa800e00b9182009805a64699a6013896663d892266784fe00099aa3bd80565ca9a7a8aa8cca06b95aa0848fce0719ecd015c00e00b8002009804e0018072010c31e2d29c3100bc002016800e00984fe217884a004804200b80928aa821500bc002016800e00984fe212885e00288ee31c84d600b81860108342355804e24880120e580520a992de2ffa2aa06b873206f82122ce874a0f48fde7ab9ec61448b7a7ad405300480765f2a2aa58e40430028c721358d562488012644997a660997264d8c7e0108ca65c840433d1831e0aa82ee69e878e020402f35589220049bea73c9c4a6e39cde65d82f607288a60d09cfa0df8f462f890ca4b1a1465a889de2ca913a03d402701e83420148042009808e04b8b2e20f882200b8186318800e248800268c80562ffa2aa3268aca02d8dee02e839a5b940bb0d08c620e68a463e3969102dc39a5bf4057608987a6248056615407b0108026023812e2cb883e208800e460802e0618c62248996623c99ce68c99b666480573e38dee2b38a45014c3960108026023812e208800e460802e23c9a320149991010c026023812e20f882200b800e016800268c801a01587c20d08c862cb918206184fe24880421d18b2a30b8c9a00189662eb90224068862389807a02d81fe286981a24c97ad02dcc6202d97a501ed85a61fa2d20ae97b9010c1860ea8ef201e95766138ada010407b07f989d015c12e006918206189221f080335cb973a07f9725006c3964608c6224882ae00687462ca8c2e3268bae4068e2600c8dee3bc8782485828237f92e202f9aa900cd9ba5bd9995006cb4a0c7818600683ae56b81fe569402700b818613f800e2488012016800200c80562158f9635580ca7399c967459d0a2f5807a0d180de0148026089a2aa024405700c800e01582268aa8936027c03a024c01234b40570038032000809e0e5803b004998100cc4fe003805a00080562158f9635580ca00c8b720204033000805a13f8056215800e00c802e024837600e40930618c620048ca635589225c8983660b864625a895a55a97a276f81c602e405700c802e0038012000883201580924b7a2aa1328731024c02e00c8832015800e000809e022da7a070405700388ee000818613f8922004805a2d280560dd808637b8ef2022a2aa06b821206f9ec60569ecd022c01260d839a07f80e655a408700498420e6a2aa5ac405723b84fe2488056027997a5c881fe8aa81aa06b81b208481be2c780d5015c10a24d984100cc02e13f8012003805a000831e00c88563e58d56032864602083ae59f808a5a740330c7802e003805a000883269e80820e58c620048b4a0ab80321e0920e4858aa202790fa37f82c20214033027810900bc00e016802e4608032015839602480e361aa2aa5b5409300b803200391820e6805701699a500cc02e023812e2cb8822024800e248805a0008bda01580e232180ea03c8f8e03e87468aa815230b98626128006259898a5fd97aa3d182f600c40fb1f0957103cd8168aa968503ac09200b8822023812e015839a038c02e003918201687c25ca4057003918231984fe01680023bc87820ab839648582826578dfe4b883ae0d18f8e0dc95aa3f281762ca8692377818a0158eb100bc0923ec84fe004800e0168002215802e038983100bc0128aa893600b40e300483960279975024c092016883e003918266a80e20e5986d038d18266aa2aa0e696d9024c00e004805a0749cfe0248f1a3c485de0484093016800e248803e0748f9631c80023f985b238387222c9405f3d182f6018401b5ce95ba66599ce03a8019015c27e02481a100ecc723e5813e2488c92) (ReplayFast.packedGroup 5 0x9c01265e80d206c9dbe2a882c1005c00e00089362dc8851002c0020198016004801e003892201680022d280a60b68026002839660d814e2a88b2a0288099002c002016800e007801200580262d282da029892265e97220a88b2a0028d5602881a9002c00e00088520028041009c04e32787d1005c01201698320008016007805a004800e01380020e599763278041007c01a007883a003918200998de0e696068aa87c9009c01e0008072006801e20e8822003918201680261f082ea3bc81361348a1a0a092e245887dd009d18263483965dfa2aa349401f01680120068162211836e20b800e24880020079cfa0459d0a7258c7e281802600e80922caa2aa44e983e00b8081009c012016801e73e800e2489d0a2818c7e006816220b9c9621181160db8002009983e019802f0048b2e0ab80b24809be62a89ce5007c05a004801a058884620b800e000801e00ba2aa00d9a7a1cc4037003801e004801a0588846000805a20b802e0c78036021a2aa0db892200f80460e696a5011cb2e0048a060e6967e5a7834a4808a1900fc00e007801200681622118002016882e00b831e0218ef22d2a2aa2ff83762488b1e1b7804a30b81be08487ae8ba86e22418bc23d59faa3c88d9687a4037003a2aa004805a01f402f0db89220049a7a0208b2e00b839661098366038a060d2803500bc01202b401f01680120068162211800e2488002007802e8aa8026042997a034808a07f8aa206a4027003a2aa000802500bc002019801e01680120068162211836e20b800e24880022cb802e61098366038c7e28180b200dd2022868aa260b402f2cb801e01680120068162211836e20b800e248802e042997a655878231f8a0600cc0b2480402f0ab8bda004801a05888460038922000802e2ca861e2e485fe1a1815230b8bae4068e2600c8782485908e00d82ee2bd832a36080de3ac856e09f403771396f67114033004810e5bd9ce900bc0120068162211800e248800203083ae00d8aa25a9965e3bc80ce01b401f004800e016800265d801e60ca2aa009d09a2c780c5007c05a004801a058884673f800e000802603d861a0074027004892273c8c7e2cb87824808aa22e49cde0469c49006c02e00984fe003805a00080560618032216a1e6006804600f9a7a8aa8cca42681ae02d8e6a37b9f6e0e686f100fc8c60138966001803e04b8cca0b6839662497b65f798022299129011c342879818646084fe0119a7a8aa812e332909a)) (q (ReplayFast.packedGroup 4 0x4b8aa22cb80060058c8600980b600a8efe0e696065b996c22098a061c280325a4402b0e6964d009c39a5b540170848cca56d86ae00583f226f80aa7ed40070008012002909a2a89a7a04b800e8aa801e0138966001801a0b19182248805a009802a00b839a00d95fe59a88262a7968900dc9de85192b64808a560e68efa2f680360bd8f462a78f060188136209968100dd6168a3966100bc12e01d8ef20e6964658c805e58f402b0d080ca27792020e690c658896660fd88a68b8402700280020049a7a04b8bda4268aca2a8800e8aa801e013800600682c64608922016887a009802a00b958e56688262a7959d00bc00a000801269e812e016800e248801e460a2aa2a8909a2b28bda00682c621e802600a89de48390fa0ad802205f80fe0a9826a306834604d8a4220983c100ad59664786663544027002800269e812e003801e0138006460801a01698d2646993e2098a9e657401764982b60848cca56d86ae26f9f79004c00e007800a0009a7a025400b003801e0028016004a2aa0274013007800a005800e8aa800200a801e0028016003a2aa0c78922004805a0008b4a316806a01489de480920e29590fa009839a2a88ca65a9969e214855e23b81bd) (ReplayFast.packedGroup 1 0xe0168002248801a007804e00291820b189660049a7a8aa8022))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z673:=zu 13 0 [12,15,5] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2967:=zl 57 0 [56,59,61,49,41] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  intro h14 h16 h78 h92 h94 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34011 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zl 62 0 [63,58,54,46,30] (by decide)),(zp false [9,30,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z908,(zp true [21,31] [32] 0 1 (by decide)),Z908,Z908⟩,⟨(R u94 Z1496 94),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z178,(zb 18 2 (by decide)),Z178,Z178⟩,⟨Z1096,(zp true [37,61] [32] 0 1 (by decide)),Z1096,Z1096⟩,⟨Z1618,(zp true [14,22,61] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.2.1.2.2.2,(zp true [31,37,62] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z346,(zb 41 0 (by decide)),Z346,Z346⟩,⟨Z1192,(zp true [7,21,41] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1890,(zp true [19,21,61] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u120 Z2762 120),(zp false [3,6,18] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 62 4 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1307,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),Z1307,Z1307⟩,⟨(R u112 Z2084 112),(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2966,(zp false [5,17,51] [] 0 0 (by decide)),Z2966,Z2966⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.1,(zu 63 0 [61,59,31] (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z957,(zp true [22,61] [32] 0 1 (by decide)),Z957,Z957⟩,⟨(R u94 Z1560 94),(zp true [11,31,61] [] 0 0 (by decide)),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨bk109.1.2.1.1.2,(zp true [26,28,62] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 24 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1127,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),Z1127,Z1127⟩,⟨(R u94 (R u92 Z1664 92) 94),(zp true [14,26,38] [] 0 0 (by decide)),(R u94 (R u92 Z1664 92) 94),(R u94 (R u92 Z1664 92) 94)⟩,⟨bk113.1.2.2.1.2.2,(zp true [35,38,61] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z366,(zb 44 4 (by decide)),Z366,Z366⟩,⟨Z1213,(zp true [7,25,37] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z1965,(zp true [19,31,38] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u120 Z2818 120),(zp false [3,18,23] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u92 Z1347 92),(zp true [11,19,21] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [21,41,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.1.2.2,(zp false [5,23,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 3 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z996,(zp true [28,31] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1580,(zp true [11,38,62] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [26,41,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z263,(zb 30 1 (by decide)),Z263,Z263⟩,⟨Z1151,(zp true [7,11,61] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1782,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1782,Z1782⟩,⟨Z2628,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z2628,Z2628⟩⟩,⟨⟨Z406,(zb 53 5 (by decide)),Z406,Z406⟩,⟨(R u120 Z1242 120),(zp true [7,28,35] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1994,(zp true [21,22,28] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨(R u120 Z2877 120),(zp false [3,30,54] [] 0 0 (by decide)),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (zp true [11,59] [16] 0 0 (by decide)) u124 124),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u92 Z1389 92),(zp true [11,21,38] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.1.2.2.2.2.1,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R Z3078 u28 28),(zp false [6,17,20] [] 0 0 (by decide)),(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 13 5 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1042,(zp true [31,41] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1601,(zp true [14,21,26] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.1.1.2.1,(zp true [28,38,61] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z309,(zb 35 2 (by decide)),Z309,Z309⟩,⟨Z1176,(zp true [7,19,21] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1850,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1850,Z1850⟩,⟨bk113.2.2.1.1.1,(zp false [9,39] [40] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z489,(zb 59 3 (by decide)),Z489,Z489⟩,⟨Z1278,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z1278,Z1278⟩,⟨(R Z2047 u111 111),(zp true [21,25,62] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk113.2.2.2.1.2.2,(zp false [5,6,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u92 Z1451 92),(zp true [11,25,26] [] 0 0 (by decide)),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk107.1.2.1.2.2.2,(zp true [25,26,37] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3181 u30 30),(zp false [6,39,54] [] 0 0 (by decide)),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 62 1 [63,58,30] (by decide)),(zp false [9,33,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z925,(zp true [21,38] [32] 0 1 (by decide)),Z925,Z925⟩,⟨(R u94 Z1500 94),(zp true [11,28,35] [] 0 0 (by decide)),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨bk45.1.2.1.2.2.2,(R (zp true [25,37,59] [] 0 0 (by decide)) u124 124),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z184,(zb 20 1 (by decide)),Z184,Z184⟩,⟨Z1102,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z1102,Z1102⟩,⟨Z1622,(zp true [14,25,31] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨bk49.1.2.2.2.1,(zp true [31,38,62] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z350,(zb 41 4 (by decide)),Z350,Z350⟩,⟨Z1197,(zp true [7,22,25] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2773 120),(zp false [3,6,39] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,11] [32] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1327,(zp true [11,14,22] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R u120 (R u112 Z2089 112) 120),(zp true [21,35,38] [] 0 0 (by decide)),(R u120 (R u112 Z2089 112) 120),(R u120 (R u112 Z2089 112) 120)⟩,⟨Z2979,(zp false [5,18,33] [] 0 0 (by decide)),Z2979,Z2979⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R u120 (R u112 (zu 63 1 [62,55,47] (by decide)) 112) 120),(zp false [17,23,30] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z962,(zp true [25,41] [32] 0 0 (by decide)),Z962,Z962⟩,⟨(R u94 (R Z1568 u78 78) 94),(zp true [11,35,41] [] 0 0 (by decide)),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨bk45.2.1.2.2.1,(zp true [26,31,41] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 25 4 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1131,(zp true [7,11,19] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [14,26,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2574,(zp true [35,41,62] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z376,(zb 48 0 (by decide)),Z376,Z376⟩,⟨(R Z1225 u56 56),(zp true [7,25,61] [] 0 0 (by decide)),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1975,(zp true [19,31,62] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R u120 Z2822 120),(zp false [3,18,54] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,14] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u94 Z1351 94),(zp true [11,19,37] [] 0 0 (by decide)),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2176,(zp true [21,61,62] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk43.2.2.1.2.2.1,(zp false [5,33,39] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 5 4 (by decide)),(zp false [18,33,39] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1005,(zp true [28,41] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1584,(R (zp true [11,59,61] [] 0 0 (by decide)) u124 124),Z1584,Z1584⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(zp true [28,31,41] [] 0 0 (by decide)),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z277,(zb 31 0 (by decide)),Z277,Z277⟩,⟨Z1155,(zp true [7,14,22] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2651 u56 56),(zp true [38,41,62] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 3 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u120 Z1247 120),(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2006,(zp true [21,22,41] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u120 Z2883 120),(zp false [3,39,51] [] 0 0 (by decide)),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z776 u111 111),(zp true [11,61] [32] 0 1 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u92 Z1394 92),(zp true [11,21,62] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.1.2.2.1.2.1,(zp true [22,31,38] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [6,17,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 14 3 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1063,(zp true [31,62] [32] 0 1 (by decide)),Z1063,Z1063⟩,⟨Z1606,(zp true [14,21,37] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.1.1.1.2.1,(R (zp true [28,59,61] [] 0 0 (by decide)) u124 124),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z323,(zb 37 3 (by decide)),Z323,Z323⟩,⟨Z1180,(zp true [7,19,41] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1859,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1859,Z1859⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,23] [40] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z506 u78 78),(m.conC 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1283,(zp true [7,37,41] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨Z2053,(zp true [21,26,61] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨bk113.2.2.2.2.1.2,(zp false [5,9,17] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,62] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R u92 Z1462 92) u124 124),(zp true [11,25,37] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2242,(zp true [25,26,62] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u94 Z3193 94),(zp false [6,51,57] [] 0 0 (by decide)),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111),(zp false [9,57,63] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨Z931,(zp true [21,61] [32] 0 1 (by decide)),Z931,Z931⟩,⟨(R u94 Z1546 94),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u45 Z2312 45),(zp true [25,38,61] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z188,(zb 20 5 (by decide)),Z188,Z188⟩,⟨Z1111,(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),Z1111,Z1111⟩,⟨Z1634,(zp true [14,25,41] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨bk49.1.2.2.2.2.1,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z354,(zb 42 2 (by decide)),Z354,Z354⟩,⟨Z1201,(zp true [7,22,37] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1947,(R (zp true [19,25,59] [] 0 0 (by decide)) u124 124),Z1947,Z1947⟩,⟨Z2785,(zp false [3,9,51] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z570 16),(zp true [7,25] [32] 0 0 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u94 (R u92 Z1334 92) 94),(zp true [11,14,31] [] 0 0 (by decide)),(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,⟨(R u112 Z2093 112),(zp true [21,35,62] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R Z2993 u124 124),(zp false [5,20,30] [] 0 0 (by decide)),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R u112 (zu 63 1 [61,47,31] (by decide)) 112),(zp false [17,24,57] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z985,(zp true [26,28] [32] 0 1 (by decide)),Z985,Z985⟩,⟨Z1572,(zp true [11,37,38] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 26 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u94 Z1138 94),(zp true [7,11,26] [] 0 0 (by decide)),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1754,(zp true [14,28,41] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.2.1.1.1.2.1,(zp true [37,38,41] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z386,(zb 48 4 (by decide)),Z386,Z386⟩,⟨(R u120 Z1231 120),(zp true [7,26,35] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1986,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1986,Z1986⟩,⟨(R u120 Z2867 120),(zp false [3,20,51] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [11,28] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1371,(zp true [11,19,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2180,(zp true [22,25,41] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,39,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 11 0 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R u92 Z1020 92),(zp true [28,62] [32] 0 1 (by decide)),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1588,(zp true [14,19,25] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.1.1.2.1,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(m.conC 11 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1162,(zp true [7,14,31] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1833,(zp true [14,37,41] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2681,(R (zp true [41,59,61] [] 0 0 (by decide)) u124 124),Z2681,Z2681⟩⟩,⟨⟨Z469,(zb 56 1 (by decide)),Z469,Z469⟩,⟨Z1258,(zp true [7,31,37] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨Z2021,(zp true [21,25,26] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u120 Z2888 120),(zp false [3,39,63] [] 0 0 (by decide)),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u16 Z782 16),(zp true [14,26] [16] 1 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1412,(zp true [11,22,31] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R u43 Z2225 43),(zp true [22,31,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.1.2.2.2,(zp false [6,20,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z148,(zb 17 0 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),Z148⟩,⟨Z1068,(zp true [35,61] [32] 0 1 (by decide)),Z1068,Z1068⟩,⟨Z1610,(zp true [14,21,61] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.2.1.1,(zp true [31,35,41] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z333,(zb 38 1 (by decide)),Z333,Z333⟩,⟨Z1184,(zp true [7,21,22] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1870,(zp true [19,21,26] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2742,(zp false [39,63] [40] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨(R Z510 u78 78),(zb 61 2 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1292,(zp true [7,38,41] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R (R Z2074 u48 48) u56 56),(zp true [21,28,41] [] 0 0 (by decide)),(R (R Z2074 u48 48) u56 56),(R (R Z2074 u48 48) u56 56)⟩,⟨Z2947,(zp false [5,9,33] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨Z883,(zp true [19,31] [16] 1 0 (by decide)),Z883,Z883⟩,⟨Z1466,(zp true [11,25,61] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.1.2.2.2,(zp true [25,28,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u94 Z3204 94),(zp false [9,18,33] [] 0 0 (by decide)),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.sepC 63 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z936,(zp true [22,41] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R u94 Z1552 94),(zp true [11,31,37] [] 0 0 (by decide)),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨bk109.1.2.2.1.2,(R (zp true [25,59,61] [] 0 0 (by decide)) u124 124),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z192,(zb 23 2 (by decide)),Z192,Z192⟩,⟨(R u94 Z1123 94),(zp true [41,62] [32] 0 1 (by decide)),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u94 Z1653 94),(zp true [14,26,28] [] 0 0 (by decide)),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z360,(zb 44 0 (by decide)),Z360,Z360⟩,⟨Z1206,(zp true [7,25,26] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1955,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1955,Z1955⟩,⟨(R Z2809 u56 56),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [7,31] [32] 0 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u94 Z1338 94),(zp true [11,14,41] [] 0 0 (by decide)),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R Z2998 u124 124),(zp false [5,23,30] [] 0 0 (by decide)),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 0 1 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z990,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),Z990,Z990⟩,⟨Z1576,(zp true [11,37,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u112 bk109.2.2.1.1.2 112),(zp true [26,37,62] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 28 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1144,(zp true [7,11,37] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1778,(zp true [14,31,35] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.1.2.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z402,(zb 51 5 (by decide)),Z402,Z402⟩,⟨(R u120 Z1237 120),(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1990,(R (zp true [19,59,61] [] 0 0 (by decide)) u124 124),Z1990,Z1990⟩,⟨(R u120 Z2872 120),(zp false [3,23,51] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),(zp true [11,37] [32] 0 1 (by decide)),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R Z1384 u28 28),(zp true [11,21,28] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2202,(zp true [22,26,31] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R Z3074 u28 28),(zp false [5,53,63] [] 0 0 (by decide)),(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩⟩,⟨⟨⟨Z88,(zb 13 0 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z88⟩,⟨(R u92 Z1030 92),(zp true [31,38] [32] 0 1 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1592,(zp true [14,19,61] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.1.2.1.2.2,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R Z298 u78 78),(zb 33 4 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1166,(zp true [7,14,41] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1841,(zp true [14,38,41] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk49.2.2.1.2.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z475,(zb 59 0 (by decide)),Z475,Z475⟩,⟨Z1267,(zp true [7,31,61] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2041,(zp true [21,25,37] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u120 Z2892 120),(zp false [5,6,18] [] 0 0 (by decide)),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(zp true [14,35] [32] 0 1 (by decide)),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u92 Z1444 92),(zp true [11,22,41] [] 0 0 (by decide)),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk107.1.2.2.2.1.1,(zp true [22,37,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3158,(zp false [6,33,51] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z161,(zb 17 4 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z161⟩,⟨Z1091,(zp true [37,41] [32] 0 1 (by decide)),Z1091,Z1091⟩,⟨Z1614,(zp true [14,22,31] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.2.1.1.2.2,(zp true [31,37,38] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z340,(zb 38 5 (by decide)),Z340,Z340⟩,⟨Z1188,(zp true [7,21,31] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1886,(zp true [19,21,37] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2755 u56 56),(zp false [3,5,39] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(m.conC 6 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1302,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z1302,Z1302⟩,⟨(R u112 Z2080 112),(zp true [21,31,35] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2958,(zp false [5,17,20] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z904,(zp true [19,41] [16] 1 0 (by decide)),Z904,Z904⟩,⟨(R Z1491 u30 30),(zp true [11,26,35] [] 0 0 (by decide)),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3220,(zp false [9,23,57] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zl 62 0 [60,58,54,46,30] (by decide)),(zp false [9,30,63] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z920,(zp true [21,37] [16] 0 0 (by decide)),Z920,Z920⟩,⟨(R u94 Z1497 94),(zp true [11,26,61] [] 0 0 (by decide)),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨bk45.1.2.2.2.2.2,(zp true [25,35,61] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨Z179,(zb 18 3 (by decide)),Z179,Z179⟩,⟨Z1098,(zp true [37,62] [32] 0 1 (by decide)),Z1098,Z1098⟩,⟨Z1619,(zp true [14,22,62] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk49.1.2.2.1.1,(zp true [31,38,41] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z347,(zb 41 1 (by decide)),Z347,Z347⟩,⟨Z1193,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z1193,Z1193⟩,⟨bk45.1.1.2.2.1,(zp true [19,21,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2764 120),(zp false [3,6,20] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 62 5 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1315,(zp true [7,61,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u120 Z2085 120),(zp true [21,31,61] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2967,(zp false [5,17,53] [] 0 0 (by decide)),Z2967,Z2967⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(R u120 (zu 63 1 [62,61,55] (by decide)) 120),(zp false [17,20,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z958,(zp true [25,37] [32] 0 1 (by decide)),Z958,Z958⟩,⟨(R u94 Z1563 94),(zp true [11,31,62] [] 0 0 (by decide)),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨bk109.2.1.2.1.1,(zp true [26,31,35] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 24 3 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1128,(zp true [61,62] [16] 1 0 (by decide)),Z1128,Z1128⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,26,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.1,(zp true [35,38,62] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u16 Z367 16),(zb 44 5 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1222,(zp true [7,25,38] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z1967,(zp true [19,31,41] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u120 Z2819 120),(zp false [3,18,30] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(zp true [7,61] [16] 1 0 (by decide)),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u92 Z1348 92),(zp true [11,19,25] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [21,41,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.1.2.1,(zp false [5,23,63] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 0 4 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z999,(zp true [28,35] [32] 0 1 (by decide)),Z999,Z999⟩,⟨Z1581,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1581,Z1581⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [26,59,61] [] 0 0 (by decide)) u124 124),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨(R u14 Z267 14),(zb 30 2 (by decide)),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1152,(zp true [7,11,62] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1784,(zp true [14,31,61] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2636,(zp true [37,61,62] [] 0 0 (by decide)),Z2636,Z2636⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 54 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u120 Z1243 120),(zp true [7,28,37] [] 0 0 (by decide)),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1995,(zp true [21,22,35] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨(R u120 Z2879 120),(zp false [3,30,57] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (zp true [11,59] [32] 0 0 (by decide)) u124 124),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u92 Z1390 92),(zp true [11,21,41] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.1.2.2.2.2.2,(zp true [22,28,62] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3105,(zp false [6,17,39] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 14 0 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1044,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),Z1044,Z1044⟩,⟨Z1602,(zp true [14,21,28] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z310,(zb 35 3 (by decide)),Z310,Z310⟩,⟨Z1177,(zp true [7,19,25] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1853,(zp true [14,41,61] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.2.1.1,(zp false [9,57] [40] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z499,(zb 59 4 (by decide)),Z499,Z499⟩,⟨Z1279,(zp true [7,35,61] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨(R Z2048 u111 111),(zp true [21,26,31] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk113.2.2.2.2.1.1,(zp false [5,6,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u92 Z1453 92),(zp true [11,25,28] [] 0 0 (by decide)),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk107.1.2.1.2.2.1,(zp true [25,26,41] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3182 u30 30),(zp false [6,39,57] [] 0 0 (by decide)),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zu 62 1 [63,54,30] (by decide)),(zp false [9,39,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z928,(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),Z928,Z928⟩,⟨(R u94 Z1501 94),(zp true [11,28,37] [] 0 0 (by decide)),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨bk45.1.2.1.2.2.1,(zp true [25,37,61] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z185,(zb 20 2 (by decide)),Z185,Z185⟩,⟨Z1105,(zp true [38,61] [16] 1 0 (by decide)),Z1105,Z1105⟩,⟨Z1623,(zp true [14,25,35] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk49.1.2.2.1.2.2,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z351,(zb 41 5 (by decide)),Z351,Z351⟩,⟨Z1198,(zp true [7,22,26] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z1939,(zp true [19,25,28] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u120 Z2774 120),(zp false [3,6,51] [] 0 0 (by decide)),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,11] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1329 u28 28) u30 30),(zp true [11,14,25] [] 0 0 (by decide)),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u112 Z2090 112),(zp true [21,35,41] [] 0 0 (by decide)),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z2989,(zp false [5,18,39] [] 0 0 (by decide)),Z2989,Z2989⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R u120 (zu 63 1 [62,55,31] (by decide)) 120),(zp false [17,23,39] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z967,(R (zp true [25,59] [16] 1 0 (by decide)) u124 124),Z967,Z967⟩,⟨(R u94 (R Z1569 u78 78) 94),(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨bk45.2.1.2.2.2.1,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 25 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u94 Z1132 94),(zp true [7,11,21] [] 0 0 (by decide)),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1731,(zp true [14,28,31] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2575,(R (zp true [35,59,61] [] 0 0 (by decide)) u124 124),Z2575,Z2575⟩⟩,⟨⟨Z380,(zb 48 1 (by decide)),Z380,Z380⟩,⟨(R Z1227 u56 56),(zp true [7,25,62] [] 0 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1976,(zp true [19,35,41] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R u120 Z2823 120),(zp false [3,20,23] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u94 Z1352 94),(zp true [11,19,41] [] 0 0 (by decide)),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2177,(zp true [22,25,28] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.2.1.1,(zp false [5,33,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 6 2 (by decide)),(zp false [18,33,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1008,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z1008,Z1008⟩,⟨Z1585,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1585,Z1585⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z285,(zb 31 1 (by decide)),Z285,Z285⟩,⟨Z1159,(zp true [7,14,25] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk107.1.1.2.2.1.1,(zp true [14,35,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2666 120),(R (zp true [38,59,61] [] 0 0 (by decide)) u124 124),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 54 5 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1248,(zp true [7,28,61] [] 0 0 (by decide)),Z1248,Z1248⟩,⟨Z2017,(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),Z2017,Z2017⟩,⟨(R u120 Z2884 120),(zp false [3,39,53] [] 0 0 (by decide)),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(zp true [11,62] [32] 0 1 (by decide)),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u92 Z1395 92),(zp true [11,22,25] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.1.2.2.1.1,(zp true [22,31,41] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk109.2.2.2.1.2.2,(zp false [6,18,39] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 14 4 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1064,(zp true [35,38] [32] 0 1 (by decide)),Z1064,Z1064⟩,⟨Z1607,(zp true [14,21,38] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.1.1.2.1.2.2,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z328,(zb 37 4 (by decide)),Z328,Z328⟩,⟨Z1181,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z1181,Z1181⟩,⟨Z1862,(zp true [14,61,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.2.2.1,(zp false [18,39] [40] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z507 u78 78),(zb 61 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1284,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z1284,Z1284⟩,⟨Z2056,(zp true [21,26,62] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨bk113.2.2.2.2.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,62] [32] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R u92 Z1463 92) u124 124),(zp true [11,25,38] [] 0 0 (by decide)),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨bk43.2.1.2.1.2.1,(zp true [25,28,41] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u94 Z3197 94),(zp false [6,57,63] [] 0 0 (by decide)),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111),(zp false [17,18,20] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z932,(zp true [22,31] [32] 0 1 (by decide)),Z932,Z932⟩,⟨(R u94 Z1547 94),(zp true [11,28,61] [] 0 0 (by decide)),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [25,41,59] [] 0 0 (by decide)) u124 124),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z189,(zb 21 5 (by decide)),Z189,Z189⟩,⟨Z1114,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z1114,Z1114⟩,⟨(R u16 Z1635 16),(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z356,(zb 42 3 (by decide)),Z356,Z356⟩,⟨Z1202,(zp true [7,22,41] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z1949,(zp true [19,25,62] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2787,(zp false [3,9,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z576 16),(zp true [7,26] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1335 92),(zp true [11,14,35] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u120 Z2094 120),(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R Z2994 u124 124),(zp false [5,20,39] [] 0 0 (by decide)),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 (R u112 (zu 63 1 [55,47,31] (by decide)) 112) 120),(zp false [17,39,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z986,(zp true [26,37] [32] 0 1 (by decide)),Z986,Z986⟩,⟨Z1573,(zp true [11,37,41] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u45 (R u14 Z2339 14) 45),(zp true [26,37,41] [] 0 0 (by decide)),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 26 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u94 Z1139 94),(zp true [7,11,28] [] 0 0 (by decide)),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1755,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1755,Z1755⟩,⟨bk113.2.1.2.1.2.1,(R (zp true [37,38,59] [] 0 0 (by decide)) u124 124),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z395,(zb 48 5 (by decide)),Z395,Z395⟩,⟨Z1233,(zp true [7,26,37] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨Z1987,(zp true [19,37,62] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨(R u120 Z2868 120),(zp false [3,20,54] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u16 (R u14 Z673 14) 16),(zp true [11,31] [16] 1 0 (by decide)),(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨(R Z1381 u28 28),(zp true [11,21,22] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2199,(R (zp true [22,25,59] [] 0 0 (by decide)) u124 124),Z2199,Z2199⟩,⟨(R Z3047 u124 124),(zp false [5,39,57] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 11 1 (by decide)),(zp false [18,57,63] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1022,(zp true [31,35] [32] 0 1 (by decide)),Z1022,Z1022⟩,⟨Z1589,(zp true [14,19,31] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.1.1.2.2.1,(zp true [28,35,61] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 33 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1163,(zp true [7,14,35] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1837,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1837,Z1837⟩,⟨bk49.2.2.1.1.2.2,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u14 Z470 14),(zb 57 0 (by decide)),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1260,(zp true [7,31,38] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨Z2022,(zp true [21,25,28] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u120 Z2889 120),(zp false [3,51,53] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u16 Z783 16),(zp true [14,26] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u92 Z1440 92),(zp true [11,22,35] [] 0 0 (by decide)),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk107.1.2.2.2.2.1,(zp true [22,37,41] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [6,23,30] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z158,(zb 17 1 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),Z158⟩,⟨Z1070,(zp true [35,62] [32] 0 1 (by decide)),Z1070,Z1070⟩,⟨Z1611,(zp true [14,21,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.1.1.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z334,(zb 38 2 (by decide)),Z334,Z334⟩,⟨Z1185,(zp true [7,21,25] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1877,(zp true [19,21,28] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2744,(zp false [3,5,6] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨(R Z511 u78 78),(zb 61 4 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1293,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),Z1293,Z1293⟩,⟨(R (R Z2075 u48 48) u56 56),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,⟨Z2950,(zp false [5,9,53] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨Z894,(zp true [19,31] [32] 0 0 (by decide)),Z894,Z894⟩,⟨Z1477,(zp true [11,25,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.1.2.2.1,(zp true [25,31,35] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3205,(zp false [9,20,23] [] 0 0 (by decide)),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zu 63 0 [62,61,59] (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z941,(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),Z941,Z941⟩,⟨(R u94 Z1554 94),(zp true [11,31,38] [] 0 0 (by decide)),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨bk109.1.2.2.1.1,(R (zp true [25,59,62] [] 0 0 (by decide)) u124 124),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z193,(zb 23 5 (by decide)),Z193,Z193⟩,⟨Z1124,(R (zp true [59,61] [16] 1 0 (by decide)) u124 124),Z1124,Z1124⟩,⟨(R u92 Z1656 92),(zp true [14,26,31] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨bk113.1.2.1.2.2.1,(zp true [35,37,61] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z361 16),(zb 44 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1207,(zp true [7,25,28] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z1959,(zp true [19,28,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R Z2810 u56 56),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u92 Z607 92),(zp true [7,35] [32] 0 1 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u94 (R u92 Z1344 92) 94),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp true [21,38,61] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2999,(zp false [5,23,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 1 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z992,(zp true [26,61] [16] 1 0 (by decide)),Z992,Z992⟩,⟨Z1577,(zp true [11,38,41] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.2.1.2.2.2.1,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨Z247,(zb 28 4 (by decide)),Z247,Z247⟩,⟨Z1148,(zp true [7,11,38] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1779,(zp true [14,31,37] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.1.1.2.2,(zp true [37,41,61] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z403 u80 80),(zb 53 0 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1239,(zp true [7,26,61] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z1991,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1991,Z1991⟩,⟨(R u120 Z2873 120),(zp false [3,24,39] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z724,(zp true [11,38] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R Z1385 u28 28),(zp true [11,21,31] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2203,(zp true [22,26,41] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R Z3075 u28 28),(zp false [5,57,63] [] 0 0 (by decide)),(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 13 1 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1031,(zp true [31,41] [16] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1593,(zp true [14,19,62] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk49.1.1.2.2.2.2,(zp true [28,37,61] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R Z299 u78 78),(zb 33 5 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1167,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z1167,Z1167⟩,⟨Z1843,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1843,Z1843⟩,⟨bk49.2.2.1.2.1,(zp false [5,9] [40] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u14 Z478 14),(zb 59 1 (by decide)),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1273,(zp true [7,31,62] [] 0 0 (by decide)),Z1273,Z1273⟩,⟨(R Z2043 u111 111),(zp true [21,25,41] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2893,(zp false [5,6,20] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(zp true [14,37] [32] 0 1 (by decide)),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u92 Z1445 92),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3169,(zp false [6,33,57] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z172,(zb 17 5 (by decide)),Z172,Z172⟩,⟨Z1093,(R (zp true [37,59] [16] 1 0 (by decide)) u124 124),Z1093,Z1093⟩,⟨Z1615,(zp true [14,22,37] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.2.1.1.2.1,(zp true [31,37,41] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z341,(zb 39 1 (by decide)),Z341,Z341⟩,⟨Z1189,(zp true [7,21,35] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1887,(zp true [19,21,38] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2756 u56 56),(zp false [3,5,51] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 62 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1304,(zp true [7,41,61] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨(R u120 Z2081 120),(zp true [21,31,37] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2959,(zp false [5,17,23] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨Z905,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),Z905,Z905⟩,⟨(R u94 Z1493 94),(zp true [11,26,37] [] 0 0 (by decide)),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨bk107.2.1.2.1.1,(zp true [25,31,61] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3232,(zp false [9,23,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 62 1 [63,60,58] (by decide)),(zp false [9,33,39] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z922,(zp true [21,37] [16] 1 0 (by decide)),Z922,Z922⟩,⟨(R u94 Z1498 94),(zp true [11,26,62] [] 0 0 (by decide)),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨bk45.2.1.1.1.1,(zp true [25,35,62] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z181,(zb 18 5 (by decide)),Z181,Z181⟩,⟨Z1099,(zp true [38,41] [32] 0 1 (by decide)),Z1099,Z1099⟩,⟨Z1620,(zp true [14,25,26] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z348,(zb 41 2 (by decide)),Z348,Z348⟩,⟨Z1194,(zp true [7,21,61] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨bk109.1.1.2.1.1,(zp true [19,22,25] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2769,(zp false [3,6,23] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,11] [16] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1316,(zp true [11,14,19] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨(R u112 Z2086 112),(zp true [21,31,62] [] 0 0 (by decide)),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2971,(zp false [5,17,63] [] 0 0 (by decide)),Z2971,Z2971⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(R u112 (zu 63 1 [62,61,47] (by decide)) 112),(zp false [17,20,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z959,(zp true [25,38] [32] 0 1 (by decide)),Z959,Z959⟩,⟨(R u94 (R Z1566 u78 78) 94),(zp true [11,35,37] [] 0 0 (by decide)),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R (R u109 Z2328 109) u111 111),(zp true [26,31,37] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 25 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u94 Z1129 94),(zp true [61,62] [32] 0 1 (by decide)),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.2.2.2,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z370 16),(m.conC 4 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1223 u56 56),(zp true [7,25,41] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1968,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1968,Z1968⟩,⟨(R u120 Z2820 120),(zp false [3,18,39] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,61] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1349 92),(zp true [11,19,31] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2155,(R (zp true [21,59,61] [] 0 0 (by decide)) u124 124),Z2155,Z2155⟩,⟨bk43.2.2.1.2.2.2,(zp false [5,30,39] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 5 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1001,(zp true [28,37] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1582,(zp true [11,41,61] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u112 (R Z2482 u111 111) 112),(zp true [26,61,62] [] 0 0 (by decide)),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z270,(zb 30 5 (by decide)),Z270,Z270⟩,⟨Z1153,(zp true [7,14,19] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨bk43.1.1.2.1.2.2,(zp true [14,31,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2648,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 54 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u120 Z1245 120),(zp true [7,28,38] [] 0 0 (by decide)),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1996,(zp true [21,22,37] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2880 120),(zp false [3,33,39] [] 0 0 (by decide)),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u92 Z1391 92),(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.2.1.1.1.1,(zp true [22,31,35] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [6,17,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 14 1 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1056,(zp true [31,61] [16] 1 0 (by decide)),Z1056,Z1056⟩,⟨Z1604,(zp true [14,21,31] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.1.2.2.2,(zp true [28,41,61] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z320,(zb 37 0 (by decide)),Z320,Z320⟩,⟨Z1178,(zp true [7,19,31] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1856,(zp true [14,41,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,57] [46] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z500,(zb 59 5 (by decide)),Z500,Z500⟩,⟨Z1280,(zp true [7,35,62] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨Z2049,(zp true [21,26,38] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,6,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,61] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u92 Z1456 92),(zp true [11,25,31] [] 0 0 (by decide)),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [25,26,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3183 u30 30),(zp false [6,51,53] [] 0 0 (by decide)),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111),(zp false [9,51,57] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨Z929,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),Z929,Z929⟩,⟨Z1503,(zp true [11,28,38] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.1.2.1.2.1,(zp true [25,37,62] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z186,(zb 20 3 (by decide)),Z186,Z186⟩,⟨Z1107,(zp true [38,61] [32] 0 1 (by decide)),Z1107,Z1107⟩,⟨Z1625,(zp true [14,25,37] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.2.2.1.2.1,(zp true [31,41,61] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z352,(zb 42 0 (by decide)),Z352,Z352⟩,⟨Z1199,(zp true [7,22,28] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z1943,(zp true [19,25,31] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u120 Z2776 120),(zp false [3,6,54] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,14] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R Z1330 u28 28) u30 30),(zp true [11,14,26] [] 0 0 (by decide)),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u120 Z2091 120),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2990,(zp false [5,18,54] [] 0 0 (by decide)),Z2990,Z2990⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R u112 (zu 63 1 [62,47,31] (by decide)) 112),(zp false [17,23,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z983,(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),Z983,Z983⟩,⟨(R u94 (R Z1570 u78 78) 94),(zp true [11,35,61] [] 0 0 (by decide)),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u45 (R u14 Z2336 14) 45),(zp true [26,31,61] [] 0 0 (by decide)),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 26 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u94 Z1135 94),(zp true [7,11,22] [] 0 0 (by decide)),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1742,(zp true [14,28,35] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z382,(zb 48 2 (by decide)),Z382,Z382⟩,⟨Z1229,(zp true [7,26,28] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z1979,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1979,Z1979⟩,⟨Z2833,(zp false [3,20,30] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,21] [16] 1 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1353,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1353,Z1353⟩,⟨Z2178,(zp true [22,25,35] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,39,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 6 4 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1016,(zp true [28,61] [32] 0 1 (by decide)),Z1016,Z1016⟩,⟨Z1586,(zp true [11,61,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp true [28,31,61] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z286,(zb 31 2 (by decide)),Z286,Z286⟩,⟨Z1160,(zp true [7,14,26] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk107.1.1.2.2.2.2,(zp true [14,35,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2673 120),(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z455,(m.conC 9 (by decide)),Z455,Z455⟩,⟨Z1254,(zp true [7,28,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2018,(zp true [21,22,61] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u120 Z2886 120),(zp false [3,39,54] [] 0 0 (by decide)),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(zp true [14,22] [32] 0 1 (by decide)),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1397,(zp true [11,22,26] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [6,18,51] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 14 5 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1065,(zp true [35,41] [32] 0 1 (by decide)),Z1065,Z1065⟩,⟨Z1608,(zp true [14,21,41] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.1.2.2.1,(zp true [28,61,62] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z331,(zb 37 5 (by decide)),Z331,Z331⟩,⟨Z1182,(zp true [7,19,61] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1863,(zp true [19,21,22] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2731,(zp false [20,39] [40] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R Z508 u78 78),(zb 61 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1286,(zp true [7,37,61] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨Z2062,(zp true [21,28,31] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2942,(zp false [5,9,23] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R u92 Z1464 92) u124 124),(zp true [11,25,41] [] 0 0 (by decide)),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u94 Z3199 94),(zp false [9,17,57] [] 0 0 (by decide)),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111),(zp false [17,18,23] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z933,(zp true [22,38] [32] 0 1 (by decide)),Z933,Z933⟩,⟨(R u94 Z1549 94),(zp true [11,28,62] [] 0 0 (by decide)),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨bk109.1.2.2.2.1,(zp true [25,41,61] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z190,(zb 23 0 (by decide)),Z190,Z190⟩,⟨(R Z1119 u30 30),(zp true [41,61] [32] 0 1 (by decide)),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R (R Z1647 u28 28) u30 30),(zp true [14,25,61] [] 0 0 (by decide)),(R (R Z1647 u28 28) u30 30),(R (R Z1647 u28 28) u30 30)⟩,⟨bk113.1.2.2.1.1,(zp true [31,61,62] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z357,(zb 42 4 (by decide)),Z357,Z357⟩,⟨Z1203,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z1203,Z1203⟩,⟨Z1950,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1950,Z1950⟩,⟨Z2801,(zp false [3,17,18] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R Z589 u28 28),(zp true [7,28] [32] 0 1 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1336 92),(zp true [11,14,37] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u120 (R u112 Z2095 112) 120),(zp true [21,37,61] [] 0 0 (by decide)),(R u120 (R u112 Z2095 112) 120),(R u120 (R u112 Z2095 112) 120)⟩,⟨(R Z2995 u124 124),(zp false [5,20,53] [] 0 0 (by decide)),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z35,(zb 0 0 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),Z35⟩,⟨Z988,(zp true [26,38] [32] 0 1 (by decide)),Z988,Z988⟩,⟨Z1574,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1574,Z1574⟩,⟨(R u112 bk109.2.2.1.1.1 112),(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 28 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1140,(zp true [7,11,31] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1756,(zp true [14,28,61] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.2.1.1,(zp true [37,38,61] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z400 u80 80),(zb 51 0 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u120 Z1234 120),(zp true [7,26,38] [] 0 0 (by decide)),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1988,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1988,Z1988⟩,⟨(R u120 Z2869 120),(zp false [3,23,30] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u14 Z676 14),(zp true [11,31] [32] 0 1 (by decide)),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1382 u28 28),(zp true [11,21,25] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2200,(zp true [22,25,61] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨Z3063,(zp false [5,39,63] [] 0 0 (by decide)),Z3063,Z3063⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 11 2 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R u92 Z1024 92),(zp true [31,37] [16] 1 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1590,(zp true [14,19,41] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.1.1.1.2.1,(zp true [28,35,62] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z296,(zb 33 1 (by decide)),Z296,Z296⟩,⟨Z1164,(zp true [7,14,37] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1838,(zp true [14,37,61] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨bk49.2.2.1.1.1,(zp true [41,61,62] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨(R u14 Z471 14),(zb 57 3 (by decide)),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1261,(zp true [7,31,41] [] 0 0 (by decide)),Z1261,Z1261⟩,⟨Z2029,(zp true [21,25,31] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R u120 Z2890 120),(zp false [3,51,54] [] 0 0 (by decide)),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u16 Z785 16),(zp true [14,28] [32] 0 1 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u92 Z1441 92),(zp true [11,22,37] [] 0 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [6,30,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z159,(zb 17 2 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),Z159⟩,⟨Z1089,(zp true [37,38] [32] 0 1 (by decide)),Z1089,Z1089⟩,⟨Z1612,(zp true [14,22,26] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.1.2.2.2.2,(zp true [31,35,61] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z335,(zb 38 3 (by decide)),Z335,Z335⟩,⟨Z1186,(zp true [7,21,26] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1884,(zp true [19,21,31] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2751,(zp false [3,5,9] [] 0 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 61 5 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1299,(zp true [7,38,61] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨(R u112 Z2077 112),(zp true [21,28,61] [] 0 0 (by decide)),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z2956,(zp false [5,9,57] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z898,(zp true [19,31] [32] 0 1 (by decide)),Z898,Z898⟩,⟨(R Z1489 u30 30),(zp true [11,26,28] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk43.2.2.1.1.1,(zp true [25,31,37] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3211,(zp false [9,20,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zu 63 0 [62,61,31] (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z953,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),Z953,Z953⟩,⟨(R u94 Z1556 94),(zp true [11,31,41] [] 0 0 (by decide)),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨bk109.1.2.1.2.2.1,(zp true [25,61,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z194,(zb 24 0 (by decide)),Z194,Z194⟩,⟨Z1125,(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),Z1125,Z1125⟩,⟨(R u92 Z1658 92),(zp true [14,26,35] [] 0 0 (by decide)),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk113.1.2.2.2.2.1,(zp true [35,37,62] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z362 16),(zb 44 2 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1209,(zp true [7,25,31] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z1962,(zp true [19,31,35] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u120 Z2815 120),(zp false [3,17,54] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [7,37] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u94 (R u92 Z1345 92) 94),(zp true [11,14,61] [] 0 0 (by decide)),(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [21,38,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk43.2.2.2.2.1.1,(zp false [5,23,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 0 2 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z993,(zp true [26,61] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1578,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1578,Z1578⟩,⟨bk109.2.1.2.1.2,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩⟩,⟨⟨(R u14 Z261 14),(zb 28 5 (by decide)),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1149,(zp true [7,11,41] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1780,(zp true [14,31,38] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.2.2.2,(zp true [37,41,62] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z404 u80 80),(zb 53 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u120 Z1240 120),(zp true [7,26,62] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1992,(zp true [21,22,25] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨(R u120 Z2875 120),(zp false [3,30,39] [] 0 0 (by decide)),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [11,41] [16] 1 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1387 92),(zp true [11,21,35] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2204,(zp true [22,26,62] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R Z3076 u28 28),(zp false [6,9,57] [] 0 0 (by decide)),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 13 2 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u92 Z1033 92),(zp true [31,41] [16] 1 0 (by decide)),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1594,(zp true [14,21,22] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk49.1.1.2.2.2.1,(zp true [28,37,62] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z300,(zb 35 0 (by decide)),Z300,Z300⟩,⟨Z1168,(zp true [7,14,61] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1844,(zp true [14,38,61] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨bk49.2.1.2.2.2.1,(zp false [6,23] [40] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨Z479,(zb 59 2 (by decide)),Z479,Z479⟩,⟨Z1275,(zp true [7,35,37] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨(R Z2044 u111 111),(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk49.2.2.2.1.1,(zp false [5,6,23] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z794 16),(zp true [14,38] [32] 0 1 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u92 Z1447 92),(zp true [11,22,61] [] 0 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk107.1.2.2.1.2.2,(zp true [22,41,61] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3179,(zp false [6,39,51] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z173,(zb 18 0 (by decide)),Z173,Z173⟩,⟨Z1094,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z1094,Z1094⟩,⟨Z1616,(zp true [14,22,41] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R u113 Z2521 113),(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,(zb 39 2 (by decide)),Z343,Z343⟩,⟨Z1190,(zp true [7,21,37] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1888,(zp true [19,21,41] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2757 u56 56),(zp false [3,5,53] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 62 2 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1305,(zp true [7,41,62] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨Z2082,(zp true [21,31,38] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2962,(zp false [5,17,30] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z906,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),Z906,Z906⟩,⟨(R u94 Z1494 94),(zp true [11,26,38] [] 0 0 (by decide)),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp true [25,31,62] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨Z3234,(zp false [9,24,57] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zu 62 1 [63,60,54] (by decide)),(zp false [9,33,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z924,(zp true [21,37] [32] 0 0 (by decide)),Z924,Z924⟩,⟨(R u94 Z1499 94),(zp true [11,28,31] [] 0 0 (by decide)),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨bk45.1.2.2.1.1,(zp true [25,37,41] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z182,(zb 20 0 (by decide)),Z182,Z182⟩,⟨Z1101,(R (zp true [38,59] [16] 1 0 (by decide)) u124 124),Z1101,Z1101⟩,⟨Z1621,(zp true [14,25,28] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk49.1.2.1.2.1,(zp true [31,38,61] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z349,(zb 41 3 (by decide)),Z349,Z349⟩,⟨Z1196,(zp true [7,21,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨bk109.1.1.2.2.1,(zp true [19,22,31] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2771 120),(zp false [3,6,30] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,11] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1317,(zp true [11,14,21] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R u120 Z2087 120),(zp true [21,35,37] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2978,(zp false [5,18,23] [] 0 0 (by decide)),Z2978,Z2978⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zu 63 1 [62,61,31] (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z960,(zp true [25,41] [16] 0 0 (by decide)),Z960,Z960⟩,⟨(R u94 Z1567 94),(zp true [11,35,38] [] 0 0 (by decide)),(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨Z2329,(zp true [26,31,38] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 25 2 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R u94 Z1130 94),(zp true [7,11,14] [] 0 0 (by decide)),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,26,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.2.1,(zp true [35,41,61] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z371 16),(m.conC 10 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1224 u56 56),(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1969,(zp true [19,31,61] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R u120 Z2821 120),(zp false [3,18,51] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,62] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u94 Z1350 94),(zp true [11,19,35] [] 0 0 (by decide)),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2175,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z2175,Z2175⟩,⟨bk43.2.2.2.2.2.1,(zp false [5,30,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 11 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1002,(zp true [28,38] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨Z1583,(zp true [11,41,62] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(zp true [28,31,37] [] 0 0 (by decide)),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z276,(m.conC 5 (by decide)),Z276,Z276⟩,⟨Z1154,(zp true [7,14,21] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk107.1.1.2.1.2.2,(zp true [14,35,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2650 u56 56),(zp true [38,41,61] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 54 2 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u120 Z1246 120),(zp true [7,28,41] [] 0 0 (by decide)),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2002,(zp true [21,22,38] [] 0 0 (by decide)),Z2002,Z2002⟩,⟨(R u120 Z2881 120),(zp false [3,33,51] [] 0 0 (by decide)),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [11,61] [16] 1 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u92 Z1393 92),(zp true [11,21,61] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk43.1.2.2.2.1.1,(zp true [22,31,37] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [6,17,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 14 2 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1057,(zp true [31,61] [32] 0 1 (by decide)),Z1057,Z1057⟩,⟨Z1605,(zp true [14,21,35] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.1.1.1.2.2,(zp true [28,41,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z321,(zb 37 1 (by decide)),Z321,Z321⟩,⟨Z1179,(zp true [7,19,37] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1858,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Z1858,Z1858⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,30] [40] 1 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z501,(m.conC 0 (by decide)),Z501,Z501⟩,⟨Z1281,(zp true [7,37,38] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2050,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z2050,Z2050⟩,⟨bk113.2.2.2.2.2.1,(zp false [5,6,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,62] [16] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R u92 Z1461 92) u124 124),(zp true [11,25,35] [] 0 0 (by decide)),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp true [25,26,61] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3184 u30 30),(zp false [6,51,54] [] 0 0 (by decide)),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zl 62 1 [63,60,58,54,30] (by decide)),(zp false [9,54,57] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z930,(zp true [21,61] [16] 1 0 (by decide)),Z930,Z930⟩,⟨Z1518,(zp true [11,28,41] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [25,38,59] [] 0 0 (by decide)) u124 124),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z187,(zb 20 4 (by decide)),Z187,Z187⟩,⟨Z1108,(zp true [38,62] [32] 0 1 (by decide)),Z1108,Z1108⟩,⟨(R u16 Z1633 16),(zp true [14,25,38] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.2.2.2.2.2,(zp true [31,41,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z353,(zb 42 1 (by decide)),Z353,Z353⟩,⟨Z1200,(zp true [7,22,31] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z1946,(zp true [19,25,41] [] 0 0 (by decide)),Z1946,Z1946⟩,⟨Z2778,(zp false [3,9,39] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z565,(zp true [7,25] [16] 0 0 (by decide)),Z565,Z565⟩,⟨(R (R Z1333 u28 28) u30 30),(zp true [11,14,28] [] 0 0 (by decide)),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u120 (R u112 Z2092 112) 120),(zp true [21,35,61] [] 0 0 (by decide)),(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,⟨Z2991,(zp false [5,20,23] [] 0 0 (by decide)),Z2991,Z2991⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R u120 (R u112 (zu 63 1 [61,55,47] (by decide)) 112) 120),(zp false [17,23,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z984,(zp true [26,28] [16] 1 0 (by decide)),Z984,Z984⟩,⟨(R u94 (R Z1571 u78 78) 94),(zp true [11,35,62] [] 0 0 (by decide)),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨bk45.2.1.2.1.2.1,(zp true [26,31,62] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 26 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u94 Z1136 94),(zp true [7,11,25] [] 0 0 (by decide)),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1746,(zp true [14,28,37] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk49.2.1.1.2.2.2,(zp true [35,61,62] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z383,(zb 48 3 (by decide)),Z383,Z383⟩,⟨Z1230,(zp true [7,26,31] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨Z1985,(zp true [19,37,41] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨Z2839,(zp false [3,20,39] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,21] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1360,(zp true [11,19,61] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2179,(zp true [22,25,37] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,39,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 7 2 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R u92 Z1017 92),(zp true [28,62] [16] 1 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1587,(zp true [14,19,21] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk49.1.1.1.1.2.2,(zp true [28,31,62] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z289,(zb 31 5 (by decide)),Z289,Z289⟩,⟨Z1161,(zp true [7,14,28] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk107.1.1.2.2.2.1,(zp true [14,37,38] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2678 u124 124),(zp true [38,61,62] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z459,(zb 56 0 (by decide)),Z459,Z459⟩,⟨Z1255,(zp true [7,31,35] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2020,(zp true [21,22,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u120 Z2887 120),(zp false [3,39,57] [] 0 0 (by decide)),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(zp true [14,25] [32] 0 1 (by decide)),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1403,(zp true [11,22,28] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.2.1.1.2.1.2,(zp true [22,31,61] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.2.1.1,(zp false [6,20,39] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z141,(zb 15 3 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z141⟩,⟨Z1067,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z1067,Z1067⟩,⟨Z1609,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1609,Z1609⟩,⟨bk113.1.1.2.1.2.1,(zp true [31,35,37] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z332,(zb 38 0 (by decide)),Z332,Z332⟩,⟨Z1183,(zp true [7,19,62] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1866,(zp true [19,21,25] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2734,(zp false [30,63] [40] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z509,(m.conC 7 (by decide)),Z509,Z509⟩,⟨Z1287,(zp true [7,37,62] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨(R Z2072 u56 56),(zp true [21,28,35] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2946,(zp false [5,9,30] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [19,31] [16] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R u92 Z1465 92) u124 124),(R (zp true [11,25,59] [] 0 0 (by decide)) u124 124),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨bk43.2.1.2.1.1,(zp true [25,28,61] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u94 Z3202 94),(zp false [9,17,63] [] 0 0 (by decide)),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111),(zp false [17,18,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z934,(zp true [22,41] [16] 1 0 (by decide)),Z934,Z934⟩,⟨(R u94 Z1550 94),(zp true [11,31,35] [] 0 0 (by decide)),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨bk109.2.1.1.1.1,(zp true [25,41,62] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z191,(zb 23 1 (by decide)),Z191,Z191⟩,⟨Z1122,(zp true [41,62] [16] 1 0 (by decide)),Z1122,Z1122⟩,⟨(R u94 (R u92 Z1652 92) 94),(zp true [14,25,62] [] 0 0 (by decide)),(R u94 (R u92 Z1652 92) 94),(R u94 (R u92 Z1652 92) 94)⟩,⟨bk113.1.2.2.1.2.1,(zp true [35,37,41] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z358 16),(zb 42 5 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1204,(zp true [7,22,61] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z1953,(zp true [19,26,62] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨Z2807,(zp false [3,17,23] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u92 Z594 92),(zp true [7,31] [16] 1 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1337 92),(zp true [11,14,38] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [21,37,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2996 u124 124),(zp false [5,20,63] [] 0 0 (by decide)),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 0 (by decide)),(zp false [17,39,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z989,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),Z989,Z989⟩,⟨Z1575,(zp true [11,37,61] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u112 bk109.2.1.2.2.2.2 112),(zp true [26,37,61] [] 0 0 (by decide)),(R u112 bk109.2.1.2.2.2.2 112),(R u112 bk109.2.1.2.2.2.2 112)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 28 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u94 Z1141 94),(zp true [7,11,35] [] 0 0 (by decide)),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1768,(zp true [14,28,62] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.1.2.2.1,(zp true [37,38,62] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z401 u80 80),(zb 51 2 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u120 Z1236 120),(zp true [7,26,41] [] 0 0 (by decide)),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1989,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1989,Z1989⟩,⟨(R u120 Z2870 120),(zp false [3,23,39] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(zp true [11,35] [32] 0 1 (by decide)),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1383 u28 28),(zp true [11,21,26] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2201,(zp true [22,26,28] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3073,(zp false [5,53,57] [] 0 0 (by decide)),Z3073,Z3073⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 11 5 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R u92 Z1026 92),(zp true [31,37] [32] 0 1 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1591,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1591,Z1591⟩,⟨bk49.1.1.2.1.2.1,(zp true [28,37,41] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 33 2 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1165,(zp true [7,14,38] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1840,(zp true [14,37,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk49.2.1.2.2.2.2,(R (zp true [59,61,62] [] 0 0 (by decide)) u124 124),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u14 Z472 14),(m.conC 2 (by decide)),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1266,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z1266,Z1266⟩,⟨Z2038,(zp true [21,25,35] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u120 Z2891 120),(zp false [5,6,17] [] 0 0 (by decide)),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(zp true [14,31] [32] 0 1 (by decide)),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u92 Z1442 92),(zp true [11,22,38] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.2.1.1.1.1,(zp true [22,37,61] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.2.1,(zp false [6,33,39] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z160,(zb 17 3 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z160⟩,⟨Z1090,(zp true [37,41] [16] 1 0 (by decide)),Z1090,Z1090⟩,⟨Z1613,(zp true [14,22,28] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.1.1.2.2.2.1,(zp true [31,35,62] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z336,(zb 38 4 (by decide)),Z336,Z336⟩,⟨Z1187,(zp true [7,21,28] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1885,(zp true [19,21,35] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2754,(zp false [3,5,23] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 62 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1301,(zp true [7,38,62] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨(R u120 Z2078 120),(zp true [21,28,62] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2957,(zp false [5,9,63] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨Z899,(zp true [19,38] [32] 0 1 (by decide)),Z899,Z899⟩,⟨(R Z1490 u30 30),(zp true [11,26,31] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp true [25,31,41] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3216,(zp false [9,23,53] [] 0 0 (by decide)),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 63 0 [62,59,31] (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z954,(zp true [22,61] [16] 1 0 (by decide)),Z954,Z954⟩,⟨(R u94 Z1558 94),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨bk109.1.2.1.2.1,(zp true [26,28,31] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 24 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u94 Z1126 94),(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u94 (R u92 Z1662 92) 94),(zp true [14,26,37] [] 0 0 (by decide)),(R u94 (R u92 Z1662 92) 94),(R u94 (R u92 Z1662 92) 94)⟩,⟨bk113.1.2.2.2.1,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z364 16),(zb 44 3 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1212,(zp true [7,25,35] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z1964,(zp true [19,31,37] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u120 Z2817 120),(zp false [3,18,20] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z618,(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),Z618,Z618⟩,⟨(R u94 (R u92 Z1346 92) 94),(zp true [11,14,62] [] 0 0 (by decide)),(R u94 (R u92 Z1346 92) 94),(R u94 (R u92 Z1346 92) 94)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.2.1.2,(zp false [5,23,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 2 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z995,(zp true [26,62] [16] 1 0 (by decide)),Z995,Z995⟩,⟨Z1579,(zp true [11,38,61] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [26,41,61] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨(R u14 Z262 14),(zb 30 0 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1150,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z1150,Z1150⟩,⟨Z1781,(zp true [14,31,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.2.1,(R (zp true [37,59,61] [] 0 0 (by decide)) u124 124),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z405 u80 80),(zb 53 2 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1241,(zp true [7,28,31] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z1993,(zp true [21,22,26] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨(R u120 Z2876 120),(zp false [3,30,51] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z750,(zp true [11,41] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R u92 Z1388 92),(zp true [11,21,37] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2206,(zp true [22,28,31] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R Z3077 u28 28),(zp false [6,17,18] [] 0 0 (by decide)),(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 13 4 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1038,(zp true [31,41] [32] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1596,(zp true [14,21,25] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨(R u49 Z2505 49),(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z308,(zb 35 1 (by decide)),Z308,Z308⟩,⟨Z1175,(zp true [7,14,62] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1847,(zp true [14,38,62] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk49.2.1.2.2.1,(zp false [6,63] [40] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z488,(m.conC 8 (by decide)),Z488,Z488⟩,⟨Z1276,(zp true [7,35,41] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨(R Z2046 u111 111),(zp true [21,25,61] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2916,(zp false [5,6,39] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R (R u16 Z802 16) u48 48),(zp true [14,41] [16] 1 0 (by decide)),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨(R u92 Z1450 92),(zp true [11,22,62] [] 0 0 (by decide)),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk107.1.2.2.1.1,(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3180 u30 30),(zp false [6,39,53] [] 0 0 (by decide)),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨Z176,(zb 18 1 (by decide)),Z176,Z176⟩,⟨Z1095,(zp true [37,61] [16] 1 0 (by decide)),Z1095,Z1095⟩,⟨Z1617,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1617,Z1617⟩,⟨Z2522,(zp true [31,37,61] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z344,(zb 39 3 (by decide)),Z344,Z344⟩,⟨Z1191,(zp true [7,21,38] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1889,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1889,Z1889⟩,⟨Z2759,(zp false [3,6,17] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 62 3 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1306,(R (zp true [7,59,61] [] 0 0 (by decide)) u124 124),Z1306,Z1306⟩,⟨(R u120 (R u112 Z2083 112) 120),(zp true [21,31,41] [] 0 0 (by decide)),(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,⟨Z2965,(zp false [5,17,39] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z907,(zp true [19,61] [16] 1 0 (by decide)),Z907,Z907⟩,⟨(R u94 Z1495 94),(zp true [11,26,41] [] 0 0 (by decide)),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp true [25,35,41] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨Z3235,(zp false [9,30,33] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
