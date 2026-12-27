import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s37562 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293453) (lf 7674701299961603538964) (lf 90117)) (node (lf 35736342749213) (lf 1080973870792310856) (lf 35736342749213) (lf 35736342749213)) (node (lf 1441187619047604256) (lf 8265123224305089069100) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12765570287405265141786) (lf 8412724223781565628506) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 900799099506311300) (lf 3522875) (lf 828752502127362080) (lf 900799099506311300)) (node (lf 127005875298467) (lf 7084324429206577840156) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 9150566945342316298294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789603) (lf 7231817306008113594376) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879456909) (lf 3285391) (lf 1044931881713664038) (lf 11879456909)) (node (lf 16040452267) (lf 8855392004271011168284) (lf 16040452267) (lf 16040452267)) (node (lf 13758980237) (lf 8855337980866691924032) (lf 13758980237) (lf 13758980237)) (node (lf 1630361895557480490) (lf 7674728314962298044424) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1515671) (lf 126450682626059) (lf 1071965575314260038) (lf 1515671)) (node (lf 105015642742935) (lf 1026937269984591912) (lf 105015642742935) (lf 105015642742935)) (node (lf 102157552558725185994768402) (lf 8855446071655795523656) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1666396739890462770) (lf 7305676342096147333132) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1204359) (lf 3277079) (lf 828747003898052630) (lf 1204359)) (node (lf 12953329809) (lf 1026937272333533268) (lf 12953329809) (lf 12953329809)) (node (lf 5570617411) (lf 9150666019036560490540) (lf 5570617411) (lf 5570617411)) (node (lf 794653) (lf 9150639026026098540640) (lf 794653) (lf 794653))) (node (node (lf 112710479126669) (lf 3211591) (lf 1044931881311010848) (lf 112710479126669)) (node (lf 58827831877675) (lf 8043600157037493141532) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120437257) (lf 8633941019886220738618) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 8781370829800298774536) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403094675) (lf 3408249) (lf 8191246172719034187814) (lf 10403094675)) (node (lf 106114751766673) (lf 8855464061865049227292) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449862223) (lf 8265105220901695832128) (lf 7449862223) (lf 7449862223)) (node (lf 1876141) (lf 1071984263790706696) (lf 1876141) (lf 1876141))) (node (node (lf 120407194837147) (lf 954863185621057590) (lf 1044957172494745668) (lf 120407194837147)) (node (lf 16711688377) (lf 1117019159478976552) (lf 16711688377) (lf 16711688377)) (node (lf 14295802005) (lf 8855392030659290234956) (lf 14295802005) (lf 14295802005)) (node (lf 16712130791) (lf 7674701295563557027852) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 936849887629803542) (lf 4630618117)) (node (lf 15235063971) (lf 1117012563684425818) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715075) (lf 7896107283534492270646) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025162959) (lf 7305541231908302716936) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 385055) (lf 3342673) (lf 8191246169420499304480) (lf 385055)) (node (lf 26941055082509) (lf 7527136358968959959068) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 8855355991966666555450) (lf 128107132035209) (lf 128107132035209)) (node (lf 135805324288167) (lf 1044926382142177288) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 117108525670547) (lf 117656804573195) (lf 1044949474168406058) (lf 117108525670547)) (node (lf 12550856883) (lf 1026920777309929512) (lf 12550856883) (lf 12550856883)) (node (lf 62127843418185) (lf 8634112159970596012096) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058063) (lf 8781316788803793485836) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214830101) (lf 954865384644313146) (lf 2214830101) (lf 2214830101)) (node (lf 104466155389082) (lf 8412553061706957799468) (lf 104466155389082) (lf 104466155389082)) (node (lf 16577716439) (lf 9150611993433217990732) (lf 16577716439) (lf 16577716439)) (node (lf 136905708339384) (lf 8191029990041315360788) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 188423) (lf 3375405) (lf 7305631313796454940698) (lf 188423)) (node (lf 15369347237) (lf 1080992562489983082) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182341) (lf 8265096208204882935862) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457250336) (lf 8191020976244990836744) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1695903) (lf 3391845) (lf 936849888569327652) (lf 1695903)) (node (lf 3288719403) (lf 8633977032190565351452) (lf 3288719403) (lf 3288719403)) (node (lf 8634004080183119200394) (lf 9150593969139103825978) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915977) (lf 855785093397463048) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10256777044239291965446) (lf 1008892087766876188) (lf 1044949474571059248) (lf 10256777044239291965446)) (node (lf 34638307680279) (lf 954873077803057192) (lf 34638307680279) (lf 34638307680279)) (node (lf 132506252353737) (lf 8412670170690432434248) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792661942320) (lf 7305631306099873546252) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 4228112411) (lf 1053947875249963072) (lf 4228112411) (lf 4228112411)) (node (lf 12953575611) (lf 9150485875051465343020) (lf 12953575611) (lf 12953575611)) (node (lf 1761481) (lf 8634085149367948017748) (lf 1761481) (lf 1761481)) (node (lf 3326211) (lf 6494001592850987663380) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3244303) (lf 1044942875622146068) (lf 155659)) (node (lf 10625756967207516225552) (lf 954875280248963148) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691323553) (lf 9150566939844758159404) (lf 106115691323553) (lf 106115691323553)) (node (lf 120410684874907) (lf 9150593986731289870426) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 352267) (lf 3309887) (lf 6494001599448057430048) (lf 352267)) (node (lf 1035927981061849222) (lf 7895981168451274506268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118211393151171) (lf 9150593966940080570422) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772442819) (lf 6051252706886319079432) (lf 15772442819) (lf 15772442819))) (node (node (lf 14026940553) (lf 3441009) (lf 891813892429758502) (lf 14026940553)) (node (lf 1450033) (lf 9150548916650155622428) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 8265060184905422045248) (lf 13758931085) (lf 13758931085)) (node (lf 131407411962027) (lf 7453376393276635529224) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1515669) (lf 131950724382760) (lf 127557308973136) (lf 1515669)) (node (lf 9076653869361651925158) (lf 1117010363385823272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916691) (lf 9150611991234194735176) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 7305703363693911605260) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335435) (lf 3195163) (lf 1044923084546768918) (lf 1335435)) (node (lf 8265006124671624773776) (lf 1080980467862077524) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13624713411) (lf 8264979114614571089974) (lf 13624713411) (lf 13624713411)) (node (lf 12839366270349736509468) (lf 9150639028225121796196) (lf 12839366270349736509468) (lf 12839366270349736509468))) (node (node (lf 112711552966797) (lf 3342663) (lf 936849888300892192) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 8855256896282189807644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1477224663142137864) (lf 8043681238323460374586) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1892455) (lf 7453223270889304653832) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3506553) (lf 8191291208715307974694) (lf 14161207443)) (node (lf 864788446912544912) (lf 8855491083462813499420) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040730831) (lf 8265123235300205346880) (lf 16040730831) (lf 16040730831)) (node (lf 62129856929895) (lf 6051198665889813790732) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 120409073901723) (lf 981884783653765174) (lf 1044949476315889738) (lf 120409073901723)) (node (lf 34638576115755) (lf 7379517379178834346028) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232641470487) (lf 8265123241897275113548) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023607) (lf 1044942875085275148) (lf 2023607) (lf 2023607)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 8191237156723686408214) (lf 9463472261)) (node (lf 12013887651) (lf 1053965467167572064) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 8486403093894271664182) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321375) (lf 1044912088490803208) (lf 15101321375) (lf 15101321375))) (node (node (lf 1187979) (lf 3473749) (lf 7305658340891777351716) (lf 1187979)) (node (lf 1351106279510409228) (lf 8412580074508629049372) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 58829979623499) (lf 8412670162993851039802) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805189808295) (lf 7231889363602151653384) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14295474325) (lf 136348502523915) (lf 936849889374634032) (lf 14295474325)) (node (lf 12550824083) (lf 918836583665713192) (lf 12550824083) (lf 12550824083)) (node (lf 62127843385361) (lf 9150666030031676768320) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943847) (lf 7305586270103599759372) (lf 16040943847) (lf 16040943847))) (node (node (lf 86322065875085) (lf 1008908580172857402) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 7822284272944942678060) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577650839) (lf 9150666036628746534988) (lf 16577650839) (lf 16577650839)) (node (lf 16040845503) (lf 828747003763834900) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1237127) (lf 3522861) (lf 855785094605422618) (lf 1237127)) (node (lf 30239321546787) (lf 819740897712603164) (lf 30239321546787) (lf 30239321546787)) (node (lf 8412670170696942895236) (lf 8855392018564662329398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101206689) (lf 6051207670890045292552) (lf 15101206689) (lf 15101206689))) (node (node (lf 1140957193) (lf 3359079) (lf 7305766427282834440228) (lf 1140957193)) (node (lf 3154468903) (lf 8043699236229295472668) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 9150611983537613340730) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 936849886690279432) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14429708439) (lf 1116978478555529244) (lf 936853188446388286) (lf 14429708439)) (node (lf 11437512784544503578662) (lf 1035937872303685672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8265082710607389065360) (lf 9150539933640156676168) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194289) (lf 1044923083875680268) (lf 16175194289) (lf 16175194289))) (node (node (lf 6375858207) (lf 954873081225707592) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309471) (lf 8412634126500250615852) (lf 105015911309471) (lf 105015911309471)) (node (lf 1745097) (lf 8634103163766457532500) (lf 1745097) (lf 1745097)) (node (lf 3547567) (lf 1044926382947483668) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3178773) (lf 1044943975133790228) (lf 548883)) (node (lf 12953329823) (lf 1026932874287022156) (lf 12953329823) (lf 12953329823)) (node (lf 106115624272032) (lf 8855446056262632734764) (lf 106115624272032) (lf 106115624272032)) (node (lf 120410617757850) (lf 8855491117547673960538) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1400971) (lf 3440961) (lf 7674593220167616217120) (lf 1400971)) (node (lf 22542605918217) (lf 8486276978811053899804) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 8634112154473037873206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 195719848542276) (lf 828750301493461000) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7674638256168252833928) (lf 3359091) (lf 1071957877524906022) (lf 7674638256168252833928)) (node (lf 62126769446953) (lf 8855419025868775440412) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436465223) (lf 7896161332227578953792) (lf 5436465223) (lf 5436465223)) (node (lf 1974507) (lf 8781541966586139164680) (lf 1974507) (lf 1974507))) (node (node (lf 828750302433935496) (lf 954857688331354156) (lf 8191237178713918963774) (lf 828750302433935496)) (node (lf 9076653868811560468630) (lf 1080983764853276712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569923) (lf 8855491107652069310536) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 855785093665898508) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597603) (lf 3326235) (lf 828753600967917590) (lf 1597603)) (node (lf 3422855203) (lf 1035945568885194763) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 7822284278442500816950) (lf 14161600707) (lf 14161600707)) (node (lf 105784551419033653416149022) (lf 5460866824533992112136) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7527046286980775231620) (lf 3195211) (lf 7305766425083811184672) (lf 7527046286980775231620)) (node (lf 6862972516324592599178) (lf 7822257242551085383708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399367) (lf 8633977048683239768122) (lf 14027399367) (lf 14027399367)) (node (lf 13208400242012121219110) (lf 6494001586253917896712) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1220629) (lf 3416479) (lf 7305703380186586021930) (lf 1220629)) (node (lf 1080969475564880016) (lf 918828887084204072) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14966972615) (lf 8412724209487914467392) (lf 14966972615) (lf 14966972615)) (node (lf 13503521126143666995246) (lf 828743704692031500) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 8043618172539944263818) (lf 1053942377691824182) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414164371814563866) (lf 8264961094718503436332) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 65427317907479) (lf 8855419052257054507084) (lf 65427317907479) (lf 65427317907479)) (node (lf 2039929) (lf 8191291194421656813580) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 3424553) (lf 8191246163922941165590) (lf 11074117765)) (node (lf 55528357437477) (lf 1035953265466703883) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111478853827) (lf 7822338321638029361206) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967070927) (lf 6124985639985762959368) (lf 14967070927) (lf 14967070927))) (node (node (lf 1695889) (lf 3473755) (lf 828759099465662500) (lf 1695889)) (node (lf 95119232770189) (lf 9150449837458353291292) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385855918090) (lf 8855401027962940342330) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076843046387410583718) (lf 828759097586614280) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108525670533) (lf 900805696441352220) (lf 7305793455477668479024) (lf 117108525670533)) (node (lf 12416491669) (lf 1053944574500093992) (lf 12416491669) (lf 12416491669)) (node (lf 101553901350691461298454544) (lf 8265060189303468556360) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040943791) (lf 828747003226963980) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321998758028) (lf 1035930175722176523) (lf 86321998758028) (lf 86321998758028)) (node (lf 34638576148527) (lf 9150449846254446313516) (lf 34638576148527) (lf 34638576148527)) (node (lf 122609976533143) (lf 8265123246295321624660) (lf 122609976533143) (lf 122609976533143)) (node (lf 15973728446) (lf 828750302298767380) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 40134925950981) (lf 3359031) (lf 127555698114586) (lf 40134925950981)) (node (lf 30239724199971) (lf 954848888546983964) (lf 30239724199971) (lf 30239724199971)) (node (lf 47833655337027) (lf 8486466144289054965814) (lf 47833655337027) (lf 47833655337027)) (node (lf 7181475939) (lf 7231799291609604079624) (lf 7181475939) (lf 7181475939))) (node (node (lf 2214731785) (lf 3539303) (lf 7674737337554715590692) (lf 2214731785)) (node (lf 7449468967) (lf 8633995046589074866204) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 9150666026733141884986) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465800) (lf 7231979435594699227144) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10805764245) (lf 109960223064104) (lf 936856486981271620) (lf 10805764245)) (node (lf 101717107957927) (lf 981896874993221672) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609772716176) (lf 8265123239698251857992) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175145169) (lf 7674584201973245181964) (lf 16175145169) (lf 16175145169))) (node (node (lf 14966595743) (lf 981894679258415176) (lf 14966595743) (lf 14966595743)) (node (lf 12819292335) (lf 8265096202707324796972) (lf 12819292335) (lf 12819292335)) (node (lf 2040033) (lf 8855491114249139077204) (lf 2040033) (lf 2040033)) (node (lf 3227913) (lf 7305703368091958116372) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 1044949472692011028) (lf 1138821)) (node (lf 15100813469) (lf 963886877550231636) (lf 15100813469) (lf 15100813469)) (node (lf 4765294659) (lf 9150611975841031946284) (lf 4765294659) (lf 4765294659)) (node (lf 745549) (lf 8855464099248444571744) (lf 745549) (lf 745549))) (node (node (lf 80999653353768227677749252) (lf 3457347) (lf 828759099197227040) (lf 80999653353768227677749252)) (node (lf 1333091880732491784) (lf 7084369465202851627036) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1646665) (lf 7379562422871689527354) (lf 1646665) (lf 1646665)) (node (lf 128108474425541) (lf 7453205256490795139080) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 3422724115) (lf 3506547) (lf 8191237165519779430438) (lf 3422724115)) (node (lf 91882494649641645491159056) (lf 8634085118581622439964) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6375989323) (lf 8486457142587358347328) (lf 6375989323) (lf 6375989323)) (node (lf 1974501) (lf 8191291192222633558024) (lf 1974501) (lf 1974501))) (node (node (lf 85231410240267290920763402) (lf 1035922479140667403) (lf 8191246189211708604484) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 1080987063388209192) (lf 12953526455) (lf 12953526455)) (node (lf 5704933445) (lf 8265096220299510841420) (lf 5704933445) (lf 5704933445)) (node (lf 7986798679) (lf 936849886958714892) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1409359877) (lf 3277089) (lf 7674638250666331865110) (lf 1409359877)) (node (lf 6644097059) (lf 1117010364661170262) (lf 6644097059) (lf 6644097059)) (node (lf 8338874188302428700867) (lf 8633941017687197483062) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195735) (lf 6124949611188743929864) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 647185) (lf 3342667) (lf 8191237162221244547104) (lf 647185)) (node (lf 8633913991695749628042) (lf 8633913981795782049820) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128106595147913) (lf 8043699252721969889338) (lf 128106595147913) (lf 128106595147913)) (node (lf 135805726957799) (lf 7305658325498614562824) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1243039678521843716) (lf 100064618266635) (lf 936849888971980842) (lf 1243039678521843716)) (node (lf 1499315) (lf 1116987273641295912) (lf 1499315) (lf 1499315)) (node (lf 1712209) (lf 8486529200181396406336) (lf 1712209) (lf 1712209)) (node (lf 13503516619794991923246) (lf 7453151215494289850380) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143888236557) (lf 1116992772475125814) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 7379535393577343860780) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967038163) (lf 8634085144969901506636) (lf 14967038163) (lf 14967038163)) (node (lf 3080313) (lf 5682272796012252938260) (lf 3080313) (lf 3080313)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 6125039693076896153626) (lf 13221798021)) (node (lf 10773348921001831055364) (lf 1080990363466727526) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111478853765) (lf 8412634131997808754742) (lf 117111478853765) (lf 117111478853765)) (node (lf 8265145767599913156766) (lf 7231790284410349322248) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1302663) (lf 3342687) (lf 1044931881579446308) (lf 1302663)) (node (lf 11879686285) (lf 8043681221830785957916) (lf 11879686285) (lf 11879686285)) (node (lf 129207314784459) (lf 9150566947541339553850) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835916005) (lf 7453277314084833198088) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 47830836371475) (lf 954848892238331932) (lf 7674737344151785357360) (lf 47830836371475)) (node (lf 11946721428) (lf 981890277923356712) (lf 11946721428) (lf 11946721428)) (node (lf 132506252353743) (lf 9150503904843137646664) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 6272613637970259607564) (lf 1974385) (lf 1974385))) (node (node (lf 2214846487) (lf 954868683179196480) (lf 2214846487) (lf 2214846487)) (node (lf 11732412989545260630046) (lf 8265042159511796252716) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1761493) (lf 8855419056655101018196) (lf 1761493) (lf 1761493)) (node (lf 3195139) (lf 6125057704176870785044) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605864921497911300) (lf 3359035) (lf 8191246166121964421146) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 1053928081825529884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 8412697182392592056374) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181459523) (lf 1044917586049024008) (lf 7181459523) (lf 7181459523))) (node (node (lf 5436088337) (lf 3457387) (lf 828759099599880230) (lf 5436088337)) (node (lf 12819243183) (lf 8265096193911231774748) (lf 12819243183) (lf 12819243183)) (node (lf 14027432139) (lf 8265042170506912530496) (lf 14027432139) (lf 14027432139)) (node (lf 58830516477995) (lf 8191210127429340741640) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10805764233) (lf 117656804573224) (lf 909835988728627270) (lf 10805764233)) (node (lf 135802102669479) (lf 1080976068271767592) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704933443) (lf 9150566955237920948296) (lf 5704933443) (lf 5704933443)) (node (lf 974947) (lf 7674593209172499939340) (lf 974947) (lf 974947))) (node (node (lf 12819095703) (lf 1026930675532202056) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 8855392013067104190508) (lf 35738356162593) (lf 35738356162593)) (node (lf 6107586587) (lf 8855419057754612645974) (lf 6107586587) (lf 6107586587)) (node (lf 3178765) (lf 891813891221798932) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 7305793440084505690132) (lf 155653)) (node (lf 53330676293661) (lf 1080973871060746312) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926222913568) (lf 8412697176895033917484) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610245066955) (lf 8486511200076538052698) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1138699) (lf 3162431) (lf 7010501426313609642016) (lf 1138699)) (node (lf 127005875364007) (lf 7379472334386467536924) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520195) (lf 8412724203990356328502) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772475619) (lf 7305604282303086018568) (lf 15772475619) (lf 15772475619))) (node (node (lf 14026940557) (lf 3309935) (lf 8781442903887011250214) (lf 14026940557)) (node (lf 12819226791) (lf 9150539909450900865052) (lf 12819226791) (lf 12819226791)) (node (lf 14027432133) (lf 9150485886046581620800) (lf 14027432133) (lf 14027432133)) (node (lf 16040943819) (lf 8191237149027105013768) (lf 16040943819) (lf 16040943819))) (node (node (lf 10805747849) (lf 126453166161960) (lf 936859785516154954) (lf 10805747849)) (node (lf 135802505322663) (lf 1053958868151468072) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430150867) (lf 9150593976835685220424) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1335431) (lf 3293463) (lf 7231844335302459260950) (lf 1335431)) (node (lf 15100813457) (lf 1035944471588290644) (lf 15100813457) (lf 15100813457)) (node (lf 6644359235) (lf 7379535399074901999670) (lf 6644359235) (lf 6644359235)) (node (lf 696397) (lf 9150666047623862812768) (lf 696397) (lf 696397))) (node (node (lf 112711552868493) (lf 3227975) (lf 855785095008075808) (lf 112711552868493)) (node (lf 58827831861283) (lf 8264961085922410414108) (lf 58827831861283) (lf 58827831861283)) (node (lf 1477224663142154308) (lf 9150449853951027707962) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 128108474179749) (lf 6493992579054663139336) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14161191059) (lf 3424633) (lf 1044943976341749798) (lf 14161191059)) (node (lf 132504104607917) (lf 9150611967044938924060) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027448523) (lf 8412679173491640680512) (lf 14027448523) (lf 14027448523)) (node (lf 1679533) (lf 5534689831825006821388) (lf 1679533) (lf 1679533))) (node (node (lf 102814874558611) (lf 954863185889493046) (lf 1044946177512521798) (lf 102814874558611)) (node (lf 2039993) (lf 1080992560946429992) (lf 2039993) (lf 2039993)) (node (lf 117112082825364) (lf 9150539935839179931724) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712130743) (lf 8191210129628363997196) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 127555698081814) (lf 2483200005)) (node (lf 11476983971) (lf 1026943869403299936) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 8043681236124437119030) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 7453115184498247565320) (lf 15101321431) (lf 15101321431))) (node (node (lf 647199) (lf 3342675) (lf 1044943975939096608) (lf 647199)) (node (lf 1351106279510458404) (lf 7822284264148849655836) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15638012041) (lf 9150503897146556252218) (lf 15638012041) (lf 15638012041)) (node (lf 128108608413863) (lf 8781397851398063046664) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14295408787) (lf 123154362793995) (lf 1071984266072408106) (lf 14295408787)) (node (lf 12282388643) (lf 1053942375476805672) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192781) (lf 9150620994035402981440) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 5682272791614206427148) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214830093) (lf 954865384912748602) (lf 2214830093) (lf 2214830093)) (node (lf 102816283967642) (lf 8633913990591875072044) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967038103) (lf 8634112166567665778764) (lf 14967038103) (lf 14967038103)) (node (lf 16577847519) (lf 1044917586854330388) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 319495) (lf 3391789) (lf 1044923084815204378) (lf 319495)) (node (lf 15369281669) (lf 1117021359777448042) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167502018) (lf 8412670160794827784246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321425) (lf 1044916486537379848) (lf 15101321425) (lf 15101321425))) (node (node (lf 1695919) (lf 3424613) (lf 999900283352629284) (lf 1695919)) (node (lf 3288719399) (lf 8855337961075482624028) (lf 3288719399) (lf 3288719399)) (node (lf 8634058124478226456714) (lf 8486529196882861523002) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136905372803301) (lf 882806691161735176) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 84023517546408279781031942) (lf 1035913683047514123) (lf 1071984266475061296) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 981894675969933352) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085524113) (lf 8486457146985404858440) (lf 123709085524113) (lf 123709085524113)) (node (lf 202317723467824) (lf 7453205258689818394636) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 6375596059) (lf 1080969472745799744) (lf 6375596059) (lf 6375596059)) (node (lf 12953575607) (lf 7822338316140471222316) (lf 12953575607) (lf 12953575607)) (node (lf 2040023) (lf 8855446078252865290324) (lf 2040023) (lf 2040023)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3260687) (lf 7453376399873705295892) (lf 286731)) (node (lf 10625756967207516209168) (lf 981896878281670732) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115288670369) (lf 8412724198492798189612) (lf 106115288670369) (lf 106115288670369)) (node (lf 122060489244874) (lf 9150612001129799385178) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 614411) (lf 3350935) (lf 828753601639006240) (lf 614411)) (node (lf 1035927981531652230) (lf 8043555121041219354652) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023044291) (lf 8634103147273783115830) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772442787) (lf 6125039683181291503624) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879587985) (lf 3457393) (lf 936849888703545382) (lf 11879587985)) (node (lf 35737416605737) (lf 8265123215508996046876) (lf 35737416605737) (lf 35737416605737)) (node (lf 936861435992506508) (lf 8412634137495366893632) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411765419) (lf 7674737322161552801800) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1319049) (lf 136348502523944) (lf 1071971072872398928) (lf 1319049)) (node (lf 9076653869361651925142) (lf 1008926169741606952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698602707) (lf 8634112164368642523208) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 7674638245168773726220) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597579) (lf 3244315) (lf 7305649325995941199894) (lf 1597579)) (node (lf 1335331) (lf 1117009264881107028) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8412553067204515938358) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 9150666049822886068324) (lf 1826911) (lf 1826911))) (node (node (lf 6346382602072256233604) (lf 3457353) (lf 999900283084193824) (lf 6346382602072256233604)) (node (lf 129205167038635) (lf 9150404801462079504412) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 8265042167208377647162) (lf 114912455614661) (lf 114912455614661)) (node (lf 61029808365639) (lf 7674584199774221926408) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 12013756563) (lf 3539321) (lf 1044949473899970598) (lf 12013756563)) (node (lf 1080969475564880044) (lf 9150638988642703196188) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 13893198023) (lf 8412697187890150195264) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929871) (lf 6124985642184786214924) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 120409073868947) (lf 1008906381149601846) (lf 1071984268219891786) (lf 120409073868947)) (node (lf 34638576050203) (lf 7527091331768779194412) (lf 34638576050203) (lf 34638576050203)) (node (lf 47834326425623) (lf 8412697194487219961932) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 7674737324360576057356) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000343173) (lf 3260711) (lf 1044942875756363798) (lf 10000343173)) (node (lf 15235113123) (lf 1080987064931844192) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 8633977046484216512566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099727) (lf 8781280757807751200776) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1187975) (lf 3359063) (lf 7674593222366639472676) (lf 1187975)) (node (lf 97318390292645) (lf 8486367050803601473564) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829174300739) (lf 8634031091878768312378) (lf 58829174300739) (lf 58829174300739)) (node (lf 9076870068535266394310) (lf 7305676339897124077576) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1220741) (lf 774704907143184412) (lf 999900284157935664) (lf 1220741)) (node (lf 12416606373) (lf 954865381221548072) (lf 12416606373) (lf 12416606373)) (node (lf 101553310987325458780586000) (lf 7822338331533634011208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131407411994831) (lf 7674521151578461880332) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 720662262378037388) (lf 1008908577555300363) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244511) (lf 8043645201829859950636) (lf 35738356244511) (lf 35738356244511)) (node (lf 122609976631495) (lf 8265105231896812109908) (lf 122609976631495) (lf 122609976631495)) (node (lf 16510730462) (lf 7010456383720266088468) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 1368199) (lf 3178801) (lf 891813891624452122) (lf 1368199)) (node (lf 30239724216359) (lf 837755296490520604) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 9150539923744552026166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709957996704) (lf 6124994647185017716744) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 2214731789) (lf 3408231) (lf 7305793448880598712356) (lf 2214731789)) (node (lf 4228243499) (lf 8265060165114212745244) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921925) (lf 9150620990736868098106) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621465828) (lf 999900281473581064) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14429905047) (lf 1116978478823964700) (lf 127556101013566) (lf 14429905047)) (node (lf 11437512784544503578646) (lf 1053952271081603112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8855378520966094717072) (lf 8265105225299742343240) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192074449) (lf 6125057699778824273932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805829787) (lf 954873081494143048) (lf 10805829787) (lf 10805829787)) (node (lf 12819325111) (lf 8855355984270085161004) (lf 12819325111) (lf 12819325111)) (node (lf 2040021) (lf 8855464092651374805076) (lf 2040021) (lf 2040021)) (node (lf 3383707) (lf 8781397857995132813332) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 3195157) (lf 8781541973183208931348) (lf 548899)) (node (lf 15100813471) (lf 1035940071326973963) (lf 15100813471) (lf 15100813471)) (node (lf 106115624206496) (lf 9150593961442522431532) (lf 106115624206496) (lf 106115624206496)) (node (lf 999919527894007962) (lf 9150639022727563657306) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1663115) (lf 3473729) (lf 1044926383752790048) (lf 1663115)) (node (lf 26940786663433) (lf 8633850931400998748188) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466154191170060422) (lf 8855491097756464660534) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 195719848542244) (lf 7010483398720960593928) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1204243) (lf 3391859) (lf 1044939578295173158) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 9150566931048665137180) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6376005711) (lf 8043735284817523802176) (lf 6376005711) (lf 6376005711)) (node (lf 1925349) (lf 7674755336560062316552) (lf 1925349) (lf 1925349))) (node (node (lf 1269787) (lf 981879286095626284) (lf 7674737351848366751806) (lf 1269787)) (node (lf 12953526455) (lf 1117012562409111592) (lf 12953526455) (lf 12953526455)) (node (lf 14698569875) (lf 9150639012831959007304) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 882806691430170636) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7158066364012550996100) (lf 3178785) (lf 7305658333195195957270) (lf 7158066364012550996100)) (node (lf 6644080675) (lf 1080981567373705302) (lf 6644080675) (lf 6644080675)) (node (lf 15235342531) (lf 8043645207327418089526) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393756454942) (lf 5534653800828964536328) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 139275) (lf 3244363) (lf 1044939577892519968) (lf 139275)) (node (lf 8633859947400709554314) (lf 8043618171436002656284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 8855337977568157040698) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777123) (lf 828753600028393480) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1243008891726479364) (lf 3383707) (lf 882806693443436586) (lf 1243008891726479364)) (node (lf 1080969475564863632) (lf 954857684640038952) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16040714439) (lf 8634085138372831739968) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 7010429357724455305228) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8043618172539877081226) (lf 1080963975187660854) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414162721943142426) (lf 8412535047308448284716) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 65426780905495) (lf 9150566957436944203852) (lf 65426780905495) (lf 65426780905495)) (node (lf 25233924214) (lf 1044949472155140108) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 1044943975268007958) (lf 13221601413)) (node (lf 55528088969221) (lf 1080989263955099748) (lf 55528088969221) (lf 55528088969221)) (node (lf 117111747289283) (lf 7896125297933001785398) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967070879) (lf 6493920521460625080328) (lf 14967070879) (lf 14967070879))) (node (node (lf 1302667) (lf 3178845) (lf 7231916400593078714404) (lf 1302667)) (node (lf 11611234469) (lf 7527172387765978988572) (lf 11611234469) (lf 11611234469)) (node (lf 99740291233317385788735498) (lf 9150548933142830039098) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 7010555456314998652936) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295474325) (lf 918820094950866972) (lf 7674728336952530599984) (lf 14295474325)) (node (lf 12349489316) (lf 1116994970222805032) (lf 12349489316) (lf 12349489316)) (node (lf 114912858317001) (lf 8412634141893413404744) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 7010456379322219577356) (lf 16040911055) (lf 16040911055))) (node (node (lf 87971467526284) (lf 1053944576715079738) (lf 87971467526284) (lf 87971467526284)) (node (lf 96111964126363120197550110) (lf 7527172396562072010796) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076798001593970114710) (lf 8412697198885266473044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135255903944894) (lf 7010483405318030360596) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 40134926016521) (lf 3408183) (lf 7305793443383040573466) (lf 40134926016521)) (node (lf 56628540137507) (lf 981870486713860124) (lf 56628540137507) (lf 56628540137507)) (node (lf 56629748359235) (lf 8634040096878999814198) (lf 56629748359235) (lf 56629748359235)) (node (lf 6778806339) (lf 7305586267904576503816) (lf 6778806339) (lf 6778806339))) (node (node (lf 3288473609) (lf 3359083) (lf 8191246171619522560036) (lf 3288473609)) (node (lf 7449600047) (lf 8855355975473992138780) (lf 7449600047) (lf 7449600047)) (node (lf 5436448837) (lf 7527172407557188288576) (lf 5436448837) (lf 5436448837)) (node (lf 1117024664621449416) (lf 7305766411889671651336) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10134659209) (lf 109960491499560) (lf 999906881764573252) (lf 10134659209)) (node (lf 105015777091751) (lf 1008918473160097832) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 8412697192288196706376) (lf 1728595) (lf 1728595)) (node (lf 16175145137) (lf 7231871351402665394188) (lf 16175145137) (lf 16175145137))) (node (node (lf 10671579287) (lf 1008916276754251848) (lf 10671579287) (lf 10671579287)) (node (lf 12819292319) (lf 8412670155297269645356) (lf 12819292319) (lf 12819292319)) (node (lf 2040009) (lf 9150639019429028773972) (lf 2040009) (lf 2040009)) (node (lf 3260681) (lf 7453277320681902964756) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 8781587009179482718228) (lf 1204357)) (node (lf 106113677893777) (lf 981901276328181844) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033730115) (lf 8634112148975479734316) (lf 5033730115) (lf 5033730115)) (node (lf 745501) (lf 9150612004428334268512) (lf 745501) (lf 745501))) (node (node (lf 81000833945388945089052676) (lf 3195205) (lf 7231916398394055458848) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 7379517370382741323804) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 7822284280641524072506) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425509) (lf 7674566185375712411656) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1812127763) (lf 3539315) (lf 1044942876830105638) (lf 1812127763)) (node (lf 106114751783085) (lf 8855446047466539712540) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731147) (lf 8634031095177303195712) (lf 7449731147) (lf 7449731147)) (node (lf 1974477) (lf 1044949471886704648) (lf 1974477) (lf 1974477))) (node (node (lf 85232590831888008332066826) (lf 1116987274916986924) (lf 1044943978355015748) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 1117015860944044072) (lf 136902151184567) (lf 136902151184567)) (node (lf 1531270608053633044) (lf 8412670172889455689804) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798647) (lf 999900281742016524) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483101701) (lf 3293473) (lf 1044931880639922198) (lf 2483101701)) (node (lf 11208532131) (lf 1008926172627337306) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 123710025195727) (lf 6493884492663606050824) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 253963) (lf 3178833) (lf 1044942876427452448) (lf 253963)) (node (lf 1417261) (lf 8855274910680699322396) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 8265060181606887161914) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777095) (lf 7453232278088559411208) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10537312403) (lf 105562176487435) (lf 127555698245674) (lf 10537312403)) (node (lf 1532083) (lf 954863182198259752) (lf 1532083) (lf 1532083)) (node (lf 53331750412361) (lf 8634103152771341254720) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090855) (lf 7674512144379207122956) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214830107) (lf 864793392365174842) (lf 2214830107) (lf 2214830107)) (node (lf 102816351084699) (lf 7527109346167288709164) (lf 102816351084699) (lf 102816351084699)) (node (lf 14430134471) (lf 8855446073854818779212) (lf 14430134471) (lf 14430134471)) (node (lf 16712130793) (lf 7231799298206673846292) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 7231862348606289805445) (lf 3260715) (lf 6272613645666841002010) (lf 7231862348606289805445)) (node (lf 11611185315) (lf 1080990361923141643) (lf 11611185315) (lf 11611185315)) (node (lf 125907571875973) (lf 8633995060882726027318) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843297) (lf 7305577260705321746440) (lf 1843297) (lf 1843297))) (node (node (lf 1433735) (lf 3490145) (lf 882806693040783396) (lf 1433735)) (node (lf 11611185293) (lf 8265042150715703230492) (lf 11611185293) (lf 11611185293)) (node (lf 120410416439491) (lf 8412724206189379584058) (lf 120410416439491) (lf 120410416439491)) (node (lf 128108608659657) (lf 7674638242969750470664) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 47832447049751) (lf 963856091224653852) (lf 8191246178216592326704) (lf 47832447049751)) (node (lf 12349374612) (lf 1008911876090232872) (lf 12349374612) (lf 12349374612)) (node (lf 114912724066449) (lf 7896161336625625464904) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856716849) (lf 6493974566855176880140) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4228128799) (lf 1008911878707740736) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405495) (lf 8412616112101741101100) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101255881) (lf 9150566961834990714964) (lf 15101255881) (lf 15101255881)) (node (lf 3227907) (lf 6493992585651732906004) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205152083120300038) (lf 3391803) (lf 6125057710773940551712) (lf 9740205152083120300038)) (node (lf 88859811120685952419553286) (lf 1080949679992406044) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98530627489893313900199942) (lf 8486484158687564480566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023779) (lf 5903651732698609958920) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436219409) (lf 3539307) (lf 7231916401692590342182) (lf 5436219409)) (node (lf 16040468655) (lf 8412670146501176623132) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 8412616123096857378880) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630363545429098570) (lf 1044939576281907208) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1319063) (lf 123154362794024) (lf 936857586492899398) (lf 1319063)) (node (lf 105015642841255) (lf 1117004865827602472) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107619411) (lf 8412724213885960978504) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 8191102043237306908684) (lf 974899) (lf 974899))) (node (node (lf 14966579351) (lf 1035937872303685639) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 9150539918246993887276) (lf 175926223028272) (lf 175926223028272)) (node (lf 6107521051) (lf 9150566962934502342742) (lf 6107521051) (lf 6107521051)) (node (lf 3195149) (lf 936849887495585812) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 7674728321559367811092) (lf 286725)) (node (lf 10625612834976808796176) (lf 1117002667811340360) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389105) (lf 8634058105779951190060) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245066907) (lf 8634085152666482901082) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 106507) (lf 3244351) (lf 7305649331493499338784) (lf 106507)) (node (lf 819750800901554310) (lf 7527046286976412385308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127007486189767) (lf 8634085132875273601078) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007363) (lf 7453178234893030866952) (lf 15504007363) (lf 15504007363))) (node (node (lf 10805715081) (lf 3342703) (lf 855785095410728998) (lf 10805715081)) (node (lf 16040452263) (lf 8265105201110486532124) (lf 16040452263) (lf 16040452263)) (node (lf 114912724033677) (lf 7822338327135587500096) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 1044942874816839688) (lf 16040943787) (lf 16040943787))) (node (node (lf 1319061) (lf 128652189450280) (lf 127556906319946) (lf 1319061)) (node (lf 135801968320663) (lf 1080980466318344232) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698586323) (lf 8634103157169387765832) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 828759097855049740) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597575) (lf 3326231) (lf 7305631311597431685142) (lf 1597575)) (node (lf 15101075617) (lf 1035944469373550603) (lf 15101075617) (lf 15101075617)) (node (lf 97322144410151951708749891) (lf 7822257256844736544822) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 696349) (lf 9150621013826612281444) (lf 696349) (lf 696349))) (node (node (lf 95118293049477) (lf 3260743) (lf 882806692772347936) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 8412535038512355262492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1477220814650114056) (lf 7527172404258653405242) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15369543845) (lf 828752500516749320) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403111059) (lf 3449251) (lf 7674755353052736733222) (lf 10403111059)) (node (lf 132503030833297) (lf 8855473069064303984668) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448519) (lf 8634040102376557953088) (lf 14027448519) (lf 14027448519)) (node (lf 1080992568731861164) (lf 5682263784414951669772) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 120407060603027) (lf 963870384875814966) (lf 1044949476047454278) (lf 120407060603027)) (node (lf 16711688377) (lf 1117021358502264872) (lf 16711688377) (lf 16711688377)) (node (lf 1761367) (lf 8855401037858544992332) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 7305793435686459179020) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 7305793441184017317910) (lf 4630683653)) (node (lf 12013854883) (lf 1035951068658057312) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 8265042165009354391606) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162911) (lf 7674476113383164837896) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 647215) (lf 3375445) (lf 1044949473497317408) (lf 647215)) (node (lf 1351106279510458380) (lf 8043645193033766928412) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8560226109437932765320) (lf 8043735281518988918842) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 127008828350631) (lf 6494019600652427411464) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10537312389) (lf 126452897726475) (lf 882806693846089776) (lf 10537312389)) (node (lf 12282388627) (lf 1116992771199516712) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 8855491103254022799424) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 828744804203675660) (lf 16175194319) (lf 16175194319))) (node (node (lf 88521223397525) (lf 981886982677020730) (lf 88521223397525) (lf 88521223397525)) (node (lf 855786745484361882) (lf 9150422824656682041388) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577650887) (lf 9150621000632472748108) (lf 16577650887) (lf 16577650887)) (node (lf 16577847487) (lf 6125012668180596998164) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 581639) (lf 3440941) (lf 7305658335394219212826) (lf 581639)) (node (lf 1026915284114751620) (lf 1117024658043895920) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7822338331541218279556) (lf 8486457137089800208438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321377) (lf 8781316786604770230280) (lf 15101321377) (lf 15101321377))) (node (node (lf 7600842271574581133446) (lf 3457381) (lf 127555698196516) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 9150485866255372320796) (lf 4228259887) (lf 4228259887)) (node (lf 8634058123378647646346) (lf 8634103149472806371386) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835899593) (lf 891813890416492552) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429642899) (lf 1053928084040663068) (lf 882809992917844030) (lf 14429642899)) (node (lf 34638307581975) (lf 1008916274136809512) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353681) (lf 8634031099575349706824) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194345) (lf 7674566187574735667212) (lf 16175194345) (lf 16175194345))) (node (node (lf 4228112407) (lf 1116998269764829248) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 8043699245025388494892) (lf 12953575599) (lf 12953575599)) (node (lf 15101239497) (lf 9150593983432754987092) (lf 15101239497) (lf 15101239497)) (node (lf 3449251) (lf 7305658332095684329492) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548875) (lf 3293455) (lf 7674737328758622568468) (lf 548875)) (node (lf 10805829789) (lf 1008918475777507404) (lf 10805829789) (lf 10805829789)) (node (lf 869299194036617376) (lf 8486511174787770613804) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 122060489244826) (lf 8634112174264247173210) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1155211) (lf 3375425) (lf 7231871362397781671968) (lf 1155211)) (node (lf 8486322024707295297670) (lf 8264916049926136627228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023109831) (lf 8855464076158700388406) (lf 127008023109831) (lf 127008023109831)) (node (lf 8634112179769926238370) (lf 6272613635771236352008) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14027071633) (lf 3482023) (lf 999900283486847014) (lf 14027071633)) (node (lf 62125695672361) (lf 8412697168098940895260) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 8633995066380284166208) (lf 1695823) (lf 1695823)) (node (lf 129207851638955) (lf 8191246156226359771144) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1515681) (lf 900814492534374444) (lf 127558248497246) (lf 1515681)) (node (lf 9076626847213796245654) (lf 1026940568519524392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134467) (lf 8855473093253559795784) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 8191147079233580695564) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335443) (lf 3277083) (lf 7674584207470803320854) (lf 1335443)) (node (lf 2617548835) (lf 1117009265149542484) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 9150422830154240180278) (lf 15235326147) (lf 15235326147)) (node (lf 53332690001999) (lf 9150639029324633423974) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 7526974222789667537028) (lf 3490121) (lf 127555698163744) (lf 7526974222789667537028)) (node (lf 102816082649251) (lf 7084387479601361141788) (lf 102816082649251) (lf 102816082649251)) (node (lf 13490512069) (lf 8412616119798322495546) (lf 13490512069) (lf 13490512069)) (node (lf 61029808136231) (lf 1044925282630533128) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161240211) (lf 3187075) (lf 1044957170481479718) (lf 14161240211)) (node (lf 1080961229026328720) (lf 9150666010240467468316) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14966972619) (lf 8634058116775067467840) (lf 14966972619) (lf 14966972619)) (node (lf 62129856929839) (lf 6272559594774731063308) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 6862900449933387776138) (lf 1035927976698888203) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814629418) (lf 7822239236948668891180) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 65427317907527) (lf 8486484170782192386124) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781943) (lf 8191246158425383026700) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 7453376400973216923670) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 8855337975369133785142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070935) (lf 5534689829625983565832) (lf 14967070935) (lf 14967070935))) (node (node (lf 1302673) (lf 3408215) (lf 1044926384021225508) (lf 1302673)) (node (lf 97318390292621) (lf 8633941003393546321948) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 8855392020763685584954) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394278) (lf 7453250292487068925960) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1745045) (lf 819740903416971292) (lf 127555698294832) (lf 1745045)) (node (lf 12416606357) (lf 1008908577555300392) (lf 12416606357) (lf 12416606357)) (node (lf 101553901283135817486237712) (lf 7896125307828606435400) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407411994799) (lf 6125012663782550487052) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 87971467575444) (lf 1008908580441292858) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738356211759) (lf 8265006130714777223212) (lf 35738356211759) (lf 35738356211759)) (node (lf 122609976631447) (lf 8855401042256591503444) (lf 122609976631447) (lf 122609976631447)) (node (lf 16510730430) (lf 7305604288900155785236) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1630343) (lf 3244337) (lf 936849887898239002) (lf 1630343)) (node (lf 56628003282983) (lf 864776894657396764) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412670172896167501956) (lf 8043744286519220420662) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859683) (lf 6493929528659879837704) (lf 1859683) (lf 1859683))) (node (node (lf 3288473613) (lf 3424615) (lf 7674728330355460833316) (lf 3288473613)) (node (lf 7449468971) (lf 8412634117704157593628) (lf 7449468971) (lf 7449468971)) (node (lf 5436448843) (lf 8855491099955487916090) (lf 5436448843) (lf 5436448843)) (node (lf 1080992019110461640) (lf 127555697967112) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 100615985488019) (lf 100059182333963) (lf 891820490707484740) (lf 100615985488019)) (node (lf 11437512780695877238806) (lf 1117002666804314152) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8855446076609906966672) (lf 8486466154184659615816) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192074417) (lf 6493992581253686394892) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805829783) (lf 963880280480464968) (lf 10805829783) (lf 10805829783)) (node (lf 12819325103) (lf 7896161321232462676012) (lf 12819325103) (lf 12819325103)) (node (lf 16711950537) (lf 9150611997831264501844) (lf 16711950537) (lf 16711950537)) (node (lf 3178761) (lf 7305676346494193844244) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 7674755343157132083220) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 1080976069815566412) (lf 10805813393) (lf 10805813393)) (node (lf 106115221553312) (lf 8634103141776224976940) (lf 106115221553312) (lf 106115221553312)) (node (lf 794715) (lf 9150666044325327929434) (lf 794715) (lf 794715))) (node (node (lf 1155085) (lf 3522881) (lf 7305676353091263610912) (lf 1155085)) (node (lf 26940786647049) (lf 8855211860285916020764) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466157489772093574) (lf 9150639002936354357302) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1603336999258325028) (lf 7231844327605877866504) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1543675923) (lf 3424627) (lf 7305793449980110340134) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 8412724189696705167388) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 7449747535) (lf 8265096213702441074752) (lf 7449747535) (lf 7449747535)) (node (lf 1925325) (lf 1044946173351772168) (lf 1925325) (lf 1925325))) (node (node (lf 50031738724379) (lf 1008900883591462956) (lf 1044943977952362558) (lf 50031738724379)) (node (lf 1515703) (lf 1026943867054456872) (lf 1515703) (lf 1515703)) (node (lf 8043744303020015894674) (lf 9150666034429723279432) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 891813890684928012) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1089541) (lf 3211553) (lf 7674593214670058078230) (lf 1089541)) (node (lf 2886000675) (lf 1080981567642140758) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 8265006136212335362102) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393488019486) (lf 5682227753418909384712) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 253969) (lf 3260747) (lf 7305793446681575456800) (lf 253969)) (node (lf 8633913991695816810634) (lf 8264979100320919928860) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15638012103) (lf 9150485882748046737466) (lf 15638012103) (lf 15638012103)) (node (lf 128108608643271) (lf 7010510420318724866056) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10182981046450943836164) (lf 85770966892555) (lf 891813892698193962) (lf 10182981046450943836164)) (node (lf 1466419) (lf 1008900880973791272) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 8855446067257749012544) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143666798638) (lf 7231790286609372577804) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1286173) (lf 1080963975456096310) (lf 1286173) (lf 1286173)) (node (lf 105015911276715) (lf 8633895976193365557292) (lf 105015911276715) (lf 105015911276715)) (node (lf 12618104422856248672326) (lf 8412724216084984234060) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 25233924214) (lf 8781587004781436207116) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 1044949472826228758) (lf 11074183301)) (node (lf 10773096719422698307588) (lf 1053968763756265483) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125908377182403) (lf 8043699250522946633782) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967038159) (lf 828743704423596040) (lf 14967038159) (lf 14967038159))) (node (node (lf 1433739) (lf 3162463) (lf 7305703376888051138596) (lf 1433739)) (node (lf 97318390243469) (lf 7822320292945868685340) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 8265123232001670463546) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870067985174806694) (lf 7231916385199915925512) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14295408773) (lf 918820095219302428) (lf 8191237171017337569328) (lf 14295408773)) (node (lf 12349489300) (lf 900825483422728232) (lf 12349489300) (lf 12349489300)) (node (lf 123709085573325) (lf 8486421118188385828936) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911023) (lf 7305604284502109274124) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302559) (lf 1116994971498381370) (lf 1302559) (lf 1302559)) (node (lf 11732417495893935505438) (lf 7822320301741961707564) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101255893) (lf 8486484175180238897236) (lf 15101255893) (lf 15101255893)) (node (lf 3162371) (lf 7305631310497920057364) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061023700435124228) (lf 3424567) (lf 1044942876024799258) (lf 9740061023700435124228)) (node (lf 56628540203047) (lf 1008892084880736284) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 8855401025763917086774) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181492323) (lf 7674521149379438624776) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957257) (lf 3391851) (lf 1044943976207532068) (lf 5435957257)) (node (lf 11879702699) (lf 9150503880653881835548) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 7822320312737077985344) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 7453340364479616499720) (lf 1925227) (lf 1925227))) (node (node (lf 12416376981) (lf 112159246352424) (lf 127556503666756) (lf 12416376981)) (node (lf 135802505339063) (lf 1026932871938015272) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839167571) (lf 8634058121173113978952) (lf 5839167571) (lf 5839167571)) (node (lf 16174948529) (lf 7305658327697637818380) (lf 16174948529) (lf 16174948529))) (node (node (lf 12819095707) (lf 1008916277022687304) (lf 12819095707) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 8486457131592242069548) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1117015867253227720) (lf 9150666041026793046100) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3293449) (lf 7674638249566820237332) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 1044957169273520148) (lf 1335429)) (node (lf 123705863938193) (lf 1008922873824018516) (lf 123705863938193) (lf 123705863938193)) (node (lf 5570601027) (lf 9150620983040286703660) (lf 5570601027) (lf 5570601027)) (node (lf 794709) (lf 9150621011627589025888) (lf 794709) (lf 794709))) (node (node (lf 81000834017446539126980612) (lf 3227973) (lf 7305703374689027883040) (lf 81000834017446539126980612)) (node (lf 32438747504683) (lf 7527091322972686172188) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 8265006138411358617658) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909316706469) (lf 8191075019440519381000) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5570224147) (lf 3252619) (lf 8781532975879558823974) (lf 5570224147)) (node (lf 132503030849709) (lf 9150593952646429409308) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989319) (lf 8855392024062220468288) (lf 6375989319) (lf 6375989319)) (node (lf 1974445) (lf 8781587002582412951560) (lf 1974445) (lf 1974445))) (node (node (lf 85232590957989897410068490) (lf 837769595577647158) (lf 1044946177378304068) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 1053967664244621352) (lf 16711622839) (lf 16711622839)) (node (lf 14295916741) (lf 8486457149184428113996) (lf 14295916741) (lf 14295916741)) (node (lf 7986667575) (lf 127555697999884) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630585349) (lf 3326241) (lf 882806692101259286) (lf 4630585349)) (node (lf 11476967587) (lf 1035947767908483083) (lf 11476967587) (lf 11476967587)) (node (lf 42336097181763) (lf 7527172402059630149686) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321435) (lf 828739306377019400) (lf 15101321435) (lf 15101321435))) (node (node (lf 385035) (lf 3211601) (lf 8781532972581023940640) (lf 385035)) (node (lf 26941055131685) (lf 9150422815860589019164) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012101) (lf 8412634134196832010298) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777063) (lf 7674593206973476683784) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1220755) (lf 109960223064075) (lf 1044942877098541098) (lf 1220755)) (node (lf 1466531) (lf 981884780365135912) (lf 1466531) (lf 1466531)) (node (lf 62127843434569) (lf 8855464081656258527296) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194347) (lf 8191020978444014092300) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944730714125) (lf 900822189115768890) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454634) (lf 7822257251347178405932) (lf 104466155454634) (lf 104466155454634)) (node (lf 14430134423) (lf 9150593979034708475980) (lf 14430134423) (lf 14430134423)) (node (lf 16712130745) (lf 7305586274501646270484) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1105927) (lf 3309867) (lf 828750302701420570) (lf 1105927)) (node (lf 15369281699) (lf 1080990363735162982) (lf 15369281699) (lf 15369281699)) (node (lf 125908377247941) (lf 9150503894947532996662) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 7453151213295266594824) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695879) (lf 3514795) (lf 891813892295540772) (lf 1695879)) (node (lf 792728653582860428) (lf 8412616103305648078876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129207314768067) (lf 8634085135074296856634) (lf 129207314768067) (lf 129207314768067)) (node (lf 136905372803303) (lf 1044931879700398088) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10256632915856606773254) (lf 981870490002604060) (lf 1044943977012838448) (lf 10256632915856606773254)) (node (lf 1499191) (lf 1116998268757737512) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 8043735289215570313288) (lf 132506252353741) (lf 132506252353741)) (node (lf 202317723713616) (lf 828750301761896460) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 6375612447) (lf 1026926277485690944) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405487) (lf 8486403088396713525292) (lf 106115691405487) (lf 106115691405487)) (node (lf 16711950551) (lf 8412724220483030745172) (lf 16711950551) (lf 16711950551)) (node (lf 3260675) (lf 7305649324896429572116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13490004101) (lf 3440955) (lf 6272631663363885400096) (lf 13490004101)) (node (lf 88859811120685952352403462) (lf 1116978477548240924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 8634058111277509328950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772459235) (lf 6125012661583527231496) (lf 15772459235) (lf 15772459235))) (node (node (lf 9731940489) (lf 3162479) (lf 7305703377987562766374) (lf 9731940489)) (node (lf 11745452199) (lf 8486457122796149047324) (lf 11745452199) (lf 11745452199)) (node (lf 13758980293) (lf 8486403099391829803072) (lf 13758980293) (lf 13758980293)) (node (lf 1630363545429098538) (lf 7305793433487435923464) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12416376969) (lf 125353386082344) (lf 999907981276201030) (lf 12416376969)) (node (lf 105015642841239) (lf 981901273039798312) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839151171) (lf 8486511190180933402696) (lf 5839151171) (lf 5839151171)) (node (lf 811091) (lf 1044926382410612748) (lf 811091) (lf 811091))) (node (node (lf 14966841503) (lf 1035937874518523976) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 8855401020266358947884) (lf 175926223028256) (lf 175926223028256)) (node (lf 52232909905995) (lf 8855473100950141190230) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 127555698065428) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 8191237155624174780436) (lf 548869)) (node (lf 10625756950164884652048) (lf 1117002668079775816) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691389089) (lf 8855419034664868462636) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610245001371) (lf 8855446081551400173658) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 221195) (lf 3277119) (lf 7674584212968361459744) (lf 221195)) (node (lf 1035923583015338118) (lf 7822194192156302082076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 8855446061760190873654) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007331) (lf 7674539163777948139528) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456905) (lf 3408241) (lf 882806693175001126) (lf 11879456905)) (node (lf 16040583343) (lf 8855401011470265925660) (lf 16040583343) (lf 16040583343)) (node (lf 14027432077) (lf 8043699256020504772672) (lf 14027432077) (lf 14027432077)) (node (lf 131407411962059) (lf 8781532959386884407304) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1220745) (lf 131950455947304) (lf 999913478834339920) (lf 1220745)) (node (lf 7010591510958326464662) (lf 1117009263874179112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916739) (lf 8855464086054305038408) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 7231916387398939181068) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1204363) (lf 3162395) (lf 7674566193072293806102) (lf 1204363)) (node (lf 123708011454609) (lf 1053958870097805396) (lf 123708011454609) (lf 123708011454609)) (node (lf 13356277955) (lf 7896044233139708969014) (lf 13356277955) (lf 13356277955)) (node (lf 630813) (lf 8855491123045232099428) (lf 630813) (lf 630813))) (node (node (lf 112710479093893) (lf 3293511) (lf 891813892027105312) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 8633895967397272535068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1477224663142154248) (lf 7822320309438543102010) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1044961022799544484) (lf 7305649318299359805448) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 12013723795) (lf 3473785) (lf 1044946175365038118) (lf 12013723795)) (node (lf 132504104607889) (lf 9150620974244193681436) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966989007) (lf 9150548936441364922432) (lf 14966989007) (lf 14966989007)) (node (lf 1957999) (lf 5903624713299868942348) (lf 1957999) (lf 1957999))) (node (node (lf 120409073885339) (lf 981884783385329718) (lf 1044957172628963398) (lf 120409073885339)) (node (lf 1531963) (lf 1117024657037197352) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 9150548943038434689100) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023639) (lf 7674728317161321299980) (lf 2023639) (lf 2023639)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 7674728322658879438870) (lf 4630814725)) (node (lf 15235080355) (lf 1035951066443415563) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 8412616117599299239990) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321423) (lf 8190984947447971807240) (lf 15101321423) (lf 15101321423))) (node (node (lf 81605370723245044590002182) (lf 3391829) (lf 828753601907441700) (lf 81605370723245044590002182)) (node (lf 1351104630041640972) (lf 8265006121918684200988) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1663051) (lf 8265096210403906191418) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 828755799051681800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1286293) (lf 131950455947275) (lf 891813893100847152) (lf 1286293)) (node (lf 12550824099) (lf 900822184887795752) (lf 12550824099) (lf 12550824099)) (node (lf 53331750363153) (lf 9150639008433912496192) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194287) (lf 7231799293808627335180) (lf 16175194287) (lf 16175194287))) (node (node (lf 88521223397517) (lf 1008908577555300359) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 7379562415175108132908) (lf 1564735) (lf 1564735)) (node (lf 14430036119) (lf 8855491109851092566092) (lf 14430036119) (lf 14430036119)) (node (lf 16577716415) (lf 6272586620770541846548) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1122439) (lf 3457325) (lf 828755800259641370) (lf 1122439)) (node (lf 1368103) (lf 774704900767809564) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 8634031089679745056822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025113761) (lf 5903633718300100444168) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187857) (lf 3539301) (lf 1071957877390688292) (lf 1187857)) (node (lf 7449485359) (lf 7822338307344378200092) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 8855464078357723643962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803273) (lf 909828288926007304) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12282224791) (lf 1080949681536499740) (lf 891817192172601406) (lf 12282224791)) (node (lf 65424633159703) (lf 1026930672914726952) (lf 65424633159703) (lf 65424633159703)) (node (lf 8855446076609906966728) (lf 8855392028460266979400) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194321) (lf 8191075021639542636556) (lf 16175194321) (lf 16175194321))) (node (node (lf 6375596055) (lf 918844284206678088) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 8265060173910305767468) (lf 12953575583) (lf 12953575583)) (node (lf 1843413) (lf 8486529211176512684116) (lf 1843413) (lf 1843413)) (node (lf 3482023) (lf 7674593213570546450452) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3326223) (lf 8191246162823429537812) (lf 286739)) (node (lf 123705863954589) (lf 1008918476045942860) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115624272048) (lf 8634085127377715462188) (lf 106115624272048) (lf 106115624272048)) (node (lf 122060489179290) (lf 9150621008329054142554) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1269899) (lf 3408193) (lf 7305658338692754096160) (lf 1269899)) (node (lf 26940786663461) (lf 8412490002516081475612) (lf 26940786663461) (lf 26940786663461)) (node (lf 7896134315035445444742) (lf 9150611981338590085174) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 6493974564656153624584) (lf 1876069) (lf 1876069))) (node (node (lf 14027202705) (lf 3539313) (lf 127555698212902) (lf 14027202705)) (node (lf 62126769446957) (lf 8634058096983858167836) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465227) (lf 9150503900445091135552) (lf 5436465227) (lf 5436465227)) (node (lf 1071985919098699946) (lf 1044943974328483848) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1515657) (lf 954857688062918700) (lf 130857454469230) (lf 1515657)) (node (lf 9076653869361651826838) (lf 1053962166686400552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134419) (lf 9150620998433449492552) (lf 14430134419) (lf 14430134419)) (node (lf 135255098540210) (lf 1044931879968833548) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1597587) (lf 3293467) (lf 6494001593950499291158) (lf 1597587)) (node (lf 2885984291) (lf 1008923973335646294) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 7379562420672666271798) (lf 13624729795) (lf 13624729795)) (node (lf 53332690001951) (lf 9150666050922397696102) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 7527046280383705464964) (lf 3162443) (lf 7231979448788838760480) (lf 7527046280383705464964)) (node (lf 129205167022243) (lf 7527109337371195686940) (lf 129205167022243) (lf 129205167022243)) (node (lf 128106595147973) (lf 8486403096093294919738) (lf 128106595147973) (lf 128106595147973)) (node (lf 13208400242012121219142) (lf 6272640657369000624136) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 1071984265803972646) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 900814488306286632) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714443) (lf 9150566950839874437184) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897103) (lf 6493920523659648335884) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 8043492070650799079562) (lf 1053942377423388726) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629402) (lf 8043600165833586163756) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232641372183) (lf 8634058123372137234508) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 1044943974596919308) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 7674737329858134196246) (lf 10000375941)) (node (lf 1351717) (lf 1035953267681312868) (lf 1351717) (lf 1351717)) (node (lf 112713432342723) (lf 9150485880549023481910) (lf 112713432342723) (lf 112713432342723)) (node (lf 122610245099679) (lf 5903624711100845686792) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1433745) (lf 3490135) (lf 828755800930730020) (lf 1433745)) (node (lf 11879686315) (lf 8855301932278463594524) (lf 11879686315) (lf 11879686315)) (node (lf 99740291179273090748661770) (lf 9150539925943575281722) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8781695141208057757862) (lf 7674611221371986198536) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10537312389) (lf 837755301926486044) (lf 7305766433879904206896) (lf 10537312389)) (node (lf 12013838485) (lf 1026922976333217832) (lf 12013838485) (lf 12013838485)) (node (lf 101553901350691461298487312) (lf 8043699260418551283784) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040943823) (lf 6272586616372495335436) (lf 16040943823) (lf 16040943823))) (node (node (lf 87971467575436) (lf 1035930175722176519) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356211743) (lf 8412580083304722071596) (lf 35738356211743) (lf 35738356211743)) (node (lf 135804653068487) (lf 9150548947436481200212) (lf 135804653068487) (lf 135804653068487)) (node (lf 16510599358) (lf 6272613642368306118676) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1122313) (lf 3309873) (lf 999900282681540634) (lf 1122313)) (node (lf 56628540153895) (lf 918820090991149084) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 828744803935240200) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957261) (lf 3457383) (lf 7453376408669798318116) (lf 5435957261)) (node (lf 4228243495) (lf 8486421093999130017820) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921869) (lf 9150639005135377612858) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117020816129425608) (lf 1071957875511640072) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7896026205551422750854) (lf 102263909990440) (lf 909834889216999492) (lf 7896026205551422750854)) (node (lf 105015777091763) (lf 954875276826345512) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609906933904) (lf 9150548940839411433544) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507191877809) (lf 7305649320498383061004) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12819112095) (lf 981894678989979720) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 8043735273822407524396) (lf 12819325087) (lf 12819325087)) (node (lf 1843401) (lf 9150621005030519259220) (lf 1843401) (lf 1843401)) (node (lf 3211529) (lf 7231916391796985692180) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 8191291198819703324692) (lf 1106053)) (node (lf 12953329821) (lf 1117004867103031372) (lf 12953329821) (lf 12953329821)) (node (lf 1597507) (lf 8855464070661142249516) (lf 1597507) (lf 1597507)) (node (lf 745557) (lf 8634103170363527299168) (lf 745557) (lf 745557))) (node (node (lf 42334217805837) (lf 3547567) (lf 1044928582776078368) (lf 42334217805837)) (node (lf 1333091880732508196) (lf 9150359765465805717532) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8486466157489704943750) (lf 9150666024534118629430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 195719848296484) (lf 7305631303900850290696) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1812111379) (lf 3473779) (lf 7674728331454972461094) (lf 1812111379)) (node (lf 91882494649641645491191824) (lf 8486511165991677591580) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5302214727) (lf 8412670166292385923136) (lf 5302214727) (lf 5302214727)) (node (lf 1925293) (lf 8781559980984648679432) (lf 1925293) (lf 1925293))) (node (node (lf 50031738740763) (lf 1008900883859898412) (lf 1044949475510583358) (lf 50031738740763)) (node (lf 16711622839) (lf 1053965465221333032) (lf 16711622839) (lf 16711622839)) (node (lf 1744981) (lf 8043735291414593568844) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 909828289194442764) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 872488965) (lf 3244321) (lf 7305703369191469744150) (lf 872488965)) (node (lf 3422871587) (lf 1117010364392734806) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 8412580088802280210486) (lf 15235375299) (lf 15235375299)) (node (lf 12913148743045081579550) (lf 5903588682303826657288) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 385041) (lf 3293515) (lf 7674728328156437577760) (lf 385041)) (node (lf 8633913990596238000266) (lf 8412553052910864777244) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512009) (lf 7822338323837052616762) (lf 13490512009) (lf 13490512009)) (node (lf 128108608643239) (lf 7231871349203642138632) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1243039678052057092) (lf 9060024331) (lf 909828291207708714) (lf 1243039678052057092)) (node (lf 3959873587) (lf 1053936877918584872) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297862) (lf 9150593972437638709312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503521126143398363182) (lf 7305577262904345001996) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143888236565) (lf 1116992772206690358) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 9150404810258172526636) (lf 105015911276699) (lf 105015911276699)) (node (lf 12618104419007622332438) (lf 8486511192379956658252) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 25233924214) (lf 1044957168736649228) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 6051252716781923729434) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 1053968765970890854) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342661) (lf 8265060179407863906358) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 7010429355525432049672) (lf 14967038111) (lf 14967038111))) (node (node (lf 1695883) (lf 3318163) (lf 7674638258362913259556) (lf 1695883)) (node (lf 11879686309) (lf 7896107269240841109532) (lf 11879686309) (lf 11879686309)) (node (lf 120410282221763) (lf 8412697184591615311930) (lf 120410282221763) (lf 120410282221763)) (node (lf 132506789404901) (lf 7305703361494888349704) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1237015) (lf 954848891969896476) (lf 1044942877501194288) (lf 1237015)) (node (lf 101167016476820) (lf 954868679756480552) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085573321) (lf 8855355999663247949896) (lf 123709085573321) (lf 123709085573321)) (node (lf 8855513644349823500462) (lf 6051252709085342334988) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214846491) (lf 900825487650652224) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 8043681230626878980140) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14430150857) (lf 8634058127770183745620) (lf 14430150857) (lf 14430150857)) (node (lf 3187075) (lf 7674566191972782178324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205138888510980100) (lf 3522871) (lf 7674737332057157451802) (lf 9740205138888510980100)) (node (lf 88858040197222780681601030) (lf 1026906483658653724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151028807) (lf 8265123229802647207990) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913024067) (lf 8191029983444245594120) (lf 6913024067) (lf 6913024067))) (node (node (lf 3288604689) (lf 3441003) (lf 1044949473765752868) (lf 3288604689)) (node (lf 11879702695) (lf 8043735265026314502172) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 8043681241621995257920) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076604459) (lf 7674701293364533772296) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1237141) (lf 116557292929064) (lf 1071964475802632260) (lf 1237141)) (node (lf 101717107859607) (lf 1053954470104891432) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107603027) (lf 8855419050058031251528) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 7453232280287582666764) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14966579355) (lf 1026930675263766600) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 8634031084182186917932) (lf 1581121) (lf 1581121)) (node (lf 1794139) (lf 8265123247394833252438) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 1044931880505704468) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3227927) (lf 5903651740395191353366) (lf 1597573)) (node (lf 123708011454621) (lf 1008922874092453972) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033746499) (lf 8855491092258906521644) (lf 5033746499) (lf 5033746499)) (node (lf 794701) (lf 8855491120846208843872) (lf 794701) (lf 794701))) (node (node (lf 95118293082253) (lf 3162439) (lf 7674638256163890004000) (lf 95118293082253)) (node (lf 32438613270563) (lf 7822239228152575868956) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535120453641) (lf 8412580091001303466042) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 1044923083607244808) (lf 15638241477) (lf 15638241477))) (node (node (lf 5570256915) (lf 3375481) (lf 7674737338654227218470) (lf 5570256915)) (node (lf 132504104607919) (lf 8634103132980131954716) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449731143) (lf 9150539929242110165056) (lf 7449731143) (lf 7449731143)) (node (lf 1876173) (lf 1044957168468213768) (lf 1876173) (lf 1876173))) (node (node (lf 102815008792731) (lf 900819990092513334) (lf 1044949475913236548) (lf 102815008792731)) (node (lf 1581241) (lf 1117018059967332392) (lf 1581241) (lf 1581241)) (node (lf 117112149942421) (lf 8634031101774372962380) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040055) (lf 7305766414088694906892) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 891813891356016662) (lf 1409392645)) (node (lf 12013838499) (lf 1117012563415990362) (lf 12013838499) (lf 12013838499)) (node (lf 46734143692867) (lf 7822320307239519846454) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025195679) (lf 7231754255613330292744) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 385031) (lf 3244369) (lf 7674737335355692335136) (lf 385031)) (node (lf 26941055131661) (lf 7379562406379015110684) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638077641) (lf 8633995063081749282874) (lf 15638077641) (lf 15638077641)) (node (lf 135805324288199) (lf 8191102041038283653128) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10537312403) (lf 112159246352395) (lf 7674737340853250474026) (lf 10537312403)) (node (lf 1466515) (lf 1008906378532012072) (lf 1466515) (lf 1466515)) (node (lf 53331750395977) (lf 9150611986836148224064) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 1044916486805815308) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143888187405) (lf 900822189384204346) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454618) (lf 8264979109117012951084) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967038151) (lf 8634103159368411021388) (lf 14967038151) (lf 14967038151)) (node (lf 16712016057) (lf 7674521155976508391444) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 73735) (lf 3326251) (lf 7010483408616565243930) (lf 73735)) (node (lf 11611185285) (lf 1117019159478976523) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 8043735279319965663286) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510223393) (lf 7674512142180183867400) (lf 6510223393) (lf 6510223393))) (node (node (lf 1433759) (lf 3375461) (lf 909828290805055524) (lf 1433759)) (node (lf 1433647) (lf 8486403079600620503068) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 8855446063959214129210) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789404873) (lf 8781442887394336833544) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10256777031044682629126) (lf 1008892087498440732) (lf 8781541988576371720240) (lf 10256777031044682629126)) (node (lf 34638307680295) (lf 918844280247222312) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556881) (lf 8265096218100487585864) (lf 123709085556881) (lf 123709085556881)) (node (lf 202317723713584) (lf 7010483400919983849484) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2080595991) (lf 1035933474257109003) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405471) (lf 8855337969871575646252) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843415) (lf 8486511196778003169364) (lf 1843415) (lf 1843415)) (node (lf 3318163) (lf 7674584206371291693076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490069641) (lf 3473723) (lf 6493992592248802672672) (lf 13490069641)) (node (lf 127005338427555) (lf 6715389547731715719196) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 8855419040162426601526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789635) (lf 828747002958528520) (lf 15369789635) (lf 15369789635))) (node (node (lf 10805715085) (lf 3244399) (lf 7674638259462424887334) (lf 10805715085)) (node (lf 12819226795) (lf 8634031075386093895708) (lf 12819226795) (lf 12819226795)) (node (lf 112713566560397) (lf 8633977051981774651456) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630363545428901930) (lf 7453367386077380771848) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1237129) (lf 126452897726504) (lf 127556637884486) (lf 1237129)) (node (lf 100617327796375) (lf 1008922871206674472) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839151123) (lf 8634085142770878251080) (lf 5839151123) (lf 5839151123)) (node (lf 811059) (lf 828755799320117260) (lf 811059) (lf 811059))) (node (node (lf 1318945) (lf 1053952273296474184) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 9150548925446248644652) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 52232909840411) (lf 8855491115348650704982) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 7305766418486741418004) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p37562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2222988c7850f9d4c3e0f2924e9173222c45c530d8ff2209e4968826a47f48fc13e530b822a0572984c08f03ee4b4a983c23b04c9215e42b82a8a60b019c0268080818f03ec28980c69017202c0635303821e149407252d3821e498e29380e4903f498c04e48179202205a404c05f018e017c404891d103e4b4c0ae53018eb6153297fc089250d4bf644f87ec8fc7017c04587e325b94bee41488a0a5f301ac25986c309294bde274856aa5ab107c96a5267a4ce031a91dc2e924754bd608792f0a5e72284458c92f11614bc604882f501c9138e04984e2a5df017c0638805125a1fb403c800525990c9619280e4a4d3031c934815e9147031c4028809125a24743f688a300ee001c23d44e78126139a976c06b05ee0392974c1e1010e4ba2975c365249d4ba608d92e786ca4a1a972c68f04c94b8e01b809ca5c31fc442c52dd8a1e017c20f92dca5bf017c96ec49f08f94b6696c80c6a5b722ec2a652d990121fc403c480f901e031a96bc05f02bd4b5637b84d2a5a70d7414251cb8cba472a968c7f1117d4b3e40280c6a59b48fc13c529f82a6168a489c93112261e02426d29f10994b2e3bb8330a593017c148803b00e94b1e3f8886ca58b03c414982e3249d4b0e1ca838aa5830fe418c52bf83aa033406f873707ae1d641fb8330a49f017c93888d7109a09dc0078005249d49c602f87f5104649c2933d26704f5221e4808886a57b1ddc19652bb85760ca295cd26b1055495600a80c724aa1f6242ec8d710b9227648e889c9153222c45452b7880a1db41985263a4c6031a403c807018d472e06385512396201295ac03900be03c40db80772567204c09952b1a536100a957d2890409497611d925ca55b1fc43fe52ab82360572152c3ab054948c60359230a55302241524297852e214c49352a78616100a43dc93110f54a9602f80f103b208140ae92a3a4d620da42dc90110b54a8642e929f91ae200294ec10105aa0ca2940c08d02020b54940529b924622423efc7df11814a6617b828490a72434429529782f6174a91ac0c7246a01da918c2f72461223618883fa90f321e4499888c92472494491480d901a031a463c931118d47c60a3835490ab21548f883128fd70fec3f58878a52b087c2095293805a006c13283589027204c49787eea52314a4072484581fa2112947c2a710af031c92a8856a51b24b442a528b846a1ab413e4849923a2122944c8370fe324743f8528380c60a4c941528780c2031c9348162a50b24cc43c5283807201d23fdc92f0ff548de91b8314a4871e0492188dea503014405552758112018c11a9275054e211c93fc92f10ad499e9338848a4fb087c20a527b80c649d2931c805125a1fe2422c08d009202aa3f1c8a90fbf031c3f1880e8faf211442687d70fbe1fb44539262a4f320240635263a4c601e293bc91d114549d611a8278a4e7107c2d78480a4e301d4001815c89830134260526f8126148c072526da4d2031a932d265018d49ae48e881ea4d3207c933c91d1011499640591eb02b921be3ef886ea4c7001c23e481b925a206a930c061007603c492fc075018e48d691a87eca4bb0c0c03583730509496e480882ca497492c422525983be057292bc92d108920a64978828913f24b444f5255925e201a929c833040d06c604781b0a4a30334194482190422404425524f82ba01d4926c81b249724b43f65249840a491e0998835248b24bc40952439266244291ec0912479477604991dca4831f7c42648f5926223d291fc84d018e1f7c406523d85fe0ad20d9c08f036548ee11a8276836704940d95239862648de063886b246b24b4402523380d60c0c918c23b0509242e035830304760a1a3f3c7e7121548be04781b290ef1cfc3e647e98fd221da916c245048e1e3a446c88d07f948ae0b5838ca4531e4c3d95207a40e21e23f2c9230fca22441fd52278f3211e42da522586720d52911d1e100651fae3f5888ca44308f40288264a43f051c90c521d87fa0dac90dc88d10e324cc43852198676485e1d18354a42b051c0e65213842a05240e6520f873e483a908c33b241f05341aa4915922a1e02906c79f0f99482e3239200a413043420a52079266247a902c8c5119724cc4655203877e0f041a382b28d1b1a343c75201864e0c7c072468d805a00bc34651ff814208740e751fd84960c0415951fb85fe0ac22b8c2fd0565159e2b380d10ae147e611f823d078547de1df83c323eb024411e82ff0565471e21791c6a3e7024c295842f09cd47c6496886a910724b444151ef80da12443d5848ea3db22948f5c901104147a624891e78d6a1afc3c751e586760d4a8f1c0d701ba00ca8f0c23f04821e3a8efc06d0a56123a8eec52d09cd476e29a80e4a3b3048c2ca51d783e2196246ac92d11a9475606580d90451130603384c10101474e33391d18a4e15ba8e7c067020e02028e6c10b08160cc28e5c92d1175472609e825b0065471e049852b09bd47160498429238912ae292806d0956109c24851c589ee148c26f51c38b1a163c3c683532383098c12e8032a37f090c15847b58f6a1a4c470c9210ac724c447045578aae158c07247b78f2a1eda8dec12d035d46ee3c487850da21b2c1828284a3731e5c3db51b78b0e162401951b5861e1d8a8d9c33707920eb28d8c24305fa0a328d7c30f058546b62a085451b79) (ReplayFast.packedGroup 6 0x1f1c1df53cd92461eca9e5c08b01121c643888a5114aa4f263388700a78f0f942978756a78b018c453927724824f0e93c93c1801609e29dfc08b0a3623729dec08d01fe03929ddc427095a123a44cc6b111de22621ecc3ab07b14d9e0869366a7731fec45053b788fa4bf403c53b58a6207ac2e5939d0c0a087432c53b383e2043493151ed80c216bc48c91ed02c54ec640d87f8a75f06fc04c53ad85ca0fe41e953ab85ca0fe4406888907a54ea601e849d08fa4e9e97e8076a74b0be420292caa7470bec3b785290ead192e32593a18b16182a9cfc1f3024a06b29cec60523794e6e3d387cca7330be438d832ca72f04ac19d81ac8b7b05bc9c885bd0c154e561fc81db255d4e4e1ca816e8cef07941b2815c8af30a4c174823500be022401c931b022a1fb43f787d524ae4a34922923b24f60aa43cd836306ca19dc1d7813710fa15e447c53918b8605ba9c7c12103d607140d6538d84ca0cf41aa538b81de010427a809c836306b40d8812d0c15130e02684c301014e2619680e30ad54c7625f92748d171a2c98e5387811a07429c2c7a90f954e0e21984310f1d215e04482eb0756215a925d24b04f14e062928490a6070b64981537f8e8a1f2a9bec22d2592492c13b537b86720d4a965c10f25954de62578490a6ef01a40fc80e4a6eb1e9c32187cea6e7486c1fd53718e9e1f2a9b7c515100d494e40d9252a6db1c44196536b85f61db4196536989d2026a9b3c66704514d960fe83f4a6c70eac0f08198a6c30ca438e8330a6bf0be40fe92d2a3b707f48ed535d883211ea9adc20701361fec41a5359885611a29abc03703724aba212c4251131476e18391daa6ab14c42e88494a6a720543fe52d1a5a2152a944d289040d4cee99d8132a6a3026c30f8206a69f1d64376534d89ea026a9a5c525091d4d26257848ea68f0d2c3c7534582be208413e52738ee203fc9395343808a04ca9a0c03108cd4cf646e880f0fda22a499e533fa3c2099299ec079000e11ea99dc81b10214ce62d78162a66f237492952db91ba4b6a3c0c8810f01491e9238206a573057c95c819aa6474c8c1fa5335902e1f72999c427092d4cc619d83c2a65f0aec057532d874e0fd2995c41507e94ca62d286a9092d4c9e3f88078a64b0fd43d39323860e1f2a990c41908f94c2e28380aca607141c05752e98f4e1f2a971c427095e11a296fc6a308d1230e46788c2a5af0e9c1fb83f4a5ab0264967c7fd102a04ca966c1030a0a02ba42ac42708d110b604482bd045e2152215c42d08561e3a962c05105b6142405752c1857602aa95fc075249a496295ac3f5060e4a2e3d386430f9549d63df86f0a4e7141c2b552678b8e123a1c3c3870f0e0e3a404c06b1011031e07d80c6a4c3148495f485585c2215240fc085103d47a603192cca393018c933493380da47a23f1c5170fc51f5e03287d692630764930492f82964722152c089054924b617292c0924b022c96a491d85de4ba248dc0652515246628c9272922f045c95a491583b24c2a488c06d260524360ec92d6920b076496249038a224b7a480c08525c523f6174927480f3017c03c407580be01d203bc05f00ed01ee02f807a8333021c0cc427780c609da04ec08501390a9e04482a68337021c0cd419d810e067223ec06508f902660428098899f022c267447b80ca11ea240c065090111fe032847e84fb018c13e427980c609e213dc06304f5058e030816282bf01840af416180c205820aec06102b9133604584cc89a3022c268409b810a026a154c0890551134e04584d291f3249448a48ed924a23b243ac92510e92146492885091c7249447148639262218a3edc91d0fb5210648e8840902b247440a48dd925a4b3a3eac92d0fa922be49688fc912f24b44574895912e2252440c897110121a644b886891b7237446d48cf91ba233a456c8dd11591096486842491e7243447c48ef921a23ba455c90d1155239648688e48fc324cc3f048e9926623ca445c93311d11606445858091b3222c48248d791162362460c88b1181234e46b89029087235c4214839920220e23ecc92f0fb1226e497889a907f24bc41f478192361e02461c9190f01226648b87808fc324443c0462991a618a22c0c8c30b01109644c8424802b1f8400a47dd8fba00523edc7db00291f663ec80148fab1f5400a52af81e2017c957531f8756078417583d2a477018c91d52598236018492c52f98a4a4be294cc06b253147f604891fc8ae302442b851fb812247ea8e9c10d23a5137e04984de8163023405840af811a02ba142c06b0509138604984e089cb024c272428d80d60a32144c06b05110a1e0358286851701ac14542b981220ae2158c09105610ace04882b2856b024415a51bf812246fa15bc091056d1246036849082df01a40b740ad811a02b2055c08d015502060338080a37b023c8de41af811e06ba0d6c08f0359124e0368492892b01b424a448f80da123a8efc42f23bd473e02691ce8983042426051b180d646c242ac855054d4abe9578074a63b1a240195283807203cc959928290cf2434433531b81e64a0a98cc2e501ee0fe418952a3a5460812955c1e100c60d9495553178d46119a402c615040d031e06385130cba2014496883311760824187854ea62b06d409953138cd215ba24bc06d092d216e9358884905b216c416488991ae)) (q (ReplayFast.packedGroup 6 0x1ace359878e9e9b023404790591f8a06fc7a648f385420ecc37e887f91e621fa7afc08d0122023c7a7905b037e3f1a7a9c78b06b105c60b88410935319c4349499d9122253649187b88b9302340478f5f1ea5055e01380d302de170c0c085c902ee26ec0ab8fcb133a3f4c4a6499d933a05dc0c089a902f651c24d4c02701a605bc2e485c3214626740ab89a9066e3f4e7c883c70f9d3e463cb946e9ebf3e447e981bd1ebd417e43d88729ea73d4c82f5471832a0234047905d1ea206fc7e4546f86d61ecc3f4892aa8db473c20a546b846a1f52851c093011e428a52ac21714a941a6046808f0432073a52ac147039526764ce894f13770234047817702f6072a4cec99d004e034c0b78157030226ec2f189d50f2e05dc0bd87b3123e21c47e58a5506d53f2e19a83549ea73f2c0df8f529f2306dc0dc8f32937726ec4ce802701a605bc06a83f520d23e42851c58b0c9a184a834c1b501a6009c0b780d507ea03249ba82289f2302348348f91079251aa7c8cf910372428aa35d069011a4dd44e682031eba06f40bb8fd0a0d3023c82e906904060f249ba89cca8d30bf41218286a8cf49340ae54658216518c11d92990f5a0bdc194840906720d540b8838aa8c70bdca2c546180a602baa2fcb8116de11145b0477d8ef21df42da42498492092c3c7545d8f1e092c1e1545b81120b84406545984760a1aa2bc517083e120497984d2a8ab043c2b6545380c608b43ea5379884e4de2a28c51b083e1ab4240544f8d5a11faa26c11b24d1512e045851911b9512617781e924f1511e07680f71c6d0956148822d04a951160fa83b90359510e37a82b2a883042ca1fc1ef01c950f608581f101c950ee2998494a8731ddc292856aa86f0bd41659435847a0ac29b4c1ef26d150ce33887b4a8631a5ca17c8e10f6550b62c685cf08661e3aa15c58b10cd50a6a0880e5011e0f0a508d42913ce111c50854298892110c4fb542789de13ac79a54258ebe508e3f38926a84319bc33a8c8aa74f4e9c23d541f8e1e1c5426f48138266204c03b541d821a03fc79d4feb85c60b9c7f5541b8bfe1332950c2bf2541506646c885ea543026495092a8a82f1b1c146541583be046c0cc536985f20fd29b3d2ad0131199e074803726ce199c2b481b526d1504e37b8734a823024417f80e4a81f1d6439b540d86060a12a05c12b076e19349175409822a046c7925407825648baa02c7d90fdd500e19d83f4a4d3018493452e1a5c24aa2a00c2bf27ff08d495453fd80b200ca9fdc7ad0f1d4fe6170822f057a0a9a9fbc75b06314fd62e393f383e604940b753f18b7e4fbe2988494948f14ac5234fc19f8216fc7de526d83b249b40b053eb83ea0ee417f83f4a7d30ee48fd4333820202ba195c333019e0caa1edc3db06820ef29f3c0a903a54f9633585ef0ad54f7e33786929117222c46f53d5874647c29dec58b0c19296e09081ac94ab0f1c2084a5187421052523c42f092111b647188f688c7118c00f846c947b040c0574a2580a613fc21484649427069c99849d18b0a168a4ccc26106b1260619d835892c70e7c1ad49458152069c0e848fb85560f0a468c21f0821220626c860a90cf069c30646ff92421eca300c43b0d2105460a885a2864b1a0433f8032843b16143054083843a296c04188d111e6180452a93d714a21c8419289988c03087452d83250e2e2662192c08311a2219c0428089058a0c344c0431d863a0c9210ec08311022342041d3d5148e251404186010dfe08743c287cb0e8e1d1447d8a3d0c32186c50989630aba26b6107866a91f71bfc9ea8a470c0208743c287cb0e7a1d143a387cf128a020c04580850112164447d860f09c2157433581ef0446039247dc5930f0a1f2c3a287470f9e18240fa93cb01ca06b42b283b90cd64ef47c1421d8dfe4f545238601128a020c10e8a2511f6258c30b8a3d0c1a26b40d093cb0fa126b61e388fb12c64f545238601010e022430681a713a226b41d853cb8e8e1d14072820f0aca19aa94dc74701c923ee9e586fe843b1bfc10e93de8ecf4a6c1fe421d8dfe4f54523860111f61f2c3a28747128a020c10787670cd5083e10e820f01c923ee3c386ff11f64f7e4b193cb8e36189c5094a5f8a7228c60ff866a91f70214044871d2796266447d8869058e093c4efc15306b126b637f887f110323cc9e546ffa7aa291c300808701121bfc4408a3d0e2a284c3118627144a258c2c2860d034e27444d693d5148e180437f8881147a1c545098623144a1614305887d12464fa49f548818c321c545094601810e022c315863d0c8628f4518857b0c011bfe52a93e714261bfc3c8879f27ca297a37fca5514b64f54523808b01121f3c3e583c70e4e0c1c37f875711f614a444a88810cd64f7c0ff89df07fe0c3c3918998a7db0c1c3ab53e7a7aa291c04380890c32188c3138a3d144a258c31e85850c1a069c4e893e7135b0ec41d983c7066e1f3c3d489aca7cf022c044887d10fe248c47986ff0e021c9c3bc93e70f954fae38187caa7d31e449f3c79f0f66297a9f2d3d327ae1c7c52853e3873e10529f0c18903994f7e0438089078e0ec41f089d0a7bb0cec1de53db86024f6611e82b2a7af022c04493c8a7ab022c04280890c3e284c39187150e3e266452a8a510ce21c0447d8869058e09444c053d38f664f4649188f6a79f) (q (ReplayFast.packedGroup 6 0x25daa6bc49f094245b24d9c9b30dca25ea8d3c025002e1a7c2344f1f80da019c8d3849f1e3d53561d089878f3e1f02372c6e50dc625c42a28986a9a34b243f6827511b952de3d18397295526ce36c86e3296e53442a289b304de29629d4c41927514326036806b00ce3ae4864829521f9432e03580671d7a432c14a90fea96f1b6437294b6a9a7288c13789a0a9a326ac1378a44a99f26ac522826f12f53be606e80cb0ade1c6c2b44e7780d2019c73b83651df153361478edca997069c0e654c980ce3a7aa63c06d00d61cfc36954c5878e4832849d0931d3d530e1658328a98301ac03483eb06820e42a5fc06b00ce3c6c895829121ed52f6752828f1da152ee03580671d6643e414a90c6a1a30a4c14890d0a97325c4a5bc99f04de27f2a55c06b00d20ce41c6438f8f3e17cc2f585e307461f041c794aaa95f01b40358479224552b6036806b149f19ec368438f81ba1e7c065806d004a005c3e094af071e15bc8bd8a4f296e11a4a56897908f225c2a5bc0671dd201b48bd9171093a25c2527c0671dd2036c065829305224524870897d85ae0cb21c7d4af0f3e1f0400b80230dba1b8c4be838f0e3a09921c7c025002e11a403394b5071e27f45118a4f088e3b8c14890da871f009400b846904de0e3ca5854b580da019c772829121b90e3e356806d00d601a403389c508f21f241c789a492fb009400b846900da25e44b8897712fe25f423c844722d952ce03680671dca0a4c8a354b193d218744f954af8f3e1f0406e80cb00d6255488548c38f32230c91354ad8db225faa55c7cb230e257606e80cb12b952a6035806907c60e1aa53c7f3114a127c23d94a5800e01da9d6c1db2759528e17193c4a91b0b8c8f4534d8fae09e290ec1df03c24872126c7890f1a0932986c0ef03c606f42ff934d261a5232a50c22d293f0bc413c5327a64e22fa225c50f09d61334225949d913a22caa4dd1e3092152662998490a92f1a0c38754958d865162849d0a10526424a9b6c2fd04860b3c9b68570a92713fca48c42909bd523e08584090cca08a2a46c117037a066aa45c7a90f99522617380ed24f14a86302922ea4b748b4142419987560afc92d81990006003c950525b905e496c42e87ff054a001404c54878bfe0672a42c089010e3b3c1dc8e86a5430b84950548383be046c0b152b980c2079c40651778b1a37fe21b878e9bfb181c8e34df985d209f26e6c1e502c5369626a864a99a3077c08d81b7257131d607e808097fb1d9c3dc4227844e157c33541758bbe05d2583c52f0e0e10dc2704a358b161dea0bac7930f2a1e5c3c88c75146628d46fe81751bf218f43e787cb078e0fc41f983eb0e4e1d4c3a48cd101ca37fc3bd85851b9a18943118bfc8ef71dec3bc860d0c16064c26383af10fe1bea0bac7930f2a37f43cb8c7502ea0fc41f983eb2906191c51a8a3301ca17dc30c8da50c2e186c6e68b07014247fc8bb922ea90728d451987910f961d4c07286190c362ff66d28b070abe26b20bac7950ef21e443bd87970f2637f451a8a3318ea1f3c3e686490c8e1c9c3aa874901ca2ff466883410bee28d451983bd077e05d430c8da482eb05d439182b282eb03940168281035e0e441c4820f014205d40e94bfd9bfe18646d2872317fa23cc0c9819523fe2c1aa40c06b050e00a4072547f9242158c348547d8e7e51ee3d287caa8f31ebc3c75477888e51d63388690a8e70e5491254718f520f8c3e7546f8b16182c52385d2a6af1114348404f839e073402780aea4970cfc0a18358a2ef083c0a081d2a26f1ca433a86fa94bb094452bc30b0591273602980b0938b45dc777849d230126262fd8721073e17ec4c489c50f3e26224e2c71d136b1f042f986ec931317ec38e89890e421baa4c4c0d500520a142fd871d073e27344da8989138a29724e6c5fb0e3a0e7c4e687171306035c06a89850eae1ca48c749cd8bf61c741cf80d701aa024c04889cd2276461438b875714ae1bdc8c749cd81aa17ec38e839f01ae2734833c7170ead273606a8029050a27144e6918ea0b7238c48449cd8e521c5c4d849c584de443a4e1c7a10dc21f022fdc5fb129f27144e68fb9129e186c31289c2a0b3492c03c49c58c3a18544e1c9c31e9a271280fd13b1f3a0afc8a64fd3844a10427e8c71f08d121de3d288769eb3094434b4a558a821d7250dc1d726ad259620f925492bb1dac2b7495980520a124aac7710add252e3c683548bf7252c52a89590bf6186c7ac89591e9a179c51d45fb9e9a25741cf85fb0c3225522fdc0930122023c38a89650542419c2fd913692c3089420a49599eb229544ac8625143e186c7af8a1a92b325844ac86171ebe25727e4c7270fa13d663108f591e9a3f3c30a895c9eb3295430e895894ab02340478a54932f1a0c3a4870e93270a8489d49918e4e0f1c3e6494b932626444cb8625129526ee7e88fc903723cc24cbcfb90c3a265a4c9cf4d1326186c30a894b1f72265a2e4cf590b920eac4dd4fcf811a023c0a981d09f7302340478fb89f97146c7e3c73711a620324ddc08d011e26ec2e44fc585220a3c7624f5f8126023c31e860e9eb302447af8f59037206f47e74f599ebe02340488f2d036e3d627dcc21f039d3d36049808f1e87161430849bb9e9a0d947dc901f037e3d0a0abc0d31376055c013816f2146178c4b5861b1481) (ReplayFast.packedGroup 6 0x4b2487a869d268d0dbe2d2806d00d601a434c818d06de40cc890908f1fca17042dc8039022a1e3c486881d248a01a4036806b2066045406c8021067604cc0da81b7035a41921b7c6a30d321a3c036806906de3f0481580391e2308b414892c91e0f1fbc41f825894b324dc46e436f831a1a3c2d2806d00ba296478382bb1e224b2487990851fba17042dc811526361e3c48690d5103a1fec480836f1ede43a4512893f011643ba1b7c0db01b20dbc20294029e2301b402e87ed0fde206c41f815f02c20024001800f022a23747ee826b04ad3c1e06d80cb00da3c1c3f692c9210a3f7498d90d506520e6420294d921d13c1e036805d0046206c0af81610012045408d836511ba3f347ff82e927d23fb252cc18d01b201b40f281df03b242c483090c10b8216e4a05878e92cf1b5c3d594ac927f0d94177926c9187151429f858300ce01b4786893f00d63ae40348e730a76151c24c838f01ba036402e80250312063472d8e97022a076452c85a50bea19642fb85850b46259c9329279100e203c1b183651162236477987c91e221cd439b86f50cea09cc461857d0fb6133401f8f091c8213fc270496780d601b403389671d712966033806d00d239cc0ec811500d63ae4934896785e20bbc78887c91de524fe49f871b128d160e2a28583240a29644b3853f0a8a160c50a8a59071e126c24f84990bb2062478380dd01b2019c78194c78b46161432c54bd845a5232783c45d0de529662a28583093e14ec2a380671e3e3bb453081891cc60454a63806700d6127c7608a61128e01b42ec818d1466532423c81d914b23c1c3d286d305de52f2a63c5452409160e24d849f0932019c2c194b11e0952f63e48efaa963009400b871b0e32119a790c7a5298d3c1e033806b1d820174932880f06ca236477d87370f923c82668c59d0be9160e24d849f0a7614fc2a38545071e037406c8067004252f47718f0319a252c432c85a50b063c1c740929f035d3c1e03380691ce201ac75b805d010e077c48e8ef10f923c1c17886ad1f8d52c62c281890b45513606e802529613346033849b00d2127c73884990bea06340c485a50b823a5472c81d9022a057c40e88231162234ca2685f719a23a043038eff083e1332a26c06700d239c40ec806b1d6e0364010944d1d0248bca6094d91de21f2478382f129bf1ab439b544d810e2474a268ef105e21f2478354bd893252f2a6dc1df2899536602e836505de24e49364e3786ca499271ace351c6e06f473d4e35837e06dc71a49678936127c24c80671dc6259ca5ec025002e1c6c4f1c69f08cd259e24f849b00ce3b8c2d0859d0a7e26cc4f1854500d2019c0c882170c42259a4f1c06700d239bc72a81151dd601ac759853b0a7e151c2a2838f00ba52f453289e30f72064449581ff112a0ff40f2836505de4992a5ec5d900ce01a47378e55022a165c06e80d90cb206448ea81b5297a38f401f935381364d4c09a54bd81ba00940e3861129631c6c38884e09367019c042808b127e38f427f8ee68dcb49a42ec894087a30bc41718eef0eda3b421c7c38f07a226cc3df94b129b217ac24c80db019601b40358067004a005ca5e8ee52212535c23486e30dca0cc4a5954bd8932036c065806b00ce009400b849f09363acc77184690dc61b9435183312979536624c87bf00da019c01280170bd6178c51794db0dba1b8ca6c54db92f6276c06d80cb00da019c525833106223b4424f9146a9b3291423484792973535c77249e393b615144f154b18be617aca5854af80ce3bb2913c0671cc544160098005276d298603480671cf126ce1d1898691932914a6794ae918b1c6c38a8a60913707fc0c843d1874217ac1e8898690e700f403b844d11361fba1e8c5f307a221cc1c786e3140227cc2a1871f13cd0f4643986e30db20f44098838f0bc623144648a1d0a8a28a2464c38f1366151446448c5871e1284a6c487387a204c42f988c5220a21cc36e92058c3a28a2439c3d1026217cc462910510e61874510487387a204c42f988c5220a21cc1e881850bc604c41c785f3118a4414012801708d201b403380230c3a288c50c8a2908f244444bb8265131e094487584a11d4d44461918414a20b27cc50e8a431496178c22386dd119328bc5228575244e48142cd48c5804a005c1c783d10be611a40988067220a27cc50e8a430bc6111c51785750b36232446288e511961a443be849f1dc544162f9854510e50f462f983d1071e009400b94b11cb211a436c86e30bc644142a289b3145144160368a2f148a11e47fc49b38c3a292a1e8d4db0be60e3c0368025002e0f4436c846929ae52c2439c61d13d10f463dd94db07a217cc1c7806d004a005ca5489b308d2535ca5c43d180d2178c2f98039071e03d4036806b00ba40c4884910d0a22127c49e89e900ee27b4a5487f10aea16cc4cf815b242e486493c83350f1626f41e8910506d21f2443986d52222244c35589fca9bb076446e54db8be60e3c06e80d900d2019c012801729b627a42f18191042e2544a5b921706b61e349cb94dd136611a47758ee31cfe196450881bd0c22140471e54dd819601ac03380171cfa06f471c82db0155536e1c7806b00ce009400b94d91d663b8c23494a9136553661c7806d00ce126c7724e5980da396424f84a12005396603680671cb6126c72c54d3a9a6)))) (q (q (ReplayFast.packedGroup 6 0x1ac7f2849901ba032c2b78777202e3fc2211c4990846127c7e59019203a198c77c4fcb8846198424c8fcb1ffa401a80bc29312f5401e24c849d093e401401280170046401c7ef86a304ca1c8c233500780d63f9c7ebc29112f53f2e24c8423093a127c0358025002e3f2c3318fe7200a19947eb80f10bce3fb42348fdf1e231a3c7884fcba02e401c2818e61804a005c2f3846488473f2c21185dd071d108e0338e630cc2019c7308fcb0bbe29344a185a500d639440348e4d1caa126402e91211cbe14440c68e4f03b203e449f8421084544862d280672332469a72bc06700d6394406d80cb05e20bbc1718e651cae4adc7294237847208dc3f04423a2423992210c6ad05e249e493b84810022108c210928706ce0d8c913c7b3240b1f8448f4fcb80ce39547e591a7831a393a7e5c0671cc212647e586630bce397c72c91a7244d44863e48e569f9701a40338e4d03b201ac7288e610cc2126406e80d900da01741c78943145e196452685f508f216ac2d984750b0a29142d187a51f96397c91380f90f6624842b18feb0f1e1b5419a87c91226395c11c82ef06ca48fa7f5c43b0cda1a643488a429f9701a40338e4d03b201ac72880dd019601742b785690eb21cfc27b85051cca397471882f101d63f2a330c49901ba0364065806d00d601a4033805d0cb60dbc330838f2242397c72d8e551c9a39842b7856909d2063472781d9240a17d432c85f70b0a168c27b85051cba38c40458517083e489c26680eb0eee257445c8e531fd6203a902c0671cbe196c24c85a51cc6466603480671c9a076406e80cb0ade01ac728806d1cb601743bb895d1ca639947f580f70a3e1ab48ad8481001a0044934515b914a49dc8f592790012057a890c65b06de198424c80dd0196019c0c48ee921eb15bc879c7711dd943be4698736a1d701ac03381891d6543a603381891dd94306a668ec0915b22b4494506583123ba280dc0db01961dcc37987210659400645888469edf19bc348497585de4baa330c66103123dba330c36f0932198477c90188da701b480846cf8da61e0c367466186de126406e80cb00da1984806856f00da1dc480646619ede0dbc24c8025002e008c24e8ffd200a41944ba84670cc23f7c46dc72304c919860358fe700d23efc1c7829120023fd449b898b0de61ee43b689292036236c28f82f112621982800d01700d63f9c17180f3045a0a440348fbf031a3f5c0ec92c925d61fb480092570f9209e4356901a92eb01ac7f3845d0d463f7c148861f12e9419624c849d1ffa40140358fe71fda3f7c1488f1e9ffb037406589549edf0dbc24c80dd01963dbc7fd856f0ee23ff27b7c1851ede12641c7806d0bea16848329079a2ea12748bf506581ba032c24c806d06de41ac2b7806b0eee41e42a3849d20c941e6033806d09320dbc835895d138a0374065856f0eee1d642b4806b00d2017483c916d220e40f4852851f0d5a0bc407881d90e6e23fc46c88492782203a83cc4e900da01ac034805d093a00f4884903f214e451c17880f103b201d43f687ef0fea4efc3fd886f22f20c6427d820301363e52835d17b1f9b12748b84f6f86de12640358025002e1764529849d1ede442c8549171231203c42348fed0d1e4384788c03b1e213dbe24e849901ba032c035856f1e3e3dbc3bb8fcd1fda41968839061852645127f6c025002e4b7a7e6d0d129753dbe035910f05261dd48a64f1f8c3a25da783d4a3001a1202529c06d1df245ea2a3c06d00d64424a59877722fd0dbe24c806d00d6019c01280170a8e160c1b78ee52212535c8bf8a531ff21684234868f0d4652d486e803b259208b47834a5386de01b42c180671dca535c250917d00d240fc03591090a7614fc2a3854509320e3c06c81310072045452987ed0fde1fd440d87fb248a21bc33b91671e3e3e547b78191291e071c0da906b026a077c2cb815f1f8316942fa4f6f80d201b481f8067026201ac88480cb00ba005c8a394b305c60c5415d80af015613fc8bc808b11ba077c0c881c720d53c7e033806d1dca00e406c8023013624040da81bf037a0aec853906b27d2523c89a82bf228d294e033806d1dca45fc0359109004a005c96490dd0d461704233436f8b0601b4034836f1e3e41421b7c36f09320e3c2a2853f118606242fa84a11ede294c72c4fad8d460b541324fa58a1202b27b7c36f09320e3c2a3853f0b06230c2fa8597031a128406c80cb00da008400b8039022a3c7c860919903b216747aa8fad1ede06d40db80ad20f213fc30581ae9edf01ac03691210072036c09a8815102e20dc3f9820525924c6c1fb90f3253a456a7aac1bf26a53c7e461836f09320e3c2a2853f031217d425080dd01b219642c285a314a7294c22e85c094a7009400b869b08cd285650a9061037a3d8250ac1bf036e3d52462c81b02b91a6e38f87191429170638d88c514ca294c338947f0f710dbe2d288c30942160c29d853f0a8e1264036806b00d2009400b8023031217641b784691cb2411488a818d022a42d4486881d23d61fec3f992c9263643ac8a88f1f04c90dbe1b785a5094201b4035806923323964822919b222a06342e085b9022a42d448691eb0fe64b24875869b268d3c7e15d82d512023e921b7c5a5093201b4035806906de3c7c8919053202217042dc818d022a430c48691eb0fe6) (ReplayFast.packedGroup 6 0x62434d45c180d23eec2d785c08d371a6c12c849f093a031c211849901ba032c036806b00d241ac81e91070ad648fc3bb91448d37096424f849d018e108c24c80dd019601b42d285c10312177c2b4906a8b83147406e80cb00d601a402e90051f763f8c2b581e70eee294c7f78f35010a464212cc49d018e01b483c81892011031e24c80dd0196009400b80c704b211942d085c10d36127c80c85e70ad11a6e0338499004a005c23285a11cc5170624c8017004a278c12ccff90312096223bc06b00ce3af407c8e8a84b3126412c8e510846031c7fc82590d36394c2d7865b0a3a019c23b8e5f108214143348e311c9e03ac2e044779ff21efc21180c704b21a6c72985af03ce147424c806b203611dc72e850509fe3f9c7fa90150116395a72ec06b00ba3cec7958f2f09ee3ce4045919088ef126428e84e91ca6079c3df901b08ee13dc2ae80e9010a16bc0f3851d09321bcc37886a30d523974035805d23223f6414a85df12f13976035805d1fc23fcc7ed891925fa4b2223bc4771fe9394e24c806921d23efa34dc259018e126421180690d3616bc7df8ffd1f851a6e12c8423018e14747fc849900d21a6c7288ffd1f7e079c72985091e75395e02e91909ca712647fe87bf09d211dc80d8ff488ef03a401b806b1fce017400b802305260b8c23b881f1fbe0aec35182649ca343a480c469b80ce14740348e5f1c9a210427b850503ce39747188e6301ba032c2b7806700d6394402e895d0eee3994729945124ee522212cc423018e14747fc806900ce127c7268e630b5e096434d865d234d1a6e033884109d2395c34d47df8fbe153a72bc5490b812106042808b1c6213fc72e45c180ce395c0348e4d03ce017495b880e84b3031c24f8ff900ce398c3df842300d239342d78499004a005c23482591cc252c452585d5146509667fc80c700ce127c73187bf087615142e040c79ff2108c036934727824034063865d031a3f52063c06d00ce396c8088fff0f7e01a47de81e70a2603d40358fe5093201740128017018e500c93c880f1082230412c846709d2153c730c7590de5096634786a31fba00ec148822d04b1031e03680671cb640447ff851300d23ef40358fe50932009400b818d1faa031c2338e610d46250c7ee82911261031e03680691f7a019c72d8fff03ce03d40358fe50c56017427480c71e6e13fc805860b289616143f68fed25923f72063c06d00d23ef40338e5b1ffe079c28980f500ba021401b880f1016207c4608839018e153c1048ff10eb20fdc5084fff80d601b47f282e305de0bc47f88fff202610143b68a10a8070374036808501163cdca49900aa78306247fc537d854246ca9a9c4991df13fe67fc9347893243a27fcc06d00ce4b7c2d08e551ff2127c7fd52df89321b4a95bc8d70c6948fe28e805d03ce16bc4a0919181e60a4c17188dd24d21fb40018074a2ab01b40338f0ea24308d48f450eb85d249ea874c0dd0196140c832d4b10ad54186148937ca03b27641878a289d5f0c2414990c894a7005c38e8a3c88ef0b8c11682c1103e027423b87fd0efb212413c4699851e5232330c06b00ce0b8c1708eae8847198421180670d321df433181891dd5284606d80cb06611df621186610d321df424c80671422126c0c485e70da63b8a508c69900ce41942114a09942228242228a208efb1a64033806d14a63b9234cc66108461df434c4fcb81ba032c3b884f90ad51df624e84a1087601b43be86631f951df6036877c8d331984211849900da1a6433181890bce1b4ca6b9170a01f42a424f90a6a00f42d424f90b68d3301b434c8fcb831245f234cc499093e1a642f38fca9faf46449d291549f97037406586d3234245cc3df8f118ee215ac4b3c71f0de51b4e012801708d21c7c23246998312461a34ad1710cc645ca330c4230cc21a5434c8a4508f228bc2ec8a1d0c4a051c4af46998d2a19841c789430846126406e80cb00da01ac034806700ba009400b86d312ce3c440c485a121d63bac73785f5030a11a42d287ab1d221b5c34c856f14961b5477485490a2224fc3e48ee09e231984211869512ce1b4c24c80dd0196019c5298ee3093625547744a538312108a4b3d0e90da70e3c24c80dd019601b40128017093e1b4c0c49079231216842b785f512ce11a2369c49f09320374065806b004a005c36981890b4211a47f686d70ade25ec885829121c11b4e24e849f09320374065806d0da615bc3bec18920d51b4e036806b12f6062483591070eee4182254c43b00da01ac49089270ac622ac7f584a90daa1e3c39f8749066a292c52489130a8219c4506845d14851a562118695093201b403381891dca535c52946958cc2108c2d0849900da01ac0c4910922fe3fb4a5a897a8aff0d948c944238cc21264036806b00ce009400b84231fca396c369900d1cb2404434a857f08ce1a8c3be457f8cc2108c03680671cb61b4c80690111ff21efc34a8a4d1286128407a8e5900d63f9402e8f110bb21174517857f14853c4603680671cb6404472c806b1fca12647f6877d9fae3f7234ac42300da019c72d86d3201a404407a8e5900d63f9424c8025002e179c7f684691e223f722bfc7950f66248448f856311961df42da86950afa15fc01d822d280a4b22730ce5909323982369c06d0846403c331866108461b4c033806d1cb6)) (q (ReplayFast.packedGroup 6 0x129249ac06d00420b8c17782e9229e51148984929836e06d403680cb002e28547d29072919f0ba449848cb919a257a456c0c7026222ae0348067032108de11b81d900d201b40ee90510cc64d4a11bc23726a516de9358115122a09a43ed453ba55a4c6a251c1bf259e096221fceaf00da432414890d4846f22b42538239018e00e441a87fb0a7204c4036806b00ba074c29d89350bce177c2f8895712b625a42ba87950f66249c48f88ab1196128c2db8443087e045412c87d9046e3dd2456c65b047203c4103853b80da031c25381bf1f2a12647d786630f7e3992253c49914a508e60368067018e12640348ee51ce6045411c818d1d2e07640af926b106e14ec2538f0b119e03ac45648cf8cb6019c03680691ce6076410381bf115b294c72044a78cb6019c03680691ce6076408a815f24d620dc065801701f2129c103453b80ce01b40348e73018e3b9411c818d1d2e076408a815f24d620dc411886f103a12644568f0b01f2233410381b5037e14ec72048cd8cba0dba29dc0f900ce01b40348e7303b204540af882310de47ac0358eb90196017400b80ab057614ec76588cd059a151429e8ed712860b8c405453b81f2019c03680691ce6076408a815f24d620dc40e927f00d63ae406c802101120ba411a9269255214ec1d38207035a06dc74148ad80ce01b474b80dd019615a42b78759115a233c01f80451c82141477e48cf89d21fec033806d00d239cc08a806b1d72017412c8e410a0a3bf427d88cd1e123b2c20d87bc919b032c00b80ab057601ac03680671d7223241668ea71dae0a3c17180f7062909660df82589193032c00b82d1015522b627492450ff6019c03680691ce63a5c08a81b50b6a390428293431df91ef604482350fb116d601f825981d6026a11cc06700da096477285e70be2063411c439d808a4c3211cc0c700ce01b412c8e97073a126406580170cd618ac3698efd0472129e0da81bf1c8212960568723015508e6063804500ce01b41ce8f0b01f201a473981d904b2196c08a806b1d7201741038837102a49ac09a89150aea10fc1b183670b6a23344678913125208e43dc89490fb5108e0df935a873b4554033806d04b219a474b877107390f460758f54873b031c033806d0a723b9424c80db0f7e129c45589270f7229941ce839913164b2c4f283111dad0e76033806d0cc63c343df80691ce607640358eb9136e0d9477993a51dae03dc5298e41007e3c4212cc49901ba032c12c856f0ee2455212cc06700da3b940c68e970932009400b8f0b07a2197412c87bf0f7a17ac1ce8fbd08d252b4464425980ce01b478580c71dca01a4739818d1d2e0f4432e85130b5216c407c81d9022a01ac75c8499149a096421d80451f7a1ecc48f82370846292c2a08967141911063a486d48847250c02e87590846290c36b8a45299e25ec1ae826d24c9108e22284410a9e230400a43d180da019c2d280c70262126406e80d91e1a0e3c1b786590bea29342c287950b4610ec12cc7b3115a1292063c06d00ce108c12c83d1018e396472681891cb5393624c8e6100d2019c0c681891c9a393c2d791989cb303741e880cb0932031c2b7825900ce43ca063c259018e01b40338e591dca3b8c24d8ee89cb3031c12c8e589f7f01b40338e951d36126c74b4fbd80da019c7878f0509363c6a7ddc49b1d793c1e722849b1c7d1a6e76a849b1db50f4612c80c708460f4434d80671cb219a474f87bf0932200e3158e648d370f4412c80c700da019c7728ee31d22126c3348ee887a31a6c32d8259018e108c24c806d00ce07747838ee51dc61474776849b1dd23eec1e88a531c790f4640180dd0196019c02e8021010a03ac020880f07a20bbc174856b1dc23b1c274809b036a06e4a228e7e9f77019c0368ee500d239bc2d7851d256d3c4606e80db019601b4033805d004615ac27487230e2a13e41598f091d961464174881f057e0cb476b4a5381ba032c2838a530ad53c1e211862b03fe096424c80670312398c2f88e649cbb07fc033805d1cba203ca2380eb1c7539761718e5c9ce314740ee865b256d282624c80dd019615ac38c8a089cb3062472c4e5f80d2019c738849b1ce9282624c8a089cb3019c72c8e5e9ccb39443354e6180ce06247314e5d85d23b12729c49900d2019c738849b1cea394c73c469b84b2031c24c806d00d6019c75c8eb31d6e126c75e8e531d810966036806b04b21a6c88481891fc9395e1b289048ec34a2403a469b8d36128412c84990ec20624036900d2022394e3df8e508ec31a6c01e84a104b2031c211849901ba036c065806d00d20174011906b20f240fc3b88fcb0ec2079c2b59179214e13a439187150a0e146407882b31f2a44d4174881f057e0cb48a34e5181ba032c7884941858202723b0c6691df11a6e12c80c700da45b40c490028843249c3dc425984b2127c24e84230a3a031c24c80dd019601b4035806700ba1a6c0f385af1ca241ac83c9107084215bc4ae8777138a451435680f305263c1c8c8442180d6441c2d781e70a3a01742ae8669214a177c2f880f11466250491f8a3708421ee4a1187609ca3108c24c80c7093a127c34d806b03123f8c8048e510f7e177c80d923f1fdd39468028ffd2011210631888d710491a6e034903d03123eea2e0c6692149096624c8423018e127424f82590b82) (q (ReplayFast.packedGroup 6 0x80407480f105b241e48c48f9d215a1414334856885b3080407880f301d2046424f849905b245247c284cb21310b6610080f101d2046424e849901ba032c16c87770ad615bc21285050b8110963348f5c85b31dcc08c849f040203a416c8f988803032c012801708ce02bc33c868f05762064421825685b3036c06582d90659080608c849f018e01b4035801700460804200906b22164624964931b21c2452435182d704c9100606382010232127406d80cb00da01ac9a39079220e4b2498d90db228a0b5c95e42018232127c06380390932037406d80cb00da01ac034805d00461fb43f788970ff6080483c910f208646244568669022a15a427484f70a0a46147ce8517083e133c04e87bd0dea0aec159913a8403080420084250932009400b84fd13c510960638119093e01a4820811500d6442c3f792450fda00e424c91830116107ca29857d21c11006456849901ba032c200423983ce16bc0af42018fda206c08c849f093a031c0349171207a045410086690d2a42942d7890c8403046424e806b220e127c8b887f510de1fb445792570932037406d80cb00da019c011856f12ba1d643bb89c5228a147c35682e705260c5493d87330576510c899411989320374065806d04720464212820129ae41e48bd84018cd22552100c06d084a45fc063806900da109481f8115047201ac8848119007212642a3917b01ea08043f68811259215f486e4201884a08e4063806900da40fc08a8499007204642a3917b01ea1004332917d03ce144c333857f0402451a2bfc06d00d6442402e829305c62962200c239084a01b424c80c700720464034903f0a8e45ec07a806b22120174200917d03ce144c40091470afe0b8c98d8a590fd920062128239018e01a4036903f022a126401c81190a8e45ec07a840122fa079c289866704031024100466780d201b481f806b221201741c3916705de0d9449c92648803109403684990472031c01c811900d240fc2a3917b00d64424315838f06de29343338401078e0d941c389aa880301b48a381ff22ce10244ed899d0801199e11c80c700da109424c80390232151c8bd862b06de01ac80b91088a8f01a4036903f01ba0364065805d0cd2132c2b4856f12ba3e5427b87590a8e1ddc8c0808501d245e403a914705ce146c3f687ef0fea23743fd886f03ce0c648be83f70ccd19e60658025002e02b423281b50cf115f67f68597026d132e06e9272894b0b0404c443f8f7e009400b86a308ce1c6c3794425831a04621e9c30f0805082e8cd84a12349080606d80cb004a005ca58832f0e461c8423341198472031c0368119214e080484e820b05b201b406d80cb218608de3b9832c841701b401c8f6101d2082c11b87fd01320aec06d80cb099508de105806d1ec203a40349025022a01ac847803909321fc440a926b259204d433b90850b2e42c48618fed274a42d425090be841701b47b080e900d2409408a806b211e00e406d80d9019600840da8a15035a0e9c11b90b103ca0bbc1b2867725d6208c1488889210a0f4c1fb832905760b2c1059094846f008406c81ad074e036c065806d080a511484a92bb041701ac036908f046a0ba407480850932017401280172552216442e87f10fb620049648901210a13a421e90c3262e42d2100c0c700da01a408c9025022a01ac847823901b2008498d82e30fda4a3440d8677216208040da820b1ec22854a2281ad212a0e9ca00420b818e08e408c8201036a1292100c06d00d2409408a806b2506423a08cc0c7047200e424c806d00d601a40788237040215f421280c1018607640ed903f2066413c81b84a10c5a4c6c149904520a61fb43f787f30fee1efc92b9245107e20e4460820b087e165c09a800f023209dc7c885e7149910fe034806d00d640cc01280171fda1194234902b09d21a3c116854f061e095a212c239018e1264036806b00d210fc88f904f22b24c6c14982e3126e109221fc239018e03c401c849900da01ac03484a10c5a081c41b87f1102a01d421f8929263640cc88a88cd224524a6036806922a2457481b88cd9fda045433cc597026915fe036806b296644222bec8ad0afa18b411c8201018e03c401c84990afe04540ec92468c5b196c466457f80da01a42bc90528afb080411b8239018e01b4035806922f6447c82781150afa0fdc202857f254915f606d80cb26c115e63df901a89970e7c194442583b20454078803900ba1fb43f787f3103623749228839121a04d410385a50b2e196c316838f0be9080611b8239018e03c406c80cb00da01ac0348021002e06d40df81b70402447c8278fab20ee076405581ad05760e9c2129281059a43c489f92c9045a0ba49704425804203640d683a700d201b4827806b223e456449a931b05264bac3f69193251a51149ff913e8403031c0df81b5047203c40368499019601ac034805d002e12844948425207e40cc7a4904520a602b405587bf09fe0aec80d904d206e24d4045850f26360a4c3f687f511ba21bc1008312884b06d40638239094206fc03680cb00d6005c2128f751f4a4452212c1d9018e04540da80210472128449481b7037e03c401c806d093201742528f951f5e1efc80d8f89126a4c6c149890525d61fb43f7836706c63e7c40d9445121a3e0404485790f7a23742be84cb0cf21092252c0cb002e) (ReplayFast.packedGroup 6 0x4c6c14982e30fda1fbc3fa924510de0c541c38f691ec615f4045841f28a63d5a1c3c2bb022a4c6c3f6881b0cee1fbc92287fb0072126402e802100460b3404d82bf036a06f41c3857d20c642cc9f49096870f420c83e944520ad08ce1188201023212740638043031a045424c80dd0196426c98d82e30fda206c45782390cee42e485786630f9215bc85e8759099508c61008119093a031c021849900ba08c42bf935303b203c401c811501b6009400b865b0cc6179c1c3823308ca13a42ae8423080208e433b8fb71f464e947c6440181e2036c065926b23d620dc3f9820925920fdc1988f8f1fda3db2119c1d9022a08cc9358837040e08240df83f71f524b2c7c343878cb6076407880db0196005c874823324d647ac41b87f3040e082496481b507ee02b4055855d06620b6c8694233847219dc7eb91a0846307640788201023212740638039022a126403583870cc6179c2ef85f1046208cc11c90e9223108ce32d80f10196005c9358837040e06d498542318cc6196c0ec80c7022a046403582311ee644640df9253047108c6331865b03b2031c08a8119093201ac02e8025002e119427484f708e610047f684231eee3dec7b58517083e16bc11c8a37103a20943dc88b10fb222a449084cd046608c448c85fd0f26244a200c1151efa44b412c93b104710e1e0ec80f100720374065806b0ad213a41c3840109ee3ff47be9127037e096428b841f0ff21ffc44b8839100a1332239c08501163dda200c0dd019615a4274856f00d6017488d8f7312ba1ddc0428259223a43ec3fc851f05ce23721c3c0dd019615bc2b4806b0a0a1dc488d42d98b0604d2100c119093e127406380390086063424c80cb00d6080416c80f1070e100489591170f7e11cc03a901b258a432a239c49f093a01ac88b8039022a126406e80d90fda1fbc40d8897248a08e4486867922521694238847509d213fc32c91250bee1332200c0f10932127424f805d0afe151c20087bf08e6170480d915288e74b2423945c1893200e408a87ef248a142433c440181e2127c24e8039022a126402e919f297e43dc03a822d0fda1fbc200881b09fe24348d4847101161f622a3c49d093e032c2a392c5233d15fe0ec80f1022a4c6c14982e30fda1fc440d9257121a11e423a93c28a8f07640788499093a127c08a805d0f7e151c80d915326360a4c17187ed0fe224dc93c881b08ea24322a3c0cb25890e1e24c849d093e00e408a806b0a8e0e1c7d38f791f6615f43df88170fe6406c98d8f8a870f127c24e8115093201ac1c3912b06ce445a1c3c1bf010a03c401c811500ba0e1c03a933b03b203c401c8115122a2434135826908e211d492a454781e2127c01c811500d601742bf854722560b3487b457f81e2127c0358f791ee20a4496487ed1036495c11c890d0cee3ec423c8fa129421f247da45478f7e03c424c849f007204540df85470afe01d43f687ef1036491448681350b4a160e2cb85f48aff406c86545478f7e03c424c849f0072045402e82cd070e4c6c239d01b21ad0e1e0df8039022a4aca166c08505990b6624c849d093e00e408a806d00d601748039091218a0b647b2808501d20d9c84382cd845a0b34964847128090d9e0748039004a005c01186a30afa119c132881509d20aec3fe890085b3032c16c92c5210d0b66035909100720a44116850908010b361168291010a03a496487ed1036495ca29815f08e6030413c42018be2179c32d8499093a127c0c68201073e0b641668367233d0b3624c849f01b6032c0358025002e11942748367225643141c381b5037e3ecc51280ab253a46a416694bf21ee022c28b88cf22810e1e0ec80f10072036c3b08207297e20d494e87fb04b23eca1b3c49920350b6601c80cb00d6009400b909f22c2454c87f80f103b211a47f6868f21ae0a44964822d0ec21fbc0da81bf107e3e2c96082568403179c24f849d09320804184806b052644ac8658fed222d08062f3849f093a126410086d3233d0806079803900ea1fbc92287ed0bbe179c24f849d031a045424c806b00ba08042be893712f2445c85b847505c65372100c0f3007201d43f692571036045403592df093e127488b90b721da0b8c486822d08f209e2021c119018e12640348067002e008c1008e6f022a0b64774849b0a2252bc771836703ce16bc2bf8ed1070e00fc0218e3d1f5a3a921c3c0670402126406380691cde045416c8ee90232144424d8ee306ce079c2d7857f1da2151c40e9245115a1b4c03380691cde04540358eb301b2032c2cb8135036a179c11484090bb20e1c7708365134915fe03380691cde01ac7598025002e0b8c07d92690dca26cc274846486cf22b4100806702320b64774849b1dc652bc0358eb300da01a477586650b060d9c4d583870f921f1c777838d0d5a1e2c36a8a4486cf0e3c52680671dd601a4737806b1d6601b41b283671dc21ecc49087c90f8e158c77786ad148a3fac36a4547915a0804033811905b23ba424d8ee3295e031c0348e6f022a01ac759806d0cee3b8411c8eeb0cca160c1c78a4d0f921f1c77786ad148a1b543c58feb071a23944d5892706ce1eca265c51f29bd0b6603382010932037406582d921e9109601f8085022a076412c80eb0ffa1fe493587db11ba09c40ae42d98cd222b2100c11909320374065806d093e))))) (q (q (q (ReplayFast.packedGroup 6 0x117439080ae862f005c24c8233004a0c5c23380dd0e26138218bc4fd04650b363fe87fb24d60e1c0af80c508e21092160c03f00ce01ac74582e3022a126402e8387103e4914160857d1d1109ce0ec809d018e045408c806b00ce017401f81bf01d616d421187fb0c5a0e1c75e82e31db508ce04e8043031a031c08a811909320374065806b00ce0174166823306ea09cc25381d9099615a427484fb062e3adc76a8e3f05c603dc0df85b50ff60e1a18bc49901ba032c2b484fb09d2076408a806700ba106402284750c560e3c18b80c50172147c1c387fb04b239244ae8e4a862f0374065856909f6019c18b80dd019615a427481d900d6019c02e81bf01d6109416c8ec11d620b9c4ae8ec288eb011420c806b00ce01742a385af08ea391c2128ebe8a8f076408a806b00ce057c40e87fb04b238e471d8e4705c6147426644cb831a0dd425381150cb6198c2f385470832011450481d900ce13a427d84cb017214742118e46899701ac033805d09963ac42128e3a8997076408a806b00ce03dc2118e390996391a2a3c1d900d6019c75b8ed51e060b8c07b85af0a3a49a2253c49900ce3f2c74f4273823202741198375059a010c0c680c7022a01ac033805d094e151c28b841f04e63adc74a8ed51de20b8c0ec80f71c6d09ce08a806b00ce017402282731d163a3c74982e303ca19dc1b29265103a511c92287d90f7a08b4746857f1d1109ce022811500d6019c02e81d904e63b4c758867706ca0bbc40e9265248a1f643de80eb045a3b1471d8ea30aff4c54464427383b2011408a81310932037406c806b00ce017407b82731d823ad43df83f905ca133420085a50b5e082475f865b298e17d2139c0f703b2045406e80cb00ba0b8c93c9265099a16dc3ed82730b5e39dc331856f10ee25fa2a3c49900d6019c02e8e991d763b6477a81d901ee0b8c1fc83651e2a100410492650cb6147c4ae8f16894f046404e823306ea0b34021818d018e045406d806b00ce017401184a71d323aec77f8ed903b2106402280f705c60e1c41487fb0fb21ef41168ecd1d52151c9f482b11d0a0e9c0db94148a8f0aec16893af1c8513360ec80f724d1129e08c8043013a08cc16680c70932129c77c8375031a019c33185e70be213340ec81e71d39133624c80db00ce008c26684e90e461c5415985471d3e200c74e454780d6019c2a38e511d81151e20f851700ce01742128e5d1c8e16bc73844cd8932037406580670ad628243b88f048997079c2d780f705c649a2239c06b00ce3b741718ec086eb129c04580850932019c72183179f963922119c119013a08cc03382cd0d360b8c021818d1f7e03dc0ec80c7022a01742398759062e3c0420c804506ea132c2008387040a1ef43ec81b5037e3b3c1168f0711923aaa265c06701165134789437584660b8c07b80db01b2019c010802307ee0fe477b84cb0112022c04394851d9e3c4c74382b9245e0fd4303873d06ea1f2a265c0671e02011420c81d90466045402e8387248a1ef4767857f02650e1e40e8387100d0c5e08c809d0466019c166869b05c6010c0c68fbf01ee0764063811501960174010801709361444316831707ee0fe477885c1040e06d40db8e81288a3b2404481bf0fbe3c1c27480ac862f0b8c07b81d900ce01740118209106e20ec200926b10de02240438677062e3b247408ef105764fa2239c119013a08cc03382cd0d360b8c021818d1f7e03dc0ec80c7022a017423984cb0c5a0824200839f1275132e11982e3031a3efc07b81d9022a03640338021099619dc1b2882324d6222441b93ad040a0e9c0da81b7035a3a1a265c0671e02011420c818d1f7e08cc77b839f03b20454033805d12761004102857f09963b3c3de880688e7019c04e82cd02321a6c021818d1f7e0fe4266851f0a22147478e84731ded1336033809d059a046434d8043031a3efc1fc83f7099a3c1c11982e301ee076406380d90196017401080170a8e126c3168ef10b82081c0da81b701563a0415d81ad288a0e9c76482350bfb4aa442e945a8b83076408a806700ba20dc200926b0112021c48a8ec91d02160e1ae93ea8a8f06347df83f904660b8c07b8fbd0f7e076408a849900ce01747808ef7083201142a38401100e1ef4767857f040e196c16c457f80ce00840da81b7288a3a1a2a3c947062224da16cc11524d223742d2881105b1133608c809d0466019c166869b05c6010c0c68fbf01ee0764063811500ba021401f81bf0802081c102862d07f23c0477b8419099623742128811088604d2265c0670a3e147478e84738f923c62200c837106649ac46e838788ea057a166c09d0086126411885791f7908ce03580671f763ada118c77509320374065856b0e46080606d80cb06590276021818d0232031c24c80cb002e12741008231013a43a485d82332606426a119c06b21d2423408a80dd01964c6c3f6881b047242e43318954813b08c41008119093a010c0c6849900d60274874908c813b08c41008119093a010c0c68499013a4d1c2bc90ba813b08c41008043031a04640638233013a03a40798f5a813b12641b384f709d2063408a80dd01960b3498d87ed103608e404e84011ece1d64331856e86cf03740659064813b4c6c3f787fb00720e1c04e42cd8072045424c805d1eb64284166836720fd100601c81150932) (ReplayFast.packedGroup 6 0x47b21ecc2eb07b11f8e07a87e2841714e410547bd80c61ef2461c1e3290d095601d8254915b147ca2748a3821e50e2426c2f9288120f608792bc907700fc9d742a585d60a9241ac0f71259207e28b892490330bb448d480580ca24622dac2450b69109602c8424862f0bdc18b4803860a505a239c1f708e509c635b82709003051ca3947ff809231d23fdc1f727391fe638491fc8fbf0bf48df47d589c613842c284290b451d86356853a8dcb069c30746d78c1a1e341e146d38a6216fc9dd469b8f0e0ef234cc21f0cd51a560d384008cf308ec142466791c61a4a330c3e3291518b612893de8b830bdc14545b79146000400693a68b6b0dc414445b384760a222bfc7630afb508c3dc4579a49a01da2b8c33b077d153e15e93188a8f14bc180870b0ead14ee882934c89f708d46fc44cb8c9a4ef2253c617094d12a68c2918f0dee44ea253c6250c462ba2105c49f04151296083833089470f0c16591f688ef11242238b5e86cf3ea4782803706cd11d682d875e88e704b4950443f845a0bbc13b442585961a8c211c23d04c910062c2860c87a31e3c21583b18d0e00ca1c3c42726950dd635d949886df090c2b8436781d24d9c03a43178d7a0a2a16cd38507e90b361d187c0858300e4079807484e7085c20842718f061e24916825985ee0a1a100c0870236077c92a41198f2619bca3f87b2818f19bc913409d8d5a527a021c06900ce027402181190402031c12c818d1ccd096624c806901ba032c12c856f031a1dc48144259893e01a40c69026818f0804034809d00860464063849900d60b0401c849f04e613a41388ef9206a41547a587bf2036096429d903884e309cc24c849d00d2037406582710ade43a43b8904a84e314241384273893203c424f803900d20374065806b004a005c2b48271206a415423387bf0d1e1a8c80d902d20720a4411692c90fde1fec41f827304ae4cbc7a542c1818e02740348067058238cc0df81ff040204c424c81d311963be473a42c180ce027403482010086046424c82c104e239d4530862d0f7e406c736850914c2019c034806b1cd61264012801708ce1a8c734828f12f50b06033806909320374065856f0ee239e2139c1bf0949080604e8119018e12641008273093a00e433186690cb601a406e80cb14a643a4811904920963d1c07881dd0ee24bdc2114273840202740218119093243a47294201813a010c08c849904e209cc53087bf040109ce24c8119013a09c40348043018e00e424f90550f7e01a40359035004a005c21f902d052208b480d903901e60b8ca58869f08ce1ba427485090d523d2c13c884d128109c60348e5f093a127c82342338f4a52b2118c22d0d310806a58869f0de504d63df86f2813b031c08c8043031a027418b8233026a080416680ef010a144429c849900ce15e436985e70bb208c41398e8f04e2079c1604271818e0464021809d04660c5c09a85e70bb2230c13842cd80d6019c02e94c91d823c5427782cc840304640638043013a08cc18b81350a2214e424c818d00d6019c10084771d163aec71c8ec10c5a022c3df82d920363ac216cc06700d6063474581d9022a008416c815f24d249ac1728661106e3ad410381b5036e511473e42d980ce01ac0c68e8b0b5e3afc16c82e505ce3ad43e48ec285b3076408a80cb00ba005c2008207036a3e92100c233040212642124201846608042ec92de840304640638043013a08cc18b813509320804138836f0a8a16bca588a3284e308cc24c8043031a027408c94c90f7e17d42ce8a2f149a11e42d985ab0f6629143d284a884631264012801709d214fc2a08467145e292c36b8479148908060638119008602741198317026a126401280170c5a28bc23c85af0b6616ac522838f0bea0804274854108ce292c36b8f20840304640638043013a08cc18b81350c5a0e3c52687b312562254490887b0b3a29144a180f903b2144421d811500ba283438f8a43040209c43ef840104620824a188311297909c61c78a4d0f66019c17182f108e63b7c35c84a88403031c08c8043013a08cc18b81350c5a28344a180f903b214440c681150262017418482310f4a09c4465820727ce20f410088c10eb2153a138c2e905de06dc1d889c9298226ac135897a846303e40ec851108024994104836507f504d624c818d00ce009400b813508ce08c49a385091c8908c600b8499004a119c27484690b2e04540358067007e08c41e88e8a8463005c24c802508ce13a4033805d059a4d1c74d4135831a045424c806b00ce0174012801706ea021401f82311e263af474d8517083e07640df80eb059a13a423285970bce17ac09a82d91022206c3ea8271122908c61ba8499031a0d9c274845d046200fc08a806b00ce0e1c2518e8a870f00fc04a81150932019c02e82cd1d1e3a64a2382e30a2e107c1c381e703be079474e8e7b1d26198c1c785f50b4a11d445094511d42257474f447580ce017401087fb0f7a026c74681b528890e1e02e82cd007e0254042811500ce0084932838706ca1fec3de8e9301363a340da94451c690b3601f8085022a076407582cd04b10dd624c90e906e911c633185f70cb10dd624c818d00ce3a6c72283751db615e478d43758932019c7898517011601ac75e811505c613342d285af06ea10962f386d286eb032c00b838f0bea)) (q (ReplayFast.packedGroup 6 0x23942104e4d9c9a2eba7d3cfa7286531fe63f871b18a93e9e1278f6c9c2b385438d8db291ef23dc7d34fd592460b12470c8e10f713f2e5d68e4d8ce21e5c0a38e4d06b117f617085fc9f873aac3e64f7386763db2757c2932729238647089a89b97372c7b98e5d06763f0c40081471d5e0d6412794331c853f0e6e58f73243e38226e5d21f1cba37946e587951bc219c45f88e3f16fd3efe38d8da89d2b06340e94e5d8c3a3dcc19d921f1002051c1ac824f1dca39743cb86ff0ac626a474a4fbd834e15c419d8fa30f8e219a751c74724023a8c0724fbb8892111c6a84475862211d44d44fb784a22e2a7b0c8e70ac6225448383fb1ec21d7a761c02d1d853e2e1858f8b05893ed65b9861917153ec648d8f850cb13ebe05381d29f5b093c1a94e5d8c3a39727d5c61d1cb53e9e33886fc9f4b3e844d44fa3a8ba39e27d0c86911cd3e7e0a280a703a13e5630e86151ba53e3618791b51ed60fea7c5c8e31351307e1888c1e9f1319d43cd87291f0f09bc3584f85a41a14d448d4f818ca213543074b5f8a5a19622adc52f16be139a2a9c5530ab53dee1f6920d06024f727a1c1a71e853dde73c83c3005a3dda7bcd383092d3dde018859504911a0601886809eeb0c1492d4f71834e3dc2769ced31ee7069c19d8f71a3ee3db60a383589da71c7c7694f6b8fce224a7b2c3e127ba3d941594f57878e3d5c1614f698c5631d2769ced31b513d9607183011ec93d9e188857e9ecb4e6c32c87d09ec71e943e64f618e4e53127adc30f061a2d5a7abc29b27b93d562c68a149e97010c5004f49a8461d8a7a3c39f23e13c762c6878e9e330e5c9124f17829e098c1ac4f158e4e31d2789c30f0ebd116e22d86a69e2306349f04f0d8c4636ea75ac3e11d693c2e29684e0946719ec5194e9983263a62784d33502653c1e18282849467121c5194f03a36a31a26d4cda91ba13c060e681d101fe02ba6e8cdd10c3e18546cb4dd19b3218646e84eff8cf64fea77ecd4b0c3e357a163c095058d3be6326942a9def010c4f74ef5a40a48a2704c61d0c2e3822779c30b07f53bc630b8d288d0300b42ca86809dcb18546ed4ee1891e1b3a76fc08f005239e276dc2ef06ca03cc9874ed39da60cec0a986a506b13b660a4921328c2074276ac52d0a5e31d2769c33b02a60d542d18ebf06b2161c2c4825d04c600cc065818d03a63b3e38f80ae9d9b19d439486fc9d9707bc0e64ec9877a104c17a810106590f06047809107813b161a380331d87068c73c4ec18f2e3ae21a3c347069200ca75fc08f270d3ad61e083bf01221e1c75a4ebd81c603441964ebb87c2104275cc61f0c2a315275bc30f07f53ad61f0920307823ac618087cc9d5f1e543cb8c6e9cf70d041f587a91cf60e42755c3bd0ff21e3a754c3e10f9d3a9e21484e08d030d1c340878e9d47086c2094ea18da21b3474fc533091d219663b861918ad0b16432889107f6100c1e381ff077a074c14d809505893a761878865112246bc164829b012a0ef40e983c703fe0ffa74cc1ff03993a5e1a083eb077d3a5630a8dd687a31e941e84e938c42187c57844e588521392746c61f0c2a36ba743c6210c2a2c3a6d5c61f0c2a36aa742ce850c3218546de4e859c12187c6d94e838f5a3a06343878e9cfb39f4704861b163939f630a8621162539ee1b783bc9ce31e243c28e709cf30f0c1df82ff056539de73b8d090c3234a273bc6150c3e341a73acdb50c323802739cac50c2a2b1a738c2810da939be21d85a29cdb34dc3108ad09cd71eac3c74e699cd22bd430f8b1c9cd3189c3108dbc9ccb399430f862115d9399e7338d090c4e2b1a733c61f0c422b02732cdb50c4e2c52730c58500b201542d14dd59baa18646ce4e5f9bba2fc43168b7e9cbb317c30a8c609cb72fbc30a8bf09cb3396430a861b15f139666e8862115ed394e3f287b29ca30d041e24e4fa85e51d2726c24f0f69392e2bb85751bf52c2e3128b0a9c8f185c3118daa9c8b085c0e94e438c2e18747024b0b8c2e18745854e4180b211a271fc2510f6936a630b86230c3a36a271dcf370b5e3cf271cc5af1e4538de2ba87e08d5f11e435741a983520fbc988860c9c6b187455146af8f66249c47786ae9c6719bc3c987b49bff1eb41c64df98aba19aa63ac79f0f9502c602880b096bf10d46ff4aeb95d62d7c573861f15f12d7e31086271b312bae311861d0c4a2baa574c0510159299658186271b45298668286271585296636f86ce94a7148c2704a3787d61ea43e74a338f561b2a34dc69b0f9d289602189f2942b1e9c3c74a0d8f421b52504c7ab0da92576188895c82a3117c0a848f791ee238ca3a49e987921d9a4f2c0431409275e02189d693c70424040455b8ab603924e2c58d006526de95887b29367083407249a5886e139a4cec5390eb9262e3d2867b0da925fe3d286d492f31e4c9e9913692d304342b7495f821e0cc24aed149213219748a5495b80660d244aac58f0f1d254644a83fa9293008c06d82b8928f19d43c0494188f21aba380c8f911ee1c0249dc6d50d9a1b8424747678ece46e249cc06124d924d60218950925b010c4f44925897e2492494c24305fa0ae2492c4b10d9d246e3cf87ce9233080c6a4491583d608a20ccc2e5033124060fd939090af078442b48cf81ea529a225c41b0895233607d93f69197018ca2448c983ce) (q (ReplayFast.packedGroup 6 0xc42738fd69247185c3118c54858b0cec162835f1ee2200438d8a3112462d6630b86231b5d248e30b871b0eb2248c3118c7f0f2e2e3c5b8492397ca2ebc224892294631c6c4008f710afa1c6c5188b3d0c3231443cb8b8f16dd2cf630c8be294632fbc62f8797171e2df24d3c6191a09248e3cb8e4e91ef1eb436642c586be3dc416287248ccf376430c8da08afb367c30c8dd6858b15f440086670c2e384463e8c05058a34b2333c801039215f476f861711ee199c0ba8c07171e2e42333c6171c9a185c1f782c5134e248c3c887930cce31ec3218e5d0496390a491cb8f16790b1618782c491ef185c5e58c330f2e2e3c5ac457d8afa37c468d8bf7061e2fdc68d880118ce0b168dc8923028e0b122becedf03920fbc4008e1511ee190c94593751cba1c9c1e38d110afa31a45148a310ecd15f6187857d0ebd34464ec8e9c91ef38540e488f702ea2e3c5c248f791ee1e447d348f790020fbc0e48ec31dbe3ddc34a878f1f860f1c1f68d11061e23dc4d08ea31c6e191c2738e530b9a319421d81189a231a543c783ef1a2227643ca8ea31c6e393c32384e70876173270ac8011f950d7e19d835e9bf7112473d4c8187c2104c3b487cc947f18f443349418e5225024d2c3e126e90d7e1af894d8bbe072223ac25108e90f7e7d082c887bb0e8420843bf834e0efc1ee83df121f3b7c0e481a71cf247fc01180e509aa18ec372435f9ee20d7c90f85ed8bda185c30c8da28bdb376c3118db286bf0fbc0e48edf0bda0d7c10f83e10822104c1de82f50566008c12586990c8e039405086018312074a1afc90f0c2e15dc5fd8df31a3e19c430087910f521e9438d8c6b1bde0d7c6fa46019be619c468f8a2b17f60fbc7b881c91d863b7c7bb86950e363f0c3c78ea31bea0f1c1f68647061e0fec4d2888f0b9a158c300490f89d23dc46978e131bb630246fd86710aea25343c887a90f4a38546408e0f06bf0c3c394875f120e2424487891311da2254358835f07f525367b88a3f07de07247618edf1c323ddc34a8fc30f1e0fb471b8ec523c23db22f6cf7103923b0c76f879f1eee1a544a685ed1dee185c496494d8f3e25321f7c3ef033e0efa751ce5d1d3b092c74bc2190cd539ee2238d589cd74f2c3e54e5d87da0ef418087d09ca707240cf824b0d0e3b140538e430c8e083c4d281d300ae1732721c7cb0cd61d4c10745778aee15ec6e74a31849628c271bc42b086e173270cc14f014e31de10c81d2929b1e3c0cf8f711dbe07247bd894d06b24784132801f00b2173476a84e6929b092c0a781c50cd6191c2f689a526b2173234ac19f0f0a1654012842b086a17341f68eb107791736125850b038e0284335864701c9092e2af855501c9072619d824b02a60d648fb819f049e072463b8ed30d2a380430c8db51816487c70d871b0b9a3864698894d1d3931de19d8c7704961a5471b4c7786762004729824b1c860724769861502a617646958c030cce1ecc63b8b8c9ca7092c2c28fbc9c87072490f8ed30676092c0a9835923ee069c30a8e0a83930cec0e44e3fa40210526fbc6191b7131b63d5878f07631a141d84b8b834e0efa2adc797171d0726636855b171617dc6fb8c0f0392054c1ac91f7033e2e5c2e68d3318ee1ee271bc15306b247dc0cf85cc9bef092c636867102a6372e1ac8c01849e1082229c4530b452e2e2ad8c011716381434a8dca980317640e44b8b98da156c1258695180237dc3ca8b8f1715381e02c84671ba300c41324c6d8ab6487c125815306b247dc0d3819f049e304c71085cd17363e2c69b4b8f8ce238fa210c4210d251a560d383bf0b0a1a543e38fa28ab7092c0a9835923ee067c0d385cd0c2a156c0a9835923ee069c127880118da30146968b8f18fa46e463bc30b1fa931b62ec94330ccf1e543cb8c6c8ab7054c1ac91f7034e067c2ad85cd9eca0f8411e83bc8ab7487c0a9835923ee069c2ad86151c25156e338921f02a60d648fb81a7049e185430f8d2f181238543338e9c8aa738dc46f436f90c6223a156c58d0d0a39aa125ced30392092c1568ddd1da60dbc75a81a70aa50dbe769836f0aa7185c700436f9a620cec52181a71d2e15c41e18c83078e0fbc3b3862303fe36d40e78f8101425042156c1c91da60ab475a81a71f290ab61258ed30392187468b8bf30c3e3e546cd81a71d2e318c8dc892b112a15c438d83c71d6e37aa125c1c9243e3b4c6f68ed3243e187470d41c99b9639747ec836f0f4e3aa432a8eb5033e023c1f0939b1df23b4c19d8f6527ba156c7558023047a0ab42e68ea306b239ec0e481c508261c94969824b0a16303c5cb8c85087609443cb943086df0dbc72e8dcb1df2154c50ec6171801154e1b78fd91b963be472e8a1d0aa6390c9ee829b0c2e36a438d8e071f6e3e9250ecef90aa60fac1e38a1d1f7e185c7034a1d861e185c63b88f78f2e394a2a9cef91de10dbe6e58ef91cba378450e8a1f1ba236a4125c3e127363ad40cf87a71d52195475187271df2487c769833b1eca4f742ad8eab047a092c156829b06de172c1ac875711ee1b440e4843b0de6154c2854fa59f4a46ba6e8ce5d1a2a2fc46f08fd91b963be47ee93dd0536374438d8de3061e2dfc1288fa505853f7668a8ef9078e0fac63087971b521c6c6f18fdb861e394a7eccdcb1df2397490f8e091bc93f5e21d850a8843) (ReplayFast.packedGroup 6 0x158c135806b00ce26cc12789a90e922922119c26b04661b6c5124233846609ae1358a4d008617cc4f9426b9496291408e87270f261ecc49387e704d6276c188875e84d7292c5228793023a1ecc48f8871124e1f9c4778727200a26aca6786b10efe0da41e3839f081e0c243af411da01a0e44525806b0f62047452287930f662484493891f11de21c433089ab299e09ac3948a4906c20da419b89c907c2444c38986ea86c3292c3948a49072219844d583c7273628bc38b8a4b01b6032c036806b00d20cb44ca830d21fa40bc35585ab06c2244a135c661299e2914035912f0d621bac33a871314910476525804313e601ac03686cf0db6290c1c8894300ce01744bf87a50cc219b43c5868313561f345248797078e0f843d987b51c9e27244a48921124e247c1278253066e1f9c438835306d2244c7c88407080a0a3c13582911f8a107408e8e8f0afe1d7c3de81d901f24dba1c8c06b00da1cbc4c58a430d9e292c02189f30dc22934805839113551cbe52589db0622032c06d8331128629148088ed71ed2293437887930f66249c3f3872e9daf3b5c806ca4d1ed33da41c74ed7948a292c06580db066201ac4ed831122061ca45248a4b13b6291402189f3201a1c4c521472f80860c44808806d00d2019c02e826d2026451c76b903722be12fc0c684bd0e5e456484e915101ea076401e9234a0271ab43af501180da01ac8b1915d0d5a4402806c7b100da019c34781190dd63d9c21d85390989402e52589db0622032c06d83310d1e1ec4035835d2016292480694cf0dd64402806c06d00d61a0c4bf500b8f2e276c72c806d00d6019ca198729049e29144d9897f0f16401e0c48358872301b403580690f5a401c36a878b07220f1c3dc892b0cc2225444689daa00f1c9c72c89db200b0e4ca544e598f720c44a124e158d8e3852466c2e711990f660f083d896172c2c72c48a38966228a41dc0eb1075400e03194d09fff0bcc930493f80c624fa7fec06124c93fe60eb921c9feb076c9d54ff380c2456a7f8c4a1007a01da425c84b0fe601d40028278919f233c24f91eb121a004400193a69fdf021ca6d4fed809a488a7f5c321063603927f3c685091d3f8e3cf87cb060e246a7a4c7a50eaa1f32648cf490f6526be4d78fe693633d9c5a149af873e3f9c7f186630bce319c4d78fed0aaa3fba4d7cc91136226bc7f583e707ca092c7f7c62318b53fb664889b1135e3fb47ea810f08293fb620693a30fa13fae3d287cd0f9e10343aa864925a53f9e2f88c9518723f8c29c85e70bbe319c63987950f66249c3f3862318b615746498fe5a36a1c8c5da4fe38bce319c648866b0c7a185c63e4c91992217c464a4fe1821a4a42648cc910cca1f3c11283c718723f7e0ff8bfc9fbb093c34b4c91844a30e43d28c910f3e32547ee8c930e3a2ed40ff9229125622549538b429fbb1e7c64a822518721e94648879103fe1ecc490892b0ac622541e98bb50e421c8c645942118b604649ab8c4b0892179463343ff861e0ffa3a2c74525353f662078fd785f650f27eac3e707ca03927e5c63d0cd53f0e04780930c213efe1e483fa9e3b1e143c3812e82770d1c019813b0346163c78e4fbd81fa02ba4d3c9a71a0e188c689419981da06627dbc8290fdd3bf677e861d0c4635420a0c347028138362308e0c828346dc0a080329e3b059409747af8f5e3c7272ec2631cb93e9e15082c2934f185c4d34fa1857a0fea7cac4550b0e168a7c5cf8b19aa186465d4f8b8c2a187c65c4dbd9b7a379430f8da29b7b18743118dbc9dbf024c76f4f7b834604fc0e84b499692188c5a54bcd979218745e64f778c3a187c6824bcb834a2f2a15ac2f505693b864d28ee09ecb038c7b24f7181be49427b2c0d106513bde19d83549de307d49174edf885200ca769c11502bd3b4637b82a69d9310d426f4ec58aba28f2761c303050d3ade29884909d6b16bca6d4eb1867251e2439c4a110e53a968078e909d47164c0d28ea31e161842751c60b0c1a13840d291e29d3b068430641418282068c0978e7b82f6073272ed1c11c86397271bc7ad1c6e1e3a72ec13f06a923a647486fc9ca7109c72149b393663a9486890c692ab1ebc4aa4e4d827e00ca721c33d067e00ca706c4551c1938de1a18e369a23014c96649b39a2226ca71bc3450065386602189709c2b0c141434e1180c64642706c1531baf492c1ac833d0065344614a828f1d6532060a9835a841b068410681cc98ff3bb48a68293221d31ee0e981d1041a48ba619c7af2455301e0a3835a980b0e8c1ad49b3a1f2434476845b780ca16da10ac21513652fbe0e7818503a12f2e2c9860c975f0bec1984b9190ce1b945b8c59109c128c63cb8b8f16c126963d586cc931b19c49ab46fb8086263234ac1a70c21173686790e70dee437a2afc42709250efe2ac856528510d7e33886fa858b0b142f381c8858b0b14518855f058a0d7c39281c9043e0f8419d8fb91d860efc4d28eb50d2a3f0c3c88413077a0bd41f7832d0196089c159803123ba173421d8b710f4a046430b8e0c96e32fdc5c18251286128c60e4821f14621e1c640455f86760b142af8a3183923ee410f83ef07c20ef4209831f0eea0acc34c80232415157e7b882c506be1c9476181c91f72087c4d28eb507c21a541de84131f860bd41968ec90f220acc068855f1c9e)))) (q (q (ReplayFast.packedGroup 6 0x3cac11d80fb115e22ec47f927711a6147c032849f0aa218bc354946928b23cb4181945b1e6607947918289205f0ddc798462f893e147c48192dd08fe433c79c862f205e3cf242fc6f727f2217c46c90bca1f719e479450f985da0a9ca0c873282cf059c1c550f7a01a43d61b98f308e634964792432f876a034417f82cb09460cbc37a874f0eb21cc47a050f381124482878c35d21873cb4302d3eb1e49049602c81d503ba076c0ec81d71e7a3ccc7918f250a4e198c2e18069011e049432c93f30f8e18141be91e121853e1e13d91c924ae00047c344c189823cfa876c28f05263cfc7948e3121d2130479d50e9a1be439e71890e5831e3cc286fc0fb05e20a4c86ec49f0ec13a9e27b8ea692f7145c2888f391e76024c4bd50db89ee3cd286cc60723e5435e171806323d2203491b822b046a234c15d8f2d0e664fa48fd86f5076a39e286ac1e903c23cf43038f24a0b300040059058a1a71aec79f502f8a22434c47f88af24ee22ec23e8a25083213a48178f34a1a70b9c3ad85110e6d40be81786071e4a077c868d0c91e45433e00682e70eb603ec2888065101e4b6c460861f0aa14336a348f2ca1970a5479450c983023cc2863c7c91e81430e21580328d731ab420c851f09011ace35c86b29ea312bc1ba409f813e074a027c71b009d26ee7a889baa02b17142dd878e8b97172c2e7922c840b03c410244f1a18640542788f3aa18713d42758f389e4303d49938f209c2b14cc70a86c70062125a859c0892165430629088dca17f016423548bd89d63c8437b88bd1162133a790c4eb1e4142f61769412a063004423d4f8fa1ca443c1488eec9d67442c845910d20624424759851306c13df61e181f5077939267c78f7d1c913fa630e862114e1398e7fb8e6305263fa285cc12b03592a0e5ea8625150542de24f849b1e0942d631286271b393f460a38ebe9f07023c049860f1e9a0234015801923a63f442854f4fa372481c8d94a3b8542024c0468091011e025c7c18f4f099206544e94a0b9476283c30a8a0a9477186430f8a3aa1670bac7fe50b181260244a4b48e98f0e1e2c36548619f4e0a844748860a15f0a843f549658a2e2592853c0d501a617ec1fa45a18b4211a284fc091011e4cc284ec80525f6230a740c7a51d01426e84d8ab50c3a2ac284dc6210c4a331a809c02f0b223a3630890130c1539ce68a862115852c76581861d16393816310861d15f534a673986210c3634a26fbce8d1bee3812056c10101593a1e7438b190c36381284cc64d25d13e168f28ef700aa3e1284bc71d0bf5425611285f491e303d49d447e98c0e475a2c0c7e911e100562c080149fb3490c3484f878fda01d2504c65526fd26964d28a09090e1bca7c2c2ab055e0992755c79b1f0d1fee1d083e11f0a246c7ec920c87770eec3fd8eaa9fb33f6475d5091a3be2832847c2a11f4942361819233050a09141a9508784a226a2842c30324b510d621a860309cd420e12482b2932326441fd50798f1e1b549169078a0fb00749a0507986060dec14250778b7e477a839c25111c13f5e29a8fd689b31364372506b8f4e195c3e750658f4a1d24366436984de0da2756d06521823ab2832d06505260a4486c5065a19a0a54880506388d61794233505d96660c445fc505780be03cc170880aa057409414a902a9f7b106c267949d089901260248fbc947b014451e5045a85e51da7a8d057208a3d4282dc76d0a8d415e0df8f50a0a7135c21c47618a3e1d82828c3010571413e3cd826f04d5413629284948fd746cc1e487eaa09343948a6828f221d411e7ea87ce9ebb449c8d186ad23553d467ae81b71ea141160de905c93ff1bdc4ff495992b203927bec2931ef940fe1a88414a04b00ec8125039807601da81bc293109540d6145828706f248b2819c815027140be2969490a05b09248fd502ba58e0c4a814c7b10de5409e3518134a04b0a5403a5023806e01da80dc7970f2a310280cc0cd01c215aa753c5231d4d405e0d69011803640421d7c337075d404e0fb81ac885b3cbc794842d1e5940460178466a01b090c17e8284a01714ac2178496a00f4c1c19c839300aa0d52009c00d002647a2785c4291e150db6030806306d9401626c86109f8b18f43064f79860a0a2a7b4c14d06b53c86287854c9daf390c019813d06a905c61ca87a9067239641f18171071539661c99224949b0e4c9bd4a4b80b23b7a524c64d274129160f581ac94871c6c517c7230655289607d930093e7017c96c49dba45a0a224e4c6c326f126ae77b91fa932b16d424b8f7900620de4144497b8212019c0fe926292a7024417e80e49293145c20f847a9287079c99c48678f0e1e140d393cf10cd1cbe02189ec8dff1c2c27046e78c42187c4a946e18c3a1ac6310895686d30cdc1b446ab893a467a330c87b075908ce3d3806d00d2162c32685d2823b25ec08e8233149a010c4f986e7059a08cc3cf8a4c8aff0cec1c8d00723c90d862d788ce84d70cdc1e48368846708cc52287930dfe047438e811d0ac608cc52289950c5a1c645214233823a010c4f986df1e41047602189f3023a17cc526411d823a26ac1198a4a823b292c135811d0e4e01ac03494b706721eb4526838d072639644ed42338466290c08e87270f2e1ecc49387e70ebe0c444ed839f1496047439387b3124e1f9c3af83091242) (ReplayFast.packedGroup 6 0x3cca039d0e500e505b628f8f4080e7075406f8e311e7e01cca2c828728d20a2c79492051e5a0d7414a91211e8202241768f2f1e463cc487f83732596119479d8f2722b203d40f594091ff901ce79f8e3100be075406680df0d521af436186c11e823cdc28f80731e4607e40f981ed1e663c9479382f3010e03c49d48807101a3cd493f88d30e6e1d640b68285201a08ac79682a505760c341968f2e82db0364069828122420dfc0b6911f1e5101ce79f86bd1e821b0c79b851f1c6248740398f3d03fa07c487b521d9c62033406f828504763ca414a8f2f26c243fe7188f31052a3cbc205840521ef119479340739e6e16bc7a086a903aa0d740b08825115243fc2408073001a00447fe82f305da43dc799520b81be481e8a58286a0cf153c83352059e520a54833cf3f20ce3cba901c51f0a42145428d8f371e7a3cec79c84b120ed3ffe7ff8f2ea1ff16bc23f43d987b23cb281cc4bf26253fce1ae85cb81be43fc14244659e7e38c40788f3303aa033406f805f0b960d7433c8285201a0a2c794801d0062091c1228f2d0d521b0c36086bd052a1e3c79b8f411e5e147c89693a90fe23cd481c8499093e3cec2ce877708ca2656391832c8b973cfc71880f11e66038406f91f31e520a547978f3120ce3d041798ff31e6e1b0c1439469132a3cb42d285cb01123cf42908938a0cf038406680df0eda1af4833936a9fe70754179851f1fe616bc79e81f71e4a50248ffc0871ff93fce7f98939011247f60068f2d09021aa4a3451f39e7e38c40788f3301be08ec33c949528b23cdc3d686bd1e820bcc28f88091e4a07dc3e951eda04a3ca28eed00d01123cb28e4c2cb0659202608d808703aa037c40447d986ba0a121f4d23107d250da301c6c31e7d05661218f2d011208ec7948f2323920c0c2d78f3d03fa08ac35491cb1e82147c3ec86031e72056479d941d021e3c9c79782951261180e0688243048a1a1c0188e810c06507c21a47d99e523c8c2d78f3d045600a401180e50a4e14b479d8f3921ce056620f806500764b743f188a102b21f628e5d14b0b4a00c48df915f1e6d47261218f2d04763ca42d280310052008c1768f4122aa476c79e85af1e6e1b1c8dfc533092d45561768f4105c23cbc8a59154a35f07e40b750f7a1ee3cb28d5c2e505e63cbc7a0810f0a524bb28d4d00d1e59469e0ae81d9031a3c9a8c9c2f728c60a2c8908f289f8f00240ae40fb8d5203ec79d82fd1e5a0bdc79783051e82018416f80e3019e516c89688d324ee1cdc39c87590dee3cfc79c86c31e6e11fc24084990832436c2b540fb85fa3cb404482f71e5e0c147a0806105be03ec28a875b1f8d43be7a0875b0a2a03ec35482df01c6169424391931e4601840f291a31e560bf479690ef28b5468e0f2806106ca467c93c92871092003c13e519f8012002c9a25199860643a479551938916499a8c8c089046a08c4a468f2905264c14718518585be0bdc17c8f2b1e6608d41b2918184fa2084a4146399e82038c06785150a3e148428d8f3b1e6e3cf479c848b090e46043418711283e18e42b751818c9a47ca499c9331e7d2cbe16e82bd052a2cba8bec3f911ba20cc406888906ba0ddc9d6931f1e460e9c7928ffd040a044c897517983b2076c8b3cf2322c70e04799515f8b5e456e3e48f3ca2ab041c718810b1e4e043c79d80e7019e4554795915b22b20a1a8adc0e7020e38c40878f3b02163c9c8aa8f2b019e457c79b915b050d457e0858f27020e38c40ec808900be043c79d80e7093e233c2d790391e7a1fb43f888dd225a0bb48638f32a2b7039c0838e31021e3cec0858f2722aa3cac12282470062034480a8496a2b3143c28885131e723cdc79e85cb2015455604481d905d20a4449889750a26145479990c71e79454e17082bd20564b5c95451518b4a16bc881514f83ce07747918f2702f218bc718514b8d7a3cfa8a3c51323954516798925d1e5112e625c8f3ea283003c13c513f80ce041c07251358eb20caa899c49f0cc63cea898c3a7225f06d40d6512d81120bac93c512985c60ba479792f51e59449e288850f0a2a3cdc79c8f4121a6402a892c4b31e7d44861488f3106ee3caa88fc42b27f94476035902500ea3ca401a823b007a00cc2158f34a233079488bcf31222b0ddc79151138eb6431a4a4c17f1e4518be86780651e5e03ec14a803b00f21fb444f92570c5e3cac171822d21be09dc7a0835d0a6a14bc79e8f39289625240f381e30b4a3c8c9f98f248c5f433c79780fb052a00ec03c87f711821fd443787ed113e18bc354910f1e8214d42978f3d1e7225242d7817b1e45443e797829501f60b9c3ad9469062a443615e8f2c8c5f143407d92dd1e7214bc7a0875b0aa318bc2a84859820a507471890cf052a00ec87e431784fe0914121823b05ba0ef418b810b08124d8218bc24304761c5c391824507860b74796827f05021aa4018802d005201ac0e981af0bee0c5c79d810f25a6294c4ac8f3d1e72192c294816f1e823c8c37b85af28ad0c5e121802d1e4e1c8439182bb1e5a0a0435483a70456144407c83171e820bb442c8499093641f479a4317848608ec16e8281062e3cfa884c4051e61216603280892552216493f9277100e11fc0ec85a5220705bc79150ff847609141ac497b8a3a25ec79e50fd81ea01e2867c49f11ff062c71848afa1d2)) (q (ReplayFast.packedGroup 6 0x19413a880f115223743f6849f0a9515e60328275101e22a446e87ed093e1aa42a5d4a5120512e617b832d0a2214b41cd8f3925ba229c46982cf1e5a0bb4257c6f70e711196796822b07d30bb4768439b8d520fa479582f70b820cc419687210dd60e6c79843e98d52144413a806500e61ab47a0853505f61d5c3e486f51e660f1497880e51e5a023c11a88571e490f1617780691e4607941b28a1107ee0f5c442888724d63f1c40541f18c063caa0eac7c91e6505a692084fa80e7439c0b48499078a3cec13a81f11e6e01cc79580e109423cd479f937927761b4c35486bb0b4a171c79e8f411e4610fc17891a31fde3ccc0fa8f2482d30f1479d827503e23cdc0398f2b02d21454289850f1e823cf479c81fb03fa07dc2178f231e663c941b281d51c6249648f58f3f0fe63d447f88f3483ab0f1479d81690a1e3ce42898f3d03e23cdc25b907682d3439c1e28f3b04ea01cc7958169010e00040048f2503e607d47918f330af219da0b4cf3f07d23c9c1e28f3b04ea07c479b80731e5603842328f410d764de479a816905de0ba41718f331e5a3cbc0fe905b1e7a3fc4278865d25a105a60f88f3708ca3d0435d83c51e7609d40b480731e56075497782931e5e3cc43b684b524e911961e28f3b04ea07c479b80731e56018c0ea80e105e249e43f88ff100ee3cd40018427095e123c2d29269089b171c79143e9878a3cec13a80731e5607540f681eb03de20d4791427581ea03e4232426d83163c9a0b4c6a903e23cdc1368e310972062c79381f11e6e0f1479d80731e5603842488495148e109c21885a51e72142c045942702d23c8c49f8f3303ea07f479286131e7a17fc6a7426d8d5207c479b83c51e7601cc795806303aa0384136854b0922291c20b84271e723cd40459427007a49e496d889d0eb211347988f3f0d1e04d2136c0731e560bbc13a826d1e6620241f4483da6f23cfa2a5c1f10a8f3cdc1ecc4b51e7d07c61e28f3b00e63cac03181d50a2207c479181f903e607ec0f68f331e4a3cf479382ef010e197407c92791016237493b8887117620f4718849f228e152c3ac891d14d63d0481386a91e7e12f479a803d09e227cc2a3826f07b1409e23e84191e7e3ffe25e8f3494d70f1479d883d1c62127c0398f2b00c607c479181ed1e4e03e428881f31e4a021c0ea81f91e660bbc93c87f124ee1ab44a4c077000e11f248ec0731e5607c479181f91e660bbc0ea81f31e4a021c1e28f3b03da3c9c07c81fb1e7a018c41e8e31093e451c3ac851124f249dc48e853b08fa0a4420c8f291e623cfc8138f34923b0f1479d81f11e4607b479380f903e63c9404381d500e63cac03181f91e660bbc0fd8f3d107a38c424f91470eb21aa479f891b0de118d632e8634907b07c44a4473189364d720f8c3c51e7614440398f2b03aa07c479380f90e6216bc79e81fd03ee20d67998f2528120bbc1b291fe8e630f1479d81f11e4e144407c88cf21cd07c61e28f3b0a2201cc795818b03d607c40f78e311e4a3cf479980f50b5e247221fc51d107a3cda1e2d0e700e63cac03181d51e7e0f1479981ef03f207d40fe8f271e463c94a048f3d01e2021c21f87311e6e20f441a91eb121a3cc42d293a5070e3cbc79a82e3052621ae01e925e906b3cfc1e28f3303fa3cf40fc8f2303ea50240f78f2701e210fc3988f37107a3c9404380731e56018c0ea87f325923ca441a880a907b148428c8f41107a3ce241ac0731e56037c17482e314d51cc61e28f3303ea3c9404381ef1e4e03c40fe8f3d03f23c8ca048f3f00e63cac0ea80df0a3a16bc11c8e111d6a47ac79782e90fe63cb496488ff1e5110fe24c84bb09663cd479b803d0af208e21e2cf3f00e63cac0ea80e1019a037c17783c51e4607cc0fd81ed1e4a3cf4793808701e210fc79787770e6221ac41982090cb620d2435c0731e56018c0ea944b11ba3ce4290851d1e823cdc259883d885e0dd2398c3f7259510fe1e28f2303da3c9c07881f31e4a021c0fd8f3d1e7e01cc79581d501c2033414983f9087e082432d8731106b12fc2b7473180e63cac177806303aa1d643b588351e824304435443f878a3c8c0f68f2701e207cc792808703f63cf40398f2b05de018c0ea883310722374425851d0d521cc479b43c580e63cac1b282ef1e7e037c21f83c51e4e03c472b90611e5e3ca416b883c887f01cc795836505de3cfc0ea80df10462224920843f05263cbc9658ff387ee0f5a21fc0731e560d9479f81d501be25d421f923b01e63ca4535cf2d1e5e23fe165883c9013493403d424984920ae2398c5191e7212c452345cb81ee03cc232c8ff1e4d0f160f681eb07890fa60fc81f5078b1cc4791407380e640bc2e54073a1ca01ca1bfd0f51e65084e361828680e73c8c718837f1e4e07bc79981f11e7a07ac79280df00e60a1c142920b0d520d747a092590a420bcc41188091112234c0798ffe80e73c9c0f78f3303d63c9403980e101be0364069824504863cb41e283ab042608545a6862114d50dfe718807301e20dfc7a0920b0476090c7948f2d007601d43f687f5103621bc1f490671e650fa60ea81f5239650240af437f9c6203c40ea92031fe60dfc000800300763ff479482e705da47cc79783e91e590dfe0398ff301e207541bf80750012519a1bfc05f00e607540788ff3257e497c79282f303ea) (q (ReplayFast.packedGroup 6 0x3cac1b28f331e6202f405a81e703b2077c79e8f271e4a14c4203812b025a4fac4268f2d1e5e08d4149827924ae1fb4362807a817b4324791852103e23cac79883651e66439471880bd0c721aa41ae8061016e00bc00d8021004e01cc41a815f1e5e24442028f3b07ea09d43d2834706320a4479f8f290d6a1aec3c78f41025a3c94043880d11a61ce437a84a2863300bc013802100364324791852106ca3ccc05b86390d5202f48728e31106a0d740398f3102be3cbc20283f5068e244479d827500c243cc79693eb1e4a04bc043858f23d24bbc406822d0932234c794832f091d057e8648f2321ca38c405e86390d5202dc089802f0b960a4c18c8533109647ac0af85a5091e126482c92ee863302dc2e580bd0c721aa48728e31052643cc79690c91e4614841b28f33106a0d747a08f3f0d7e435c18c808707ee181235fc6390d7e1ad47a0802f00360084013802d0eb63cec741858f12b640b438b82b88633172c86b831900161df4436483585f20bfc7978f2d0b960a4c87941f18c0618e205ed0e7017a18e429090c91e463cfc36186bb1e563d041b282930a2a3ccc79786311e7502f605e80b90186143431c86a921923c8c05b8113005e01ec24c848f0b4a057c8f5884b03e102f6286852121923c8c41a8f3b0a1e14542898f391e823cf405e8f2b12670d940ea4835805e143408980c321923c8c3f6881b02be1694892848e900743247918021004e01cc9af810f1e664bb41b28f2a8f8700f413a8f210a9a3ce42748dfc8c7300bc31c83d9092118e68648f23016e044c28685310a56149479e8f391e76079c045827524d2149479d827521923c8c030850d0a623cf40f380b70a563ce404588dd0fda00bc2d28493095a12dc79a8ff11c61148629085311e7a4324791850d03ce149479d8275022602dc2958f3901163ff2290c01b07b2200c79d852113c638c2290c6391e5e00bc1ec848f0b1e169424890c91e46044c2df8f3d03ce058c8f585cb0d52432479180b7206e3cac18e86c702563d0479285211fdd18e64018f3b005e0f64248848f0042009c03987c3021e244441a92f10c71200e01783d9091e200c461c5bf1e79200e13a802f07b21244354848f0b1e16948648f23016e044c0f38513250e021c8cf8f251e5604ac18e443593923cfa05ed0c9005a14542898f411e7a200c05e834521b210d4097483180f2001413b47c3a1923c8c03080b7022600bc41882f705f20bd47958f331e5a079404487c324f209d479d9125091e12442d286a91b9a208641084fa9063432479180b7022600bc010802700e6039489f80e7021638c479381d902ba3ff48f5808700021fcc7928077025604b4362482f85ee00b43ec47c3a4d621240b1932909f51c26943870786ba0a22260c82f111221744158849046a0d94152827706164c7a118c5cb0d5a08c479490e909823cea364c00524bd1b1624c89328d67433c3b08e308c633cc49d28f3e89a71834273437f8e0e1f0c3c743618042009c03980e704ea03942948f3a863b1b14364878e84db1adc79f40bd805e00b440186c70e0e0d144aa91be816f02dc16f802d050a02dc05e8f4105e60dfa05fc49f21cd02f605b82df005a481a05bc0b705be044c017801b0042009c01680731e560bc417782e305d23d047998f2f1e5a02f489f8e31017e0e9c1a383b91e4a09b415984a3063a3ca43e487571e7a0d842c984e71e724b247db88c286c31acc79f426d9e560bbc79982f11e82456c79582e91e5a0bc47a0870b1e721bd41778f33017e0ee479283a705c63cbc01380bd0042213479390c11e76031406081130cba17fc46188311172235c26984d10c62107ca1381298b4a4eec79b40bf9e560b8c7978073004e0b7c05e913f1c620bbc7998021109a3c9c07290c11e760ba479682f11e82031405b802f005a0ae48fd870906420fd41a289550f92419c3a48f3d025246fc79183611e6d02f679582f11e8214bc79c85331e6e107c29a8f3d0042430479d82e91e5a0b8c79782ef1e66031406080bf017a0b7c089802d0e9e0acc15c82cb074e0ee47948f25045a17fc461882b10621f6c46b803b0c6638c432e826ca1830bc47a080730a5244a2833c7c50e121e3a82dc4e9238d091e82d8245048e405282dc03107b2124a818c6f71e593a0e259934a9ce31bac79f4343868639c4741502f85e216bc3569180a04f145428f851b1e763cdc79c809312210f5e17d874501ca0cc429a947080df3c9c0ec835d01ce0324797830500e601bc0888f3106e63ccc8d583f907ae3cfc44286bd0fe23f1ea2c91ec9ea307640898003281244bc9574e1583ca1fc40308275225a3cb43f6800911ba0bbc795914b28d100460f2806104ea29ac76887ed0fe2227c40d816102ba16940048011127e3d0470a8f370a22240c89686a921993b4613a8ff11e6a10ac03b8499093e3cdc79f82710d8640542494a6b83ca018413a8001000e000c01d815d1e522094935946311521aa44818f370d8e3d0449fc51505e649e248ec0631e5a02243f688dd1e6223fe79981e5113b0604791485785ea23fa41ac2fb2521202614784c11e51152e2a5857983ce0774791817b1e4d152e24f82750a3e019417680891016237440791eb0fda22a42bc854b0d5a3caca3185c11e520d7401d807923263c8c2d790311285152e04482ed0a3e) (ReplayFast.packedGroup 6 0x79407d447184b20cbc0068f3d05fa3cb41828f41011202dc17b8f2f0b964324791806106063ccc0f2880f11720e2c46e883301c601cc1fc847101f50cbe0068f3d04b20bf479683051e82022405b82f71e5e172c8648f2300c20c0c79981e5101e22e41c588dd1066038c089802d00e60cbc79383f90e1211c60f285a50cb2196c104438b82be3c9405e8f370bee181c40f8f38865f096417e8f2d011202dc17b8f2f0b964324791806106063ccc0f2880f11720c147a080e3001a3cf40af8f25017a3cdc19785a50cca06748eb8f390bee207a197c25905ee3cbc2e590c91e460c0c79981e505fa3cb404480b7022600b4384426d83ca075212cc15f1e4a04b4017801b0042009c0168285050e09b471b419d8a5a1fa2059c021004e01cc073827501ca149c79d400d805a02cc795819d06061f640598f2b033a0c0c8648f2303ce02f479b85af02be3c94096812b016e044c0168943104a22a412c92870112022c0068f2d1e7212041dc86a912520a3438683830f1d09660168258833b02cc795802d1e66067419785cb1e5e0bdc12cc25906c31aa4143432f9e660cbc05e8f3702264324791819d12862094454926b01663cac0f385af02be3c940958061016e00b4943912d001a3cb424082fd0d520a343d4838a865f02f479b811321923c8c0ce8943104a22a493580b31e56079c2d78061016e0cbc943912d23f90cbe0af8f25025a172c79782f7206a1aa412c419d81663cac4178f2f0b960d748648f2303ce02f479b85af005a0a2407d828481670cbc79780bd1e6e0d847a086ad08e2432479181e70b5e057c79280b700e6067404480b3233e3cb48d1835d1e663cc420283b907e906761978f2f017a3cdc1b08f410d5a0674238c0bd1e6e4324791811305ea0be47968f3306ca20844a1419da1923c8c0ce827504b23cec1b286311e650d861978f2f21923c8c0f380bd1e6e16bc05b811305f60d84934831982be3c94017802d0112022c79683191e710cbe8648f2303ce02f479b85af016e044c2e5832f1c62062c79384a51e8249a4016808901163cb479c84710e164142252c5cb21923c8c0f380bd1e6e16bc05b84a38d5a43b4009447182be3c9405e8f3721923c8c08983a707723ccc1b2894310b64eb2197c5cb21923c8c0f380bd1e6e16bc0af8f25016e00bc016829300261ab47a0819d0112022c7968f3906020c66297870b057206ac273419da1923c8c05b81e7017a3cdc2d7811324d1004e9e280130901057e0af819c8463063c718415f84623d040af8f2b21923c8c0ef8087017a3cdc05b81130042009c03982fb06c20c64072810f1e76144475a8ffd12663cf218cc2311e82432479181df010e02f479b8061016e143429785350a52203c79c8f3d1e7622a4197419d84623d048648f2303be021c05e8f3700c202dc79785cb0632203c454819d0a5e14d42948f391e7a3cec197c41f0b5e02fc23d419d9e5e172c8648f2303be02dc04380610632203c46b815f1e5606741b28f3304623d043e48f3d017a3cdc8648f230b5e08c47a081df005e18dc2fb85ff1e721c0c2734319a1923c8c0af8f2b033a0d9479982311e8202f479b851d22b50676797819d02be3cac05e8f3721923c8c010802700e60c64799832f0a1a14444bd80e5283a38c44828f26865f3cbc18c8f330b9608c47a090c91e46077c04380bd1e6e02dc089915f250d0c660ce85cb02be3cac18c80bd1e6e43247918021004e01cc286851101ca3cec084941d1c62395c793419d8b9608c47a0815f1e56432479181df017a3cdc05b8113005e038c18383011e663cb41b283ab09820c640ce85170bee3ce43a884e68463057c79590c91e46077c04380bd1e6e02dc356851f094611c479785cb04620cbc7188365106a3cca238c4a301c602f479b815f1e561ab48648f2303be044c03982f505f23cb47998235230a0eac1b2902f0b4a20641978f3d108e09d44148f3b08e20672251c0bd1e6e057c79586ad21923c8c0898021004e01cc25184a501ce09d42e5825901ca3cec79783650a4e148c7998f311e7a3ce4202932d2139129605e8f370a3e057c79590c91e46077c0438061016e203492084a51e5e43b4118809d0d9238c2252d0c91e46057c795832f1e620d9479980bd1e6e147c0ef80b7010e018440788a9101a234c403882909461ab4089802f00e610141fa83a70e6e1ce40ce87590dea17dc2528e310662257c0688f3b09ce4b7479c432f817a0cbc79b44a3817a3cdc28f815f1e561ab48648f2303be021c05b811306ba3ff412cc0bd1e6e432479181130042009c03980e704ea039479d85270a463cf44648f3882bf00b40af84a30b96096479744a382be128c01687070631128e05e8f3721923c8c0108027005a01cc286851f0a3a14447a08f3d1e760c147f092d3051a0394084806f1c61057e016815f06060d1687a828482bf43240c98f1d005a3cfc0af82750b963cec797929905ee43949658345071638c420580f11e4d057e3548f331e7e1adc35e815f017a3cdc7a0832f8a3e0c668648f23010e077c0f8c113016e3ff20afc0bd1e6e3d0428f90c91e46077c0438061016e044c017802d06ba20bc79785cb050a4034403880d01c63cb441488d3075606742fb941f09ce12bc79c40bda1ca38c431c86a90a420d748648f23016e00bc010802703e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x409c97680291e8105a6175829b011245e4078835d00d6017c0068073061205a414a8f311e7e3ca48be823b0a1a07c4134807704623cd402c825884d31434035800d006a00f479a82599dbe272479c85171e6d07c61fc87ed03e2220c123c3a7275908c624c849d087e3cdc79e86c327e107c600680730fda1fcc4418839263e08148978f2482d345e41ae8f2f0b96003403990f51e660fe40f881691e620ddc1bc83711e4644747a8946683e33ccc796808f1e4a39441d5896e82d345e41ae85cb001a0e9c1a093ad110a22243f89271223a0e14791415f8b82043c79d81099e6200461ae837706e60de41b88f2300223cca05ac29305c6172c02f86a920b2237428a8f3f0d763d02037c03b05ce172c3b080791e561fb4035928d00e60b9c9fc87611e5a254c795401380260424718815f1e5e3cfc3b58f31021a01bc795829305c6172c0b486a90d763cdc25f87bf0de602d429d849d1e6a1a8c794822d04f2495c3f69024816b02d479e80b3113905a679f876b263a3cc2037c0cf0d7a0a2c1bb806f1e45004e2948f3f00e6004c0b441d5a88a3c92009c15f1e5e0b8c79f81d51e62043479385cb0ed614a40068073097e1efc2b786f10cc61aa435d8f3d1e6e02d40ee80130b4a16bc9c98f2283ab14a403981631e560a4c4048e3082d33cac0b1c3050d7a5202086c10d0ed614a481c415f9e7e1dac294810f05f612fc4ca856a825b043c4ca411386ba1ddc1c0895f1fe63cca07dc2f7068902f636180b9848e0a1a05bd22f1e4902d628e8f37096610fa059cf271c6202d40598f2f0ede075405c80c500d63cac06d80cb06ca41844be8f28816b00a403980b505f64b4a014c00d0052006401580931e723cfc28b8f370d7612cca4d40b380d602cc79540b59e4e38c479780270a1a01cc07280b31e561f240378f3307f238c401380b9018a19e479f8f290d7a40ac8d8910c8167395c0ea4027860a0c1c7958e571e65003601780bd1e6e057c792812b025a0034286851f0a3a145c7a08f3d1e72181c1bf84e6801b057c79290c91e4602dc0898021004e01cc0068f3d03e202d40b18f41063214d407280b31e7650749848f27099a3cba059c0b302d23c9a059c0bd1e6e433c0b18f41001a3cf407d818b1c62432479180b700c207c405a80b3063209b499e40fb82c63d0407d8f2b001a3cf4010802702d23c9c0c58fd71c620a4c7974169816a058c7a08319001a3cf405981f121923c8c05b811303b249a20b1c00d1e7a02d405981f102be3c9405e8f3721923c8c05b81130042009c03981631e5e4c2479d81691e4e07644678e31227e14b479c808b24d105a60b480b5001a3cf4010815f1e4a058c79793091e7607c48648f2301f63cac05980b7017a3cdc35691a31e66009c0c5943d0812042c8678e310a5a3d9419888ad05223ce43ac88a71e52234c16590310e6505a605a800d1e7a00840af8f2502c63cbc9848f3b017a3cdc07d8f2b0d5a02cc0f890c91e4602dc00981d91e4e062c3594163817a3cdc07d8f2b0d5a003479e80b5016607c48648f23016e008401390ed00260764793818b276638c486f8f3a816b07c407d8f2b017a3cdc8648f23016e08c405a82591e821ab48d18f3305f20bfc7978f2d21da46648758f3b109e22a4a2886b91e72471479a40b581c607c407d8f2b001a3cf405e8f3721923c8c08980b504ea172c79d8f2f10060bec17a81631e823cb441186ad02d109660f880fb1e56432479180b702260c1c1808f331e5a07941b292fe846307c407d8f2b001a3cf40af8f2521923c8c05b81130c0e3ce4045823104b23d041838f3303ca4b9a12cc23102be3c940068f3d0c0e3ce42fb81f101f63cac05e8f3721923c8c05b86ad2346515c79986f705fe3cb2118c0e303e2003479e90c91e46044c05a82750b963cec797880305f60bd40b18f411e5a2074458838a83e303ec795800d1e7a02f479b80730b4a07c413a85cb01663cec79780e30cc6200c17d82f50cb23d0479686ad09f640041c541f1817a3cdc8648f230b4a03ec795800d1e7a057c79281130042009c0f881d903ca056c7938f33031619943e48e31033a3d0479c86ad083e08c49d98f3b120622948f591a71e6108c633280cf01c6475c1f281a5122907c607d8f2b017a3cdc0f88f3304620be417f83071e5e3cb47a08089046a1ab4876948c846308c418c82591e8108c68648f2301f63cac1978f3106ba07c479980bd1e6e003479e815f1e4a018405b8073101e201c46c927f08e2129413482311e5e1f242028f4127d60fd479683a725521cdc15d913484630a4c11844a581f63cac0af8f2521923c8c03080b7005a43cc8f48f2d045a0ee49f493eb1e5250dc15d83f724723cba238c6ad218d0cbe0f88f33001a3cf419790c683e3432479180fb1e5602dc089836503e20cbc7a083191ff90cbe8648f23016e044c7fe8259817a3cdc07d8f2b0d5a1c9c0068f3d02be3c9401780890116020c7968f390a5a181c273870d12fd07c607d8f2b001a3cf40af8f25017a3cdc01780e303e202240458f2d1e720c0430384e71e821c34356897f010507c686481f11e4503ee0068f3d21923c8c03080b700e6096407182fd06060bdc1828f2d1e663cbc7a0808903ca172c40788b9071611c479380fb0b4a199432c40fb865e4324791825905ee3cbc2e583031e66) (ReplayFast.packedGroup 6 0x60495c8f2284db3cb4049898304da3ce2138cf2d011209d48728e3100be0bec17c8f411e6623fc49f426d8d6a1aec3878f410dee2612096c1131e763cbc04e806d1e7e4394718807325e20a94212852b0eb23cd479c803d09423c82089cf2f1e7e027429280131e8201cc03692f11e5a0bb445184e9017213e42818f391e6a146c37b841b099e22dc4698738813b02e479f8f37013a044c00987771e8212fc2b5826d025a13a428f90e51c620bd479684f90a063ce479a86f7093a133c979847c84db107c20c8f3903e23cd212bc7230ad507c625d84f70ad5058e24c93128227027479b80b91e7e439471880731e7609d424f851104da3ce496e9277117e058c796809125e24bb479581f1059e1d643b6854d1e82509c1788113084a0a4479441f180d23c8c8728e3104ae1f8c17781f084af07640f2825682c73cdc05c8f3b0572058c79582eb21a1058e15c829b1e6e02e48728e311e7609b479c92dd114222c404e8f3f00e601ac13882f712b2058c976870f07b63d0404782ed0dee207c79287e3032e274a15cc29b04da3ce479b90e51c623cec24f809d1e7e01cc15c8f2b04e20bdca40816325da1c3c19886df13fe3d0215cc0b921ca38c496e88a124fe3cfc11a82e90fc60ad47988f4111fe0fa417c92ba84db3cdc79d851121ca38c424f8275013a02e479f805f001a01cc04992ed1e5609b415c82cf1e5a0cc415a8f3105f23d0479988ff225a49dc424847f103216941ae836522050b3e0398a1125e10ae604e807301264bb47958f370a2209d405c90e51c62017c1678f4105f6039401180691e460bac796870b05720f841e28f3285d714448728e3104ea017c79884051e6623fc1b2912d109213ea167c51121ca38c424f82750172017c178811305223ca4798840b080a3c9c79981db054a3cb448e912d24ee2522152c2f5239109b63b98f3e846f0bd4a6141f1a2123cca089d0e51c6209d486e409d9e6e038c79f809d046e14340718f3f21ca38c402f800d00e60aec3b99361059e0b5c7968f29011208bc1488f2b1e6247342028f2703a63ccc07881db00220bac40685c12532217418b82a504d9027605c8f371e7e439471881131e7602749b5852f1e724b7445487f703e20d0204ec50d1e6e439471880b902263cec13a849f0fae44147a0809d1e560dcc79c852d1e7a152c9b68f2c86e7143479b80b921ca38c40898f3b093e09d488287d71e8202747958f3f098e14dc3b984b8822702e428680e301ba035c79f807300261ddc96985231e820cb479e81131e7107c601d82d71e51044e15d81131e560dfc79488571e5a1bdc47e4113883e0dcc24088a1114a49fc8f58887070a0d740f8811302c23c8a1c2d299201a1192089c1f102260e041798f3286e70034039837286ff0aeca50822d108e49fc1f482cf1e590d0624f90fc863f14e425084f11e42106c87e87290fda225c267425786823cca05cc0b91e563cfc12b82b51e821ab479b831f1e761ddc51788a2863f3cfc12b82b51e8202e479586ad1e6e1aa41ec8a471e72146c045806d05e24394718805f00e609d418f82f525e20ca429882cb1e7a3ca4148803b0af2497a18fc2751e7e095c15a8f4101723cac3568f370d520f645238f390a36022c17890e51c623cb411a831b1e6a109c9bc84931d6e3d9479e82bb07d2217495c844c86371bdc29c851b007a1284278841b1f7a22f4347934e856b1db45d7425781723cac3548f3f04ae1d643b68777063e0c8c7a08f3b05e21ab479b84b504ea01cc81383f721ca38c402f837f148e14c479c8f3d0116442479981e91016203c44388d907aa1cd485e83a70dea0ad4796425781723cac3548f3f04ae4dac1968f4105f21ab479b83d9241a1bc212bcf3f0716095c25a8f3684af0e2c05c8f2b06360e1479d86a91e7e0e6c79e8257075239c212bcf3b0a22126413a82bb1e7e4394718868f04ae3ca435182cb1e6a3cb420c808922123ccc46592771e6211ec0c08e38871702e4795831b070a3cec3548f3f0de20e2c79b839b0753442448d4257852208b401d90fd04ae210c3fa438b9e7e1aa4378807306fe14c478a85331e810dfe036837f01c90e163548f3f00e6004c7a086ad1e6e149448884b306ff00ac24840b98d523cfc17b80b91e761ddc1968721097e1bb205cc6a91e7e51a4796807306fe3d0405c8f3721ca38c42a58f3d0ee60e6a1bfc2f72902035c2e0806b07ad0dce79885af222a454205cc2f701710d1688b915086831024793432f857a0c52123c24703590c662e38f3684db06b479242698a22126c99040bf9e6e3cac05f8f2904d243a47a040bf85c6019413a850d01a2003403990e91e8214bc29a8f391e7a022c20f80bf0af2203446e927924821fb493b8f3f08f645441ae8831098638c2134c2e3061214bc79c85351e7a02fc04582750a1a4394718803b0c5e27cc12cc1dd1e4d08c61848f410a5e3ce429a8f3d017e107c045822b00ca09d4286800d00e6099c11d82431e523cb417082bd229e203493c85fd10ba49dc9fc847b08fa1be48a885ad0b4e16bc44c8f230752458a0f8c1e703d2459a0b4c27506060bf41828f331e5a3d040f28089127d00a61ec93f080233cc40b48f2f05ee0bac044917901e20d74035807306ee00447918f3b005224e48599409011e4c244888e3a8053043c17b80730a1a)) (q (ReplayFast.packedGroup 6 0xb8c2e584a3017d044e01a8f3b0a4e439471881130932127489990db0ad1044e01a8f3b013a004479582e321ca38c414985cb0ec202fa037c0351e7601bc05fc0131e8101be03786a921ca38c404e80111e563c8c01a8f3b05c60a4c2e580730ec2147c2518499008643cc2d78f2d1e7a198c29391d1282221da037c09d00223cac17190e51c620a4c2e5805f00de3d04356851f010602f636491e880df00d40098f3a806b11bc04e80111e560b8c8728e310526172c03990df017e127c2888f41006a3cb4048830101ca01a479180bd126e01ba05ec1e502263cca01ac0111e564394718809d0526437c7a0846f017e00d47998307017a044c7919377011e3c940f1915a8227079c8ad40bd80223cac044851121ca38c424f809d05c60a4c2e5806f80be01ba01ac0111e56022428890e51c62127c04e82e30526172c02f803500df2374089403583ca4342008c09d0b96439471880bd05be0c1417e83031e823cb479980111e7614543ad812d1e6e127c0378f29115e00d43548736806b3cfc01a8f310f7e1bbc38c86f0825b00d40088f3b017a0bf479683051e82038c04e85cb21ca38c479f89c90d863cd4523831b1e7100d605e83051e8202740088f3b05fa3cb404483031e660b7c2e590e51c6212640378f2902c6151c24c85150b9643947188f3f006a1aa42d9823721ca38c401e8ffe806b3cfc3ad812d0069058e8728e31013a172c05e82df060a3d0417e8f2d06063ccc24c806f1e5208ec06a806b001a3cfc79884b51e6e058c13f86c10461058e79a90e51c62027479885cb017a0b7c1828f4105fa3cb41818f33093201bc79480111e7610640b185b306f21f320b1d0e51c62017c3548903030249dc0b48f228023004425f8f3e80f3449479b406f8112017c01d8295057a08bc03c87ed0fea4a3443793f9255202e418983cb0e562372008cf3f017a0bf479683051e8202740088f370d864be49c08a4708663ce438786f700de16cc3d785b51e6101be796830921ca38c479482dd052a09c2008c0bd05fa3cb404483031e660c147a082df013a172c8728e3100be147c008806f1e723a9c21484f7238a1bd4389846721aa01644068f2910ba4fe2037c0bd05fa3cb41828f410dee00440f8851f06063ccc07180d5013a172c18490e51c6209fc1528f29085a217c03783f90eb2058c79342a58d4616cc78c86ee84ff01ac8728e31001a0a547948f31047616cc1bc8230802343947188f35093a07c405e82fd1e5a027418480110b662cbc7944011a1ca38c405e82fd1e5a0c0c799801104eb3c9c136c18d1e6108de88c89f283e302f41828f410a3e0bf4796808906063ccc16f80e301aa01ac04e85cb21ca38c435486c10d6e09fc1368f3903e23cd401e8419093a08dc9db41f183e21c44753426d9e823cb4044830921ca38c426386f7083e1c3c11b8b6b093a3cd41368f2905ba09c615e8b3684db00341188f30846f1aa428f85cb21ca38c402f800d052a3ca479882311e6a127423e9277030249e40f28f2284630d2c88f40bd80d602742e590e51c62017c03980bd1e7649bc79c808b046e3cdc1188517083e0a5479f80131e523cc47a0945924ba19e41bb837106f20b9c35486b71e663c8c3c781e524f249dc23e8481100a126424e85a51e7a3cd489987bf19a108de05e8f3b00d601cc29280e500563cfc36184b3270108c605e8f3b00d602748728e3100e608c479e852712a6039479680131e821bdc11b826d093201bc794945921622612136c52721ca38c42b7913312e508de3b88f3e846302f479d809d00263d042bc82e7083e145c04585cb21ca38c402f800d00e649e493b8231100a0d14240423185ce172c8728e3100be4efc3f686a91f8d044e3f6807a817b3cfc04e90e51c6202f479b851102261aa435e8f4105ce1d6c0968035052a3ca44578736806b172c8728e31068200d4003803d0076240c79a8f29114e1a8c11d886f04ca0aec18a412d8eb614448728e31093e172c3f687f7113e23042a84113817a3cdc04e830921ca38c403994591e5200ec14a83410fea21bc88782870462520205cc2e1065d02767978f3f013a02e479582f7017902e60898f3b1e5e02740368073046e02e428a850f1e823ce417d809301c902e67988f2f1e7e02e47a0839f056902e679780b9025a3cb417481131e7609d48728e3100be09b40449279109213ec11b8f31013a01b403982711e72024c07282f91e660d9444e42719e5e02e40968f2d05d2044c79d827521ca38c402f826d0112203c46c84ae84db08dc0968f2d046a3cc4797809d00da02e479f8073018623fc17c840501ca0ad4198832901263d043ac82bb1e721bdc87c4237825a3cb411a82e921ca38c479881131e7609d4797809d0172017c071850d0a6214ac2998f3d1e723d0411b818103ce3c8a11bc6f70112203c40688d910ba1ccc1f4875905760cb2096d0e51c6204b479882911e52044c79d82751e5e02740368f3f00be01cc97882a5046e1094298852b0a661d6420584051e6a3cf479c8f411e4e3ccc250808b05e2076c8a3412d82263cec13a8f2f013a01b405c80731e6209b4978812d0a1a14c429585331e523cf479c8f41011652841789241057109b679881131e7609d4797809d00da02e479f80731e5a022417490eb10924904138826d01ca14342988f3d0573) (q (ReplayFast.packedGroup 6 0x79400589751e55002e00490e51c62002c01d8f29012308ec008806f819e0a12005d0c91e463ccc0f290e51c62017c00880e70016497a01ad0e51c6200f4037400b80123ccc8648f230022033c044800100163cb401a8f29047a01e403787ed24ae024433c8f2a81230d9413b40798022033c8728e3105260a14795406f8022039c87280751c6100d600490c91e463ccc8728e31052a00d4795836512d900d68ee8009a1923c8c79981e50022039c06590e51c6200341ae80351e5601bc044808b00123cb479c8243013a3cd45258f2900f23cec08780b51e5d01e600680891e5a090c0458f390022032c5258f29010e3c94004835d21923c8c06890e50a7201e4797811101221fb440d8dcd0b4a4eec79b89431e7a19940ce40918022034404840b582ba4934812409d80de0024000835d21923c8c0f2801101ce4394718809d1e5e043c79d84a128ce01da04ec06f010e3c940458f3901123cb4004835d21923c8c0f2801121ca38c40068073013a507479383f902ba4a9441181b51112091a04ec09d113e3cfc1218011019e51a410980b6813b439471884a10022034445d8f3f28d23cc435e86b70f5a0dc47a0878f144a18242748ec880df0d748648f2303ca004407380cf21ca38c402f88dd24f21fb4419927724d602d403c809d1e5e3cd403782951e7e3ca4a4a9459016f3cdc3548268816b432479181e50022039c8728e3100be00340398f3b283a043c7938f2f24b20fe47fa8f252262081204ed0c91e4607948728e3100be004407388dd0fda034406580c9001a14e403c8f2f02223cc41b88379011e3ca4048c859086a3cda047c23b223d01e687281091c6100d61ae90c91e463ccc0f2801101ce03448728e3100be25d483082931e523cfc797810f1e76009e00988dd24f23ff43f688490006003c7f8807704fa3cd424f86a926f23cda009c011021e3cec8648f2301ce4394718808900123cb40ae842523d63cd43f98ff0802300d479b8079002214c42bc8f3c802300d479b90e51c6202740088f2b052601e40138f2303ca3ccc03981df1e4a023c03681e71e7a476c7a080131e76504479681d9016a02dc3f687f524ae21bc91d90eb119a056c79886a920164ccc3b38f390a16509c1d18da6804f02d40098f3b004e00d479b806d013a004479582e321ca38c4149800d00e605bc1ae80b70fda495c91d827704f63cb400286a90122402c99980e51e723cd4180831f1e8102de05a80131e7600d479b90e51c6202740088f2b0526172c037807b1e6a1264213848e816b01e401a8f37016a3c8c0f388c2816b00d418c407980263cec01380351e6e02740088f2b05c6439471882930b9601e479a803d094227cc82c808b0d523ce452385e1201501e605a8f2d0122004c79d8027006a3cdc036809d00223cac17190e51c620a4c2e5805f00e6109c03c927901163ce4295941101ca3ccc18080b70d5243bc82c849923bd02de01a8f3701163ce4295883c80f302d4796809100263cec01a8f3700da02740398079016e1244a0880e5091e3ccc18090ee816f01e401a8f370a563ce404580b709261aa405e40b7813a004479582e30b964394718805f004e00d479b852b1e72022c40788d90526004c79d85331e821d6c91b82bb01c602d479687350dea16ec2e29082816b004c79d8027006a3cdc04e80111e560b8c8728e310526172c02f808921e6516c93c86a911a61fc40378f35084e01e452394991e723d0437b875b0e6901e68728e31013a0044795829300263cec3f8806f1e6a00d42568f3680df00f425090fc8027004c01a8f3721ca38c404e80111e560a4c2e580b70d5212ac79a803d00de22cc3f8807480df01e401a8f370a4a02dc3548491082e01bc79c8f4100e601b408980b528223cb437b8f3f004e133c27487710ad504960ec8f26816f01bc79c8f41006a3cdc292807300da01e408980b528223cb437b80111e5608d4013809d05c643947188293001a43ac423884f24fe22c446c82a90e660e9c3ac856b09d213442fb8197016d044e0378f39011602f404e80111e560b8c2e5806f1e72022c8728e3100be009c01a8f3705261aa4255886b1e6902f6013809d00223cac17190e51c620a4c2e5805f017902d679981e503d2076c7918f3d1e4e4d5443b91d280f300d403c406f806a3cdc03780110d52249400880351e6e027405a8f33085e14940138f2b05c6172c8ef91ef0b4a468c79185d10fa502d601a8f37085e1494013806d013a004479585cb00e650447968f3f09663a0c52386a92322171c83b8f2303ce3cf2037d125148d009e8648f230a1a00d479b806d013a4394718807324063d040378f3d0a26146479d8f39096249bc52380270e864c4c793406fa4063d0401a8f370da616fc79a806f1e7612c4869943a80df4394718803d018600d479b809d00223cac149850f094243f479c87ed016a402a01ac113001a01cc037803506ba0494791816f0b8605ec12c8f3c824b01bc0ec8274806b004479580351e76058c8728e31013a0a4c171827b109e236403785cb00263d0429d849d1e6a12648308f29024a3c9c0bd8f2303ce3cf4a0791d280df004479580351e76058c04e82e321ca38c414985cb001a01cc037812d0b4a05bc1ae8f8682c71ab405f412d825a044e28b851d1e72044c79e412d806a3cec04e80111e56) (ReplayFast.packedGroup 6 0x1e140a985a306b200ee21d8fdc806b006c09f8f00805305547308980804f097c0aa835880272c7431286211bc9004601991b708a5003638a87230391002e7048ee51bc90026394867510c1001e183943e800b40840dc8f4480070bdc9188e5906510006001835d000a3cac8648f230002004400392311e5245548d44007a1ca09b400080070021000e872826d0002004400180079e5e044417380be80070014795800121923c8c00880091e66000c79691551e5208ec07d400380123ccc0028f2b0006432479190e51c6209b400880e7001a090c0038f25257e00ec794925d059626aa004c011021e3cec0028f2b0006432479190e51c62000406280c101ce0bcc5358f4100ea1fb470a88c4800f511404f93e8800b3cc400390e51c62004407380051e524b243f7883f00020bbc79982e31e5e101419582bb04a9001e00082f11e820b8c797876d1e7d001600082ef1e660b8c797840505d23cb41788f410022033c165823d06561cf415940038002439471880031e560b8c17882ef05d20a447978f411e663cb479f8f291e6210143b682cb0655000e00080c5002203248728e3100e6000c79982e523563cbc79d810900f1000e00080c5000d0006008800100163cdc0028003283a449c28988c2800b00a479790e51c620a4c0028f2a800700048728029002204440048f391e4e002c79b90c91e4638c40098f2b00061fb440d9257224a477c52385a50d5245044864009a1923c8c872851b0a320022001cf2700263cac8648f2321ca38c4014801102223cbc000800b1e6e039c03a8035224a000c79a84ab070e1aa42d2903723d62432009c0130022033c87d90e51c6200a479780130022039c0678073204a1fb43fa928d10de00f4796854f004e3cca01ec0130002002c79b8603236100160148f2f000243947188005219500a6000800b1e6e00440678073021e409c79d8f410a1e3ce42178f3f096a0dd2009c00106ba004c79580290a263cf40058f370b7e449a014d0c91e4600448728e311e7650740878f27120a3cba009c35d00163cdc06190c91e46004407390e51c62001479480131e76043c79790250fda206c0b085a525f23cfa009c00b1e6e144c28a8f3d1e821b1c014400ba1923c8c00890e50a22147c28e8f3b283a00267a080b31e79001611d8011019e0a1c79f94950d7a05b479b4001801200047958005000f43d48648f230022039c06790e51c620a1414592331e520a547978f3f021e042c3618f3b1e4e3cdc0ac88ce800b43247918013024a004c01e87f510de1fb444f90c91e46079c79e81df1e4a00240008f2b000e002c7978011283a01dc1bd838300f63cdc0478f290122001479640918022039c88980b8811f0044a0e80cf01960324006823b011e3cd41b0826880f700448648f2303ce3cf40ef8f2500524ed418e40778022004c01e87ed251a432479181df1e4a00240008f2b000e002c79780e7019e4394718800d00e601dc7968027228901dea22821b27d5009e1179152802700240008f2b000e4324791801101ce4394718805f24be000c01d8ffd1e520d7404840078112021c7968f25000b090c1dc93e90e2e24a2000c00921923c8c00880e7019e4394718800d00e6001c0028f29045a00043f687f3251a495c41c827706ba3cc40098f2f22a63cb401383f7080e3c9c0ec8205126206d404381d4804f43947188073000a3ca4116801101ce033c004800700021fb492b827706ba4a340098f2f22a63cb413c90c91e46009c9f5900303be3c92002c00921923c8c00880e721ca38c403b83f700021fcc03d88391e4e0764102862104110006003801101ce43947188075007a0004002407b880e3cc203bc0131e5e001c00490c91e4600448728e31004e00140f381d91e7a3c9ca0e803d0fda1fdc92b88c100ee3cdc86f90c680ef00448648f2303b23c9ca0e81e71e7a077c79280070012034406580c921ca38c400693b500ee01ec79a91130f8501ee02c8427006608ac8f082790b9e1aa499940778022432479181d91e4e50740f38f3d21ca38c425086d31e6900f600890c91e460764793941d03ce3cf407390e51c623fc403d8f35219e1b4c79b400580263cbc00390c91e46004407380d121ca38c402f88dd24f2497c70887ed109200142d2807b04f2126423c86a9092a3cda013d0c91e46004407390e51c62022404380bb1e5a3c942c1924e8027001c00490c91e46004407390e51c62042c79381d9249e3cc41ae84050016022404390c280174324791801102163c9c0ec810f1e76039c06890e51c62017c46e925f0fda000c01e807b24d23cd424f8128800f00248648f230022039c06890e51c62017c14982911e5e3cfc7948f31021e042c2028f3b1e4e076400988dd24f21fb493b8ff100163cd400380031ffa49a413785a512063cdc213934880274324791801102163c9c0ec8089010e43c4009400b8022039c06890e51c623fc403b8f35093e1a8c02c8f3725c617649dd4009a1923c8c00880e701a24394718805f1e6607940058f2f021e3cec0048f2b06ca418479f80271e5100260058f2f00123ccc03cd0e51c6248c4794803b0022057c8648f23021e3cec0f280e700be4a648068f3f048a3cb4360912d0fe23b42005c00921ca38c40058295052601e4794823b1e55002e00880e721ca38c48648f231e66)))) (q (q (ReplayFast.packedGroup 6 0x29140958354826f0afc0768ffb007e410408a92d481ff017c02880fd015502167fd904121520d6c07f8f99010a064207fc1d9022a00fc0df80eb026620543fe883726a1017e02f81d301fe02141ad40ff86aa0cfc1ad823f00be42a491281b51dee3fec774803901e203fc8b481db026e05b48208e7b02ae074c02880fd1c8602340d98901230e4fcc2e3917b0a3a16948548ee901e206842de8a4b09b645c4072849d05be16da0b6c1db022a04cc924881107f2206c8a486772462442a09bcffb1dd200e40348043026d03fe02f835b03a605b477b922506b648cc8858ffb1dd200e41aa833f036a03f407f914926361fbc9228133022a045c820906d03e64fcc480932480bf062c02f416d81fa03fc09cc217082903fe02882d51d9e4e3207ecef71ff6033c066810101fe03f48a490a91dd200e409c81b5244a0d543c6878724b6442c757932b22d104e607f90a91ff603f47748039020245240738ef7027241049cf906d022e06dc0eb81332492205c1fb83f90fe645a498d819d221504e607f90a91ff603f477480390202452407380cd019e07647fd81151dee48941aa939720da06dc92483f707f20fd48b441379dd206d402f813701e242a2042c0fd09864622038c1b505b6211202fc17b1ff63ba401c835b244a06d477b9041022a017c10b813320da204440b881b104e1fcc038910b25564c6c8b49369229101c6919900d22d24d8c89c405f9ff600e40da81150266205c3f988150ffa204402f83550f0e1e341ad92251dee071c7cc808501d20c4c04c809b057601c409c914922e250dc918843d227251ac8854139847e016413286a3231104de7748ffb208204544094071822a03b401f81331022205440d87fd01320afc89c87df205a442c33b9168801f003c0bf8ee8801f0d541ad825f244a3bdc0ab833f0932096c007859704c23fec038917b093a45c4044c72308c501d60bd90a880e300e40218e43082e0cfc2e3821327ea10bc0b7817b22e241b48c181fb2152110c08b9187036e05b409988171169003e7fd82bb093201c47748039001e04e409b81b5022a045c820939f20d9003e15d849900e23ba401c8815102e1ff43f980752152003c7cc80e9013206d40de8a4520d9003e15d849900e23ba416882d52272452400782c080eb205c3f988150ffa0aec24c80711dd200e4078883b00ea3e6416882d52272003c8a440718ffe04147cc90a9107606fc01f90330ff9003e0218071052646248859233046e0a248b4918b0d8645ec24e851f22e23b7c8c186f7001e07840f481e520da461c82085c327e5003e079805f05c202241438817001e04da1c9c10f0add08bea3883e3072608ba089c30b04a2044a1d9c7870f161b321d7c7a90c7a1f3a1d4c22d0da90e9e1e49373209d0e6e1bf905f209d0e2e1e4887906fd04160829304871307bc0ea4387825e0ec21c2cce10c422af21c1c61f0c4e2c6a1c0c87b07650dfe1e483ae86f742e434681ac86f339cc312861d158d0dde3c586d486eb07d40ea4373a0223a321b8ce2312322cb21b0cb070c150d16a3785c3273e4ef21a0c73d213109263c3878d04910cbe09391ae86531d24a0f43238bb217a4247853109263a7ca3d428f8d060a3a18fc4d720250c6e84f87fa8113022482b401b805a006a162c68f058906660f0819886331444398419d8702067205cc7ab01710c5e1689220862b1a0c832431381d2408a181c7a7141106ce0f981b285fb019c7f642018f4224ea030c0610401031e3c980c68037006c75142fb82923a5217bc65b1f5506a632981a885eb109c21885a285e72104769407b8c0e01ea154c055244504b6158812d0552038c770849085df014c21484ff08cd0bb6a5c917a85d751f4115887685cf086c20a42dd8f360da2167c65126fd0af6a1287b2857319bc75542b784de448a15ac5851cc24cfa154c2b705621a0c0718490854b0e5476b814b24490a5e3289370852b193c74e428f8e921c3c38b87de8517069c780428781124a3a13fc0570b4109f6181828c84f70e5c9bd42798a723f2a13bc311229909d60248190813f0f8c04f4271845e1f3a136c621150d09a61f0822f1d5109661278c0684ab0cdc48942478c9a162c44042439faa41ac3a242378d7a3de2118c7a50c8e1d4c3e5422f8822103c7eb87cc842701b472941f783ee084c5ba422da706123a115c30326c9084ea2f81f708862d9a09fc14f027e0ec2102c05726b107de23b945e83e30e7c1a941df8f4a1f3a0ead3230f9d06760fc830307e9065e29184de82db1464a0d416980aa01440e8408b811625920b1c2a11d99048e09189c482c30da42c08eaa82bf1bf443f83ac82bb04840d7415b8b2616448e041598c7e3a72096c0310e2a0ada094c129025a3a3c1489088825b0a541478e8a825341fc744829320f5013e38e804e824b00b400d826482270f7c3494111864a1a9a084c263130102760a7809c81f71ecc1888296818b390c1ac40c39ea61a9a060c45f0b4502fe33d86db08b50076341801f003a1b54142900d01c6507a05ec251084102ee1ca937a81731a1424586ca816f0ce41ca8c32816b45ac89d83ab20e102ce2438a4e813f0ce45268393081e1044a328388813b097c4c04091861e0ffc7b5875e811f189456c407b83ee2d7a03cc323081d01de08791d080e71ca43ae403d8f0e) (ReplayFast.packedGroup 6 0x9d6312893484d308cc4f74131915604c40a6892c826322ac098824313ca010c4cf87970f66248446386170b3627bc2ba823313d9031e021899f048627940fd806900ce009434780c704fe226c0218ef713d226f2063c68f04d224b402180c70bb227b2063c24313ca010c4cf879700d6441c034903d06ca45943d9891f06c601b48b685af0b5645cc3f080c70f921f1c33686d513f909a61218025002e165c2348069207a01b48b685970086185c4f782330bea27b431e85af22e5092694f8228848752dc2f585f3130e092406d80cb0dba0cc43cf80dd01b217c408e838f0ade18ac0ea8ef7030a090c78f4249930e09242f8838f0c561d9463a42498f3e09243e5862b0be20e3a124c9870be61bb406d80dd0e261d5a121c11d03f625747a5423f8f5252aa11bc06b00ce26ca105c72728f507ee4eb81fb023a17a430e89d883f717bc4eb4133834e07ec47d81330d2907ee3c6818b055e0f0a0fcc3e1078209a20f2c651080106f63ce8d6e836f3f5413840d580f20354907833f0f1a06dc0a68963073e168c02c80331f2a4e320b6c1e51e361aac8d2407981aa483c19f81b7029a258c12f803305ea01e205ad1cf02da064203cd20f0f1a053419f80d512c60e7c13085e9037a1e1c2f5878b242201e40fc943705aa07ec1058a45081202d2105c14d12c607e41cf920f0f0e17a406a833f239e48942ec8191235e09c20fdc14d1c8907e61cf920f0f1a1e1c3c585eb0bd203540a6896304c201e491281e10b660cfc0db825f0bce48449f18217020a31fc38b878d0066114c12780b914963a347428e871cca3ed4760943283c31e2c3c3878d0da23dd447440798de61bbc88880790442078483c40d58bd2483c3c385eb0f161e340a6839f244a484401580d50bf60c8c92d89890e421c740f9c6f30da107b602c938c83d30bfc12441bd8bce483c3c6814d037a168a0f2c20b216e3c3a0edc1db194a150c65941db8a7e151466041bd837a0e7c908814d129e483c2f58963067e1e340db805903d2114c0ed861f1985076e0de839f242205344b181b7244a483c3c6833f129e01640ed81e908a6098421d824f03ca1e5ca1881eb8c3e32f20f2cc2b28621e542ec8c2683b705344b18059073e48444a7920f067e06dc0f281db03d300cc02181e883b705344b18059241e1e341cf921108a6115465e81db0c4e2ada0f4c0330bd226f20f2c14d12c606dc02c92e483c31d0400341db829a0e7c91285d91e02085c0e993f304e906f60db81bd087605344b1824f073e4844907833f023a48944a780590066115466d85eb19c21a5c4728927237230a20dec39f242204740a68963241e1e344a780b900b2168a0dbc33d241d05f61218fd5273505cea3a846d06bd01fe4348fa680df013403f823b00de061ca394127a1563e6c0dc906e817346dc2d1407f84760134033807f036e05cc0be81bd06aa3bdc0938339050a055c76b80df060a02e40b741bd82e606f20dbc23b036e16cc76187a9036506f6a3985b2836f08ec03f84b7030e063c1aa83391e0e23a20d9c339258501fe03f84c2833b1e3c0c5c5930315066610c81cc83171644019417f992e35241e48cf082f71e241c34179894e2b9a09bcba716720c3c5ae413389ba0d1a095c0cd019e18f416c87d0822f08d417482a681ff16bc17940fd87062bcc3108dba81e714bc37f40ed8356164c09740e386324ee49c5409b83ea0edc85c4099819e038c9f240878eee043c9b5852904ad01d620784150442001a038d22927a23b32022c0450922291c325406f80de0202031c6270c462b5202fca650c4a188c57a40458d121374387403f87c6429a007c63b0c1d000e7fd805f1dee000c9cf906d022e021c034922506b60d540ab823f067e003c8a49281286e48c47cc9139221600fc0de823500c601140388417006601648b8841922f601d42e3816e80eb07e40f684111ee101c608b80871e11011601f80690576097c72184170fb61ff404c883b01d2026a007c35506b6000c77b922502ae017c9cf906d00d23fec007916900ea097c9198e432216105c022807101e603dc04dc0ed1dd1011602f8ffb007e00e40228f991dd245c407e8ae9089e0202038c0630576045c043809b1f320b4489c82350f7a1f743f78817263604cc0388ee881db05e4854409b822e06f496a407586aa000c00791690f0e1e341ad8ffb00be3bdc9cf906d022e03fc8168f99227200fc0de80ed057e4b52007c35b1ff6017c77b8003273e41b408b808705ca078400780ff1f3200fc0de80ed033244e43ef943522160c04031918b0266204440a882711ba4efc3fe819b0a3e460c04d85f720b645ea007c35b00be3bdc0018ffb001e4e7c83681e1078e0c2408b80751dd205e4854840d036e03dc1fc8aad24920eac01f913905a23e6203ac91700e9000e001835b05b603fa042c7cd1fae1f3a001c35b1ff63e6401f80852082045402f8ef700060aec1aa833f148a41b40de812b229203b496a412b85ae000e7fd8f99007e0214820811500be3bdc09591490216000c885816d22d219dc40e9245026606f483681eb026d05b60f7840905f20fd419c87a9071904ae7fd8f99007e410477b812b047a1f7ca1a91fb2216037c8b4836502da41b40de8115267649620b6c05f026f4e5c1aa412b9f323fec042805f1dee44e409b81bd20da)) (q (ReplayFast.packedGroup 6 0x93c6ba807f80fe26a205ec249017a0b9c6ae8ca71ad235843918bd505820f1c30a80211abd0b064f582c1187e0b7c38a8d6485bf0cdc33882a102be0eb430a872710fa357c94582df0af6356a173c2e70c2e35e20dec337075a057c43e872711f24a2c0de42e7849202f4173861713e20b04621872317ae1c546ba855b16c5027e3d4809e86331c8c5d443138ab62d1a173c6171ae502f612480bd194e359c6b08cf50e2a35943918bd505420b9c7d242f38fd630fa173c25116c102f612482e70c2e35cc6bc8d750ce21c8c5eb80bd16c50b9e38a824885cb18b4128830b00ff01fc47342e18f2619bc19b8ef485bf0cdc3cb88f882e713240b942d9802e09c41f381b71fd60b9a160c017045f1ea411742bf802e1e94a3d82310f9e1c9c183899d13590a9e30b8ca8851718646ae4287874209a63768986849309246a786171a95092630c86231ab905963d287490f9903b61a4816501d904ce00b80290b0a069c0a98133200a0a2a11fcd691bf6362211bc7050fa1088e38a84668253005c345411d8b22182a079c59101e6038a078c2231f95038e31e87ca81bb005c18d40db87c609ca06cc7a503be1f2c1e38727075a1dfc37e40cb8e9251ea036c5af01c501ae00b814f1c99017614088f6802f017400b83a1002e17c408e82690bd61b82034c6751281010e33792291242158c12a85991edd00861cf8fd2802f00842f780210bd201741cf8269023a005c7f440219c32005e0218069002e0174112892d004208fa021c069002e3f0400b872f00d2005c4968043049101a62f3811d002e01741cf82690c4224d2033c39f1dee061475d402582520d62011c1530252277a010c39f00b9005e02e839f0bde0084143811d00d6019c00b8023004a01a463f86a104ca1c8c3734069830a0afa012c021030a0d6a010c05d073e0a9c2f785e1050e008402e80db0196005c01182c08043017411b8ebb00ce01ac7c7811d01ba036c06c80cb00420d4c3c68773065a12fc0128e8d0cb201b4035806900ce0b64148908b01e23aca16cd08121c6197487042a780ba0e7c16c82a70bc217bc143811d01ba036c06c80cb00d6019c01082371f1e12fc8f28353035a1e343b9832d004a184432c8e911dd6197477442d9854e017406d80cb002e008c1cf82c1882a0b5c160832c854f17842f7828700ba01ac03381ff030a06341538963057e31fc25e83550f1a03640108ef7035a0374033801700461a8413282db004a184432c8e551cfe38f47718ee7073a3baa15fc0db0196005c16b832d0e324e32153c2bf031a01ac0338ee9097e0a9c63f42bf80d6019c74d84bf21260a9e06e80db01961dd419687230ad9009606e80250e2e1c8c270428780ba0e7c134427f8e220722134c05d00d2019c10b827e84871c9c7ae41bfa12606fc72441fb83260dfa098c7291e2504a63c685a2802b17e400a40ef87923e848d940c78f2603ba02ec0c7072a031c021812900ba0e8c502405d81b6032c9b08043025225c402e899f03f604c437d830b04861e5c0fd806b00d21ecc880903b12560d944a84243808625c40fd86fb0f2e1ec43d9892b112a3bcc1e388770e321bba098c71d00b903be39482bc80bb03bc09480431402267c3cb81fb0f62036c065806b00ce25c419891b906222484493892b10c6214c3f388950262017475686f104861c9c15e424380da01ac4c54131808628044b887970f6201b40358067004a005c23486f322ae45748808edd1922144413788f081df04a40218a01133e1e5c3d881fb01b6032c036806b00ce03bc4fb89710de60cc41888ead22ba440476e8c91049e144413780f5275250c2077c129008628040fd80430252267c4b891b90622053449089271256218c42987e7112a01744c08fbf137901760fd8311008624f402e824f04c20a6437d82c91e2646d477980ef06260f3c3f8893e8253090c0988129049e09a4143879704c21c642f481fb00da01ac4bb8a2905be03ec15e94d30e4e1b6c36742698262031c1d182bf002e008c09482650576093c09882430f2e0b642f48a210f6624842b189a9144e09a4036806b054d0b662f482430f2e07ec00b80230252099415d824f026201b40358a2112ee28a41888269057a1ed4393866d12fd0a1e09882e1018d04a60fd82d9026217a44ab8243050e28ac3cb806b00ce25dc2f7811d23aa080c0948309136d0b6609880c705b20b861d182be85b30b64098824303f6051c4c085e9138246e41e487e485bf40744c742d985b204c40fd85e912ee0c2c4c742d98e3a04c40fd85e912ee0c4451442c18e320992157c18d27cd0a9e39d8a58848717bc12142878746031a121c11d0bd218744d040c7855e07ec12182a7023a0b0406386b100d2019c13f8a190f6e24ac44a81ff030a200477b89a1050e2702063c5e1018d0b062f480c684870abc0638243057f17a451541318bde04c2157c61d023a0a9e2f780c6850f0f241fe427f828e064213ac33b171509a61278a23131e38cc1308a20818f031c455814d047e24b2124c61704d108fe455814704e908ce0a9894b0b45031e06382328263187408e40c7818e10ec02185e7023a04c42c2861513dd04c606c80cb0491031e11f8043018e27dc098818504fe179c08e861513de16142d1845d0c3e279a13fc1310467090c021892d0c2e27bc11985f50432) (q (ReplayFast.packedGroup 6 0x162c3d3864d2132292474e8b071d62075206cc0d90be905d600b87a90f9e0fcc73540d98492003c05e863d28fa024440080d90c4635646a68d55187a15d417040d98b164dd40ac92b480871c44007c091017a010c0ba80d91ac206f40078d5f06be005c3918bd50e2a359415089eb0f3e0e8404f8271187e0f1c19b83ad10fa301c47182c0837b03646b08175008602440de8d5f06be1c546b2872317aa0a8467a8d67061e0b7c12c807e85bf0e5c17940d9802e05d402180d90e2a02f400787230f3e024430e8d7b13ea2f646bf83a104e219c415083c707c631142f183371ad60eb42ba879d0f010b0612789a8801f3d7c00740d9837a0364117c6250c3a2b6a06cc1bd01b206f4117861d19f108be05e8175037a0c6c11787230c3a2f646b58247213235fc393847516c908be0218175037a0c6c2ba83a30c3a20049ea8c070e2a311419a824f1afe1e743389243135106f62f88042836306c43074175808617c477e40f7802e038480c89ac80e3188c6794043812202f416082df008635a403881750c7a03da0bacd6901ee005ca388c4f066e281c11383231b1e0cc433785551faa411c12b87d10f0a2f843938fc51102064c4798d9280e335a403880f78c3a360a038cd6900e2189457240719ad220046818c4f066e0f243918be10e2a364c33882a100e2057c2ba8727251635ba038c671054206f2021c0bd0086359c07b80710086359c16f82c1012202f406c801728e2313419b8a03044e0c8c6c683310cde15548238fd504ae1e143e88bdf1f8a2204393819311e63642038c0431ace02f403880f78c7a0362038c0910086359c05e82df058201c406cc61d1b0101c600b8d01140601c41738c4c80e305d48dc892110f60dfc0c98fc50e2a15cc6c8867104a9010e00b82df0582024405e80f70632010c326807113d603641178c3e81b31c8c38a8bd514623592038c0170c3a27d46b585750f2a01c41178c4480e31ecc49082550ce21c546bf4043a8e2010c61f87970f66248443d88f50e461c545ea8d65054201c406c8d6280871874622879700861ecc6be8921019635fc3388e4f0b32095218cc0f7017a0b7c048834706320d221afc62115a90c6632686250c3a2b6c67c8d6b0f2a1ecc495889506322004622434781ee02f416f8091068e0d2667a8d5f069230fc310880115a90d268dc83c9124e2ff43f3865f236a1c8c5ea4347868e1e443c987950f961f3c39383c70c3a35f46b580cb0b161dec6bf43478f661874493892b19f21f9c44a8319188a1ea43e587270ebe0c445b2431987920fec187872317b103de00b80bd05be18f47af80f7044e0cc42aa8319208e24243c893cc866308947e54319802e089c29c85550eba3f547e440f7817a0b7c04880f719ea0c6431e87910f261e5407187cf1ac6356c39383c70e92162c3bd8d648633005c7af863d0cb613a42fb87b3124224ac43d889505c630fc173c7a901c61f3c1e3830707e6092c7ef8fca85c70cdc1bf83c91f223fe41fe811b0376066c413862881ef02f404882df0582189407b80171ebe18f43c887930f2e1e5407187cf0e4e0f1c18382e307e6092c17382310e9226b45708a3515ad0b9e00b8adf1ada36944d642e38c7a075454d8c410b16056207bc6250c7a1ecc49387e706320b9c02180f70f4a51ec0ef81d50e4e07bc13c875c81ef0cdc3d9892b112a247c43889270fce248443d863d0cb633f456f89fb01060dfc1e487671d2e09ac7fc83fb01ee14e41718715266e0c3c3ae87230e56306a18cc0170f66249c3f38f5f0c7a1ea407187cf078e0c1c1f9824b1f9607fc18c82bf17fa2afa18cc0171ebe1ea4071863d0f9e0c1c1f9824b1f961ecc4908563063210ec7278f6f15be362c3a789ac86331c543ab84d51f02142c0e381b085cf18f46178a9b1d2e14e48da831885bf3bf416f8d691ace0b046a589eb05ce024405e863d28e230fc3cb87b31242249c48f85630fce21c4031821f0d320afc29c8d630ec63dbc1848413078e0da40fb42e781220b7c67a8d4b00c635a44008c3f079246e43b3892103fe21ec1bf819324290b7e77e82df0c46355a16fc0bd0582024416f86231ab10b7e7af863d0c4a188c56982df100230f216fc7970f66249c3f382bf00863552160c0bd1ac20b7c173831b1ac227e431e862515ba087c34c82c10a0e1802191c0170f4a08c4823431b8c3a35ea189c14727cd0b9e67d82df1b0e3584048872317b60c3c3128add0e2a361415087eb1002311a16fcd610493188c6a9400f802e1e7c31e8fe31236089c1f3904704963b540078699036102460488ca70be20b7a048c0910e360922048ccb5194e32b405e809104920b9c61194710c7a0b7a173c7230e2a2ee41898cb08583005c113869911a215547ea4091993232cc65a8ca7017a09241608c2305be005c3d489bf0c7a038c3e787230e4e0c1c1e383f31772024412581ff1f950b0665387970f66249c49587e7112a0b0416fc61d19550b0631e8723177246d452f83d28493329c3118ca4817b092438d80bc854f1e7c48d83891bf1023e30b808e817b005c05e82a705821e7c1d085fb04e20f9c2f88b0b042e3d1c0a3940703990b063918248854f02f41538d5d0c2a17c46af42a7817a092415387230c2e35cc6bb8cf717ae0c3c1608c43215e1c546ba42c1861e0ce41cb83530e2a) (ReplayFast.packedGroup 6 0x7047fb4223873a00440078ae50bb2179c56b8adb0f2a0e0c30a8ad9029a161406085a308a610ec1118e4f15c10e7601f801107390e960a6922487471c9c071439d95ba18846bd43918c4233e21c7c2a127910e1e09780c100650e0e1c186270c4235421c1cadb0c3e2b4a1a5c5a3004a16242c3825f04b600ca12cc64d04b10d1e335901903a90c1e7b4835504be096c3c68453068901b68bf8f9d231a4624821806d22e90bbe32a80e483cb102404241d183a213bc2758f9283a345bc27a8f96839f0f8c853834682673bc491780c78c921f3a008c011011f03540074011818e487c063800f0bce003400785e70022023c67c4011818e003c0a480110bce073c0e48ebf02661bcc742800f0292260412792110bce07243dc8e33125622540c681d300a20c5c98393dd062a0f1c5ee8ef316d1073e6bd80a98c3e354a008c0c70022365400781cf1b0d004600780c70bce05240088cf9011e251430a8cf6811f187c6794011801e031c0a4808f015207440d18ebf013a260412d8010811f003c063814903ca003c2f3808f1b0618546bc408f801e179c04781cf8f7224842b181ce83cb069c7a181e50e2e1f520e7c1491d7e0cec04e8981007a07e412d822e811f023c6c441af87e23d22063c0c70bd6003a063c00f1f9e003c0a980c7035e1e342398f1106a906be0078153018e00fc2d186d3039e20041778cb51a0636546c18c4f0792187c6ac815108a606bc18c8be106aa0c3c7c68135031a0cac32f90a085df003c0a988010b4610ec3dc81191242158c43d803d0d2e07e4127835b1e221bcc0c981e1189232bc1bf8cfc839f003c0a9803f195a362467d8d7b0f72248443d861f1aa60544229831906aa200478881fb188d06be9f380a903fe2fbc0c9838a80a706340a485a327ce0bec0298466818f2004007803f02a6073c3c287870f061e443d285a313be0d54788824f05f6064c1778317043a031c1a583070e4e00f438788df11ca06bc94289270f66340c1bf8c4e8697003c3c382db13bd0c1e7888193018e0c1c65a8d03189e363c1cd8b6c860f38cc2108d8d19fa2f743bc830f0579083e1a581ec839f073c3e741f982a6168c4ef83550856478402c82fb04ca02a423341cf9002003c0a980b907ea033c18381ce83df016417d8f68839f054c3e587850f0e168c4ef8355258a0bea0d7ccad196a238465840f78f121e341d440dd86f6083c072810303a5034e06980df01c207d40f780f706f6141c0e740b983ea3b2a01fc5e7001f003c01f80dd017105f60d7815d024a2602089c30302f9031e6bd86151ae502e6007803f01721e9c1cf81f8817317d4007803f07c20082048c097022500fe007803f0122358438d80c700c7018c6a54017802e02e20dbc017036d067600b819c8317005c0c5417b802e05ea0fcc01703f101d600b807480f3005c03c40d5802e0352154c0170551021600b8084854b005c1524271802e09c2088c0170221031600b80c482b7005c0ad4123802e048a1bdc01713590da600b83b086cb005c636413f802e04fa0bec01702f90d8e00b911e86bf005c5254007802e001a008c01700210c9600b83248693005c7f54347802e3f521a2c0171dad0cc600b87448277005c09d4215802e08520a0c01702810c8e00b8ede8637005c72e4319802e390a180c0171c19092e00b824a85e7005c1df42e7802e375a170c0171c7d0b7e00b83d0841f005c10742c1802e4802153c017125d0a2e00b91c084cf005c8e140e5802e0392124c0170aad00ce00b8032845f005c8db420b802e46ea07dc8f511d50246048803f0e3606f2048c091007e003c063c71d0e220b12048c03f0e36092201fc03f19ea02446af835f001e487c6b38d611ad2003c4008147187e26043798b610f2e093c71987b501f6358c3388267062a3592048c03f1ace003c04885f119ea35a456a861b0c4e35746a587150c7a1c8c6b28a3717aa30fc1878797018e0af41058d628123003c01f8d610432051c05e94cb0516352a01fc091045e17c401f42798d123d52048c03f243e003a01fc03f012208ba139c24f072100fe01f800f1df2024430b861d1ae1023e6bd808f1aa502462ef803f807e17d2047c5431ece2d9a01fc03f0122023c3128ad6811f18940478ae515c62afc3ca87b3124e24ac3f388950e462a0c0bac3d3236a03ce0ff8278812306f401fc03f001e024405ec7230e2a0b12048c00f008618f443381a7147e1b9407986d68087185c3118d4e807f00fc3128adc807f003c3118d530c2e35cc31e81a910ce069c51f84d90dae1f2c3c687230602243a007c043007e2b54048800f017a1c440ba86211abd010e01f800f017a0244021822f02eb1e7c167863d0f9e51f40ba871b01b105d60fa81ad0b260dea06cc63d1f8a2dc4307403f801e02f4048879f059e1c7401f80d90e363bf20acc30b1f4d00fe1d28273007e005c1d2821704e60f9c71f40d9802e1e7c167863d1ebe1c443e78e6b1fc605d40fa8159135a0a9c307859114a50246007871b001e024405e80d91a96018c1608d4b00c635a467a87111aca3bf44f5863d28fa05d438e8d63187e2f5419b83c924520a8416f40d981b206f216fc6611241036605e800f01b20b0677e80170c7a3d7c34c87750aca15647ea929481b303640de42598f4e0d120dec6250c462b4a06cc0bd01b2))))) (q (q (q (ReplayFast.packedGroup 6 0x247c438892110f61e5c19b837f1e9e0a8c12a836d023e0052177c65705dd140e33a81310e522f543578bec88bf064c1bf81ea88a72a44592855515dd01a63f388ef0e5201a47898a8887c334f40348d22876b1e3428141cf87c2073a0eec51303b90c06180822e86fb1e1c22f422f9f9e08ba059c6db01650176343805c803700bc00d41e9876a07a2197c37d065d05862c38452825b1f7c096408b8f360582032c065011507760ee863480d31e64034431b8636128a2abcc530c3e31ba2aac54123690c067e783008aa337dca3a8dab1ce90f2e1df84e101c2296c1e5445f8f1a117c7e2446b8856116602b846a878303841e0445188b2114492584af05ce167c16f454f8ea606da2a5c447088a32da217c4df0a9610ba01dc03b046515363388e4f0b321f822a5c1c909bd151e643861d18d114ee6f58625164110be217861d0a6f34746348df117f2107c6664535a146162c1b245339bc2188457f44e7849e0d4473786968837072420d86150c422c3220dc4e7083514ae29586250c2e2a82295cc5f0c362a7a290c78d08a6140a28fcac90c4234c228dc92b112a249c3f3830f13223c4a28ccc630c3a320a288c47b0a22145e605861d17e514463cb87b3124e1f9c20f91b50a8a336a287ca7f0c422ec2286cc590c3e320a281c33d0286030418c43bb87761f3227fcbad0c4a29fa27dc63d1f960e261c487ce89ef3a4c23a86271b7113d655b862119b50dde1bb8b94889f1a14241844f0b22414a0d0c2310f4a18f45c880d9034207521dbc3b716fe187c5b744a781663c1c51944318f4a129a203c617080d0dee70f861f1b8d08be0a980230b46098c1174333846251ec3aa837a85ab0b54199420b806210c410544f195522ca454a8acf26fa2aea05fc263017d13be0f0848306311356293852928f5129e3aa86cc82f3129c0bc86270c36365a25cc4b90c3a189458b44b99bbe188457e43d9897242d41ec43b187622bfc3118af0876318943138d9e82f3129c1d88178885b10b426a44eb9906188455244e78c36380226fc4df160218846f144df8c3a189458d44d9a6ea4fb494544d59b42189c58043b38f1a1e1c92d83b289a3061477b44cf85964f72266c25f029626020dec33b037a3bda261c3030226033410d82e08983391c6cd86191ba5106620c8c62897733243118cbc88f734c4238c61d1a2d0a5614a864d03a90f4623d83d0878b1e4c23842eb85d60f146da43d187a22bea25cd0b515f912de04d81f50967296c1aa44af88b2114418c44ad80360a2a252c4a518ae188c63044ab990a187463344a58c3e187462844a386a60d6c0a78318893b01ac18c835488ef11dc310862718ad121e53086250903188c560447f953218946184421884231843108a9e88fb187c537447b8c4a188c5764477953a187c55144759d262c621ffc3ff18a2189c54f43ff8c4a188c54e43f987fe18941fc40b38f5602ca111ce0504463772239c4251fd22dfa01fc337007d11c63ca879718e111be30c861f1c050d863c18360845f0974117446d97a618645eb446788ce2bcc30c8b1088cf189c30d8db088bf18f422f44659c4e323460b8ce7083e34f222fc09b0f9d116e0a68980889b189c30d8c54887f2f3c69d82a1193d10f65f4861f181507ae0f58cda826704cc0d0863d03a910d60f082de8867163c145442f8392387c69a8c871822107c66f442d8c4a188c579442998be186462844258c4a187453a44218c4a38d220fc2a11e9d106e0e48b148833185c63c441384420b821f9c185031210421edc69d07b50d863c4863d06c2038a17bc2f7143a396a0b3c3f302cd1036028805503a5085610a81d287e30fc43a3948a8817190c33543d787ae36dc3118dde881310246f1861f1b41102630e8f0c880f188c6d84405878e3bca1ffcb6f0c4e29c21fcc62314dd0fa626280d1092d0f965cc861d17090f8ea2a92090ad90f7e1ef8b170c4e36da1efc6210c3e2bba1edc59d0f1d08a606880e10451031e3d483f3018d0f663118aee87af187430f8d9c87ab00c400f826487a3189c6cd43cb880214b41df43c58c46377214ac58b05290f064e8901708010efe2c281219d1a048430843b78c3a188c5b943b18c322bda1d6c5850f1d050e0aa81428757052c13243a98d9e1b342988fe68733185c30e8cd481b70e6406d4143828600ca1cec6250c2e2c321c8c7550ea603921bbc61d0bd22e02175c61f0c3a366a111ce050c4a2c520fcc33928e60e540dec2a706a5018e0de8062815326a4047c43b049e008a027c84921d500463a5874d01c9003e00785eb002100fe15087008023023c01f804f0022360c38d861f1ab1013e027803f00220e4413f81f90021013e027803f002206d40fc404f802202a40278abf0e3a20043888bc7185e33fc2ad8b54809f02a401f80110722013c0fcc71b0705013e00785d9029a0044400901b0e361ecc490887b009e16142d1843b1db204640c982230f4a1cfca3e82eb03f21b4c1bb4223995e0dfc624404f8e363e2c111837f13d2064c0ff9213009d0e4638e8010815300fc0088d7b0e3602a2111cc450c2a310a008c00f01aa00420e0cf61210d0046008800f03822afc2f383908383003c2f5800f0446179c0e086211b01070600785e70bb2088c00883830c42360c6b587b7125622543918bd9029a0c3c1e986f30656) (ReplayFast.packedGroup 6 0x225449388ef058e1c64390804316920f841888f671f1226dc1fd82bd0a2a03e41e383cf079a1c9c1038f631066020c4e788dc8087014c1638219028e07342f7871920d2074c3ff8721002e1e5c02387b3124e1f9c19d8f73299604240cf81a306da28f4057828b019e03449ec93dd01ba1a8435287c70f920ea49c1816d07c2010c6ea813108d90b1e02387970f66248443d80530432051c0e6819306fe005c2f782c7001e12ec2a58e4e858f014c0a3841d002e0b14163441d80a608640a381cd03a6107416d8f6d0f0e0cfc099441d80a608640a381d306ef0b6c7b94053802e014c1bb871f0e461072217c1bb150d1076111841d084a189430e855b1519107620d862116fe156c5f8441b94e2156c543437780a61c7c1bb43db82623e241ed861d16690f6e0988f8916650dde023801700a61c8c0e487970f6624ac44a871b085e09cc288800f06ee0cd63cb8f67062226dc1fd865f0792336a139c7970f6624ac44a891f2866093c7b683350a9a091420f83c920ba0fea122cbbd0ab62d2a029c01700a62baa047c69b27b61f42029c053002e1e5c02387b3125622540da808f03920edc38c840906223d9c15e89b707f6197c28a80f90e5a0f3c1e489c713964cda047c72100a7005c023808f15d600560e48053028e1e5c3d989210ce250cc1278359066a00544898575076e156c5f1861f17e1023e00b808f15d508be19d879704e650ca0f5c18906a5023e00b8797008e1ecc490887b028e023c11781eb06fe3a644f4422f828e1e5c3d9892b112a247ca19824f076e0d6419a854d0e3a10241888f6707f60f2420e408f802e427c19d809d1ee6096c6d480738036062c34a8867033a10dc01940178bce023c38f80470f2e1ecc047822f029a1c8449387e70bd23e5438c80730f4a08cc122825d04c6005c18c83da848b3e54012846105cd08ce7a68a0a845f1c843cb87b3124221ec7e78233045e0c040e48f1108aa11741458193034a0dfc7c5408f808e0534047845f0bd2115c39187970f6624ac44a800f0a0613d422d841b0e363984122842318162e54202c40527b9140e20f8c0b0c422a3a122c621048a29da22fc08f029a399422bc7971c9e50cc21d824f0049023e0a68797008e1ecc490887b10c63f3c047845702c20ed44ef91f1049e0abc0e48f11031a064c0e9837f012a2d3c52b8bc0855f3f3c0a68161076a0abc8f844578f2e011c04784570392014a22bc797008e17a40478fcf029a1ecc490887b0ac60d2c21d901120fa16742a8845706be18440c9837f1e8607aa22bcc811ee6117c788443d9dce3bbc37b8ec687b3018c0bc863d0f66249c3f3850307b21e94a3d851b0e4e29545f143e187c2188c2038beb2996107c66043e19b4214dc30c94cb1bb10e8e3118be68703187c65b41db997633045dd81db2369016e22b805a858f08643cb80470f66248443d84c1299606640fd84ba848b188459085451ecd014e0f5841f0879011e3cb80530702011c1f085e70f66249c4778721058e0e8c3128d1d17923d6c30d82bd048a344a1d1cac30c460e8a21fc61715890b1e1638625087d13b63d2837d0f1d10fe68e8d191f122d5a1f0c719008d01c63388563122626a419a8fac808f011c1f08d1700a6189456440478ce20f8402987970f6a01c42c08625008d01c63cb87b312420f8427687230ac601c421f44ed8bde0e021f0c5e70701031612d80c487030f84029838108e205346948e6708ba27421f0c38107c211c63d885f487c31e5c029814d1a52274421d8e4f0a3d0e0602985e906f10b1e5368acf1f122b2a08fc3c31efa0572029c11f0e3e014c08f85e7028e08642f787b1134e1c840d0c71903a606847e586f1147a3444061411f80a61e5c08f9069058e1ecc49089270ac623bc3f380710e36003ca3b8d3d07c213b469c40718b2e161ca3b8070823f014c10c8797028e07340c985ef08e2179c68b82c50f66326c08f8921066e0e022c0cbc90ab62d5a238c21927ce179ca17843f8b02345a163c5ef00a710fc02982c71a2a188c38f8d08858f10fc38f82c6887f014c238843f1eed161e68b86231a151606682898d19e911c63cb87b3124234546908d310c4615d43388d0904aa327439182c4887f11c4391861d179241cc28942c780a63dda0a8c3371fb1014e02981490b063e5473b8f4d003602a6145830080a71e5c3d989210ac6014c69880a928e9014e2f48587029216044ee81610f2e1ecc49088630c2a34ac2c28151076a0d54173818d00a60bec12794cb179e10fc16345878b02187c685458388ba08ba2c0c797011f50cc0478e4e8af7072466344498f2e2f2468b8b8f16ad05ce22481728af3015421145698ad22fda2b9cb3701de2d422b7cef3183e0fea2b6cb3717462d441878fbe8ad33bcc1e48cca8acb08cc0f6403b80763202253cb3f0c4229a21d1c71f158109163d283a281671b6c05984a7048a155612e8f6c8a272d6c30e8b56846708cc7e78455063513b630b8d2b057f18f415f441d996e150c66343df88aa0c621b6d233201a4f720f6cc8102a607b411940479502094453640158f2e393c8dc89210ce2244c20e891f0a9a46e449088f527ae1e5c7279433008e19c400a83b704a22ef2151c72307fd03f66cf861f1bc101ce07e838307be25e4098807309da15145f3411f99360a845e44015a372)) (q (ReplayFast.packedGroup 6 0x2ec206ec251061601fa054c01500761c8c054851901ba18745d89073167d03765d69073167502a600a87b9124200ec39180a909d6143c83984a6815305340b088630ac63f3c0e483b513be093c4d48c3716822ecc0ac8c2a8077005401d84a508ee005c119814901dd011e7ca80a88077005425284770bb205242ab8795002e274421d8e4f0a19005e75c8864802b00ec38f8047002a1e5c00b87b3124221ec06e85e70761037610c814701ba07ec0e640dd8432179c06e94cb197e188c66540dd96b215f200bc0171a19011e01d8015008e1c7c27b4047802a00ec0238797039203743d9892712561f9c44a87190ada15bc1e48bc319ba33b4953865f236903be1808f9509590376699861d0c3e346c2c18d0c809f150c8da403b802a00ec02780dd163e18942f38de881bb011c00a804f00761e5c06e87b312562254490887b03b603bc2f383b10332185c3128b0f157218f41e483fd07f607fc1878df909e1076e3cb87b312562254490886301de179c0988ef3061609447ab413194f218945c140ef952618942f38bf6809f00ec3cb80dd0f6624ac44a892110f6011c00a8219028e074c0e6819306fe013c60a8ce513022e7418b8404809f03743cb87b3124221ec0a3803b043207340c9837f03a602544318047002a0b14098403b8f2e03743d9892b112a011c00a803b009e2c7c60a8e1704064a9c5ce404f8f2e1ecc4958895123e21c4490887b03b63a1c2fb8207066e0f241bf91b304d60ff41b58ff90376046c549819b01de3bcc4158e33009d081e55c862119b9076e3cb87b31242158c74381db03d714cc312861d1631076e0a692110b0a139c4c0403b8f2e03743d9892b112a248443d8047002a051c0e4803b033e339201dc047002a03740e481470f2e1ecc4958895124221ec01d81990c3a33740cfc3c906fe3a641fe41998f2e1ecc49588950ad22e0a01ecc0f0c3a2fda01dc14700763afc0e487970f66248443d88630ac605841da91f113be049401e82b518f60254788819306fe04c65e18a5d16a100ee01d80fd81fa188c0cf403b8392051c3cb87b312562254490887b10c6158c01d8df713a20bec21d8ed9012a50c40c9857306fe29745e140dd802a34ec09885e71a3603743128acc81bb00543cb804701ba179c68d89e1058a328438d8d450c2e34b42ef8d250aea1ecc490892704aa1f9c33782bf1a8104c600a8d330262187468d4131802a34cc0988621159904c63cb80151a6634ec02380dd029a1ecc490856313c205841da803d13be0ad430a8d2c81bb005468680170c3e34ca023c723008e00541d880dd0bce189c3108db881bb179c23a40478e46005409880dd008e1e5c3d98921028e066443d819306fe32fc0d38daf0bce185c6cf4131808e1e5c3d9892110f6037400a81470332064c1bf821903a6179c31183771995037606e80150262067e30e8db88263188c06ec721002a03f43cb8047002a05247e7871d069610ec0988db91b7e371c5bb94310232093c6e18f6708a20372098c71d008e00541bd861f0bd22e5c00785411ecd018e68d861d1a65011e00a80471a66010c00a8d0d008e34cc00bc5e7002d011e00a861f0e46343200bc6231a35005600a871f002e177c00b80470262018c2ec819f0c4a18741118a8d0ab610920cfc1db03d5018e00b85df002e011c3cb87b31242067c098894d0bb221ec031861d045e132c0c9837f04e6336a031c7970f66248443d8063040e132c0c9837f048a3322117c2f726fa0e62103c2f70c2a4df466241eb8f2e1ecc490887b123e088c84d833707920dfc9be854d085e1d9a0edc33b0f2e1ecc490856304462c2c4d4824f1302052c09e841b0a6a188472f84b8808f005438f80170bbe076c00b85d90f2e011c23d41db8262005c2ec8448833f1c6c00a41318e460052084c625087d03e69cb84b2808f411402340dd8a8a003a059c7a70529005600b85df002901a631386191589018e5f8937d0af5005600b80dd00d2018c8dc892b112a249c3f388ef002e07242ec801501f20edc38c840907b60c441eb83fb01660f240ed40f98c46187c5f8841f198d01a6034801701bb176457540838f4e1f3a034c721002e176403191b9125622543cb871d1b5210241db8ef9066a3d9c1888e4f00d226dc279865f1b3101a6727861d0bc23eea031c0170bb2014e0298d050c3e3452029c61d0c463422023c5e1001d010e10c8312802f020c38f80dd01f2010c02980170f2e011c3d989270fce10b42f783d900c61894311806908a6067c54240dd8e32020e07c804300a6005c3cb80470212037404186250f2e1ecc4958895124e1f9c29d839d02ea2a3a041d0450105037606e84e9008e005c02180f90212014c32d87970f6624ac44a892110f604c411781eb0c360b8c12241eb9562107c54341318f2e1ecc49387e717e614ec0988de7033f1e9428d41098e36037207cc7210e4603760218053002e1e5c1e8817928660df412781eb06b1020e2f7800e8087010c38f80530432051c0e680430e363ebc9f380470f2e1ecc490887b03260dfc8348017124e1f9c0418273199211945e086170262335c15f8ce28107051c3cb87b31256225416294cb1302108c9ee83c70106185c6018ef31719020e5f98ef31701010e02387970f66248443d80530432051c0e6819306fe06d432d80171256) (q (ReplayFast.packedGroup 6 0x41e8d780b4820b48c4919840e81cf08bc002c005073e012c0028039873e0412002c039073e041c1a9833d26f600143d881dd25323e3c073871f07f1039e002839f020e0d6c01c8185001e0e7c1ad814b06a60cf49bd87b107ee077494c80e71f1e17d423180ad03ee008485d8fa91e0a026c50d907483bb0e7c0e8c9610be9039e1cf835326f61ec42fa80210e460be49cc80d1021e089c3e483b3092a06e201cc039073e103c0738005020e40a41cf83530f0e479439085fb03c900e61cf810706a6039c00287b1044240a43c587870f1a1bc401c8721039d039e1cf810706a60cf41ad814b23ca4dec002902908e225843c5871f0e4217ec1a280ad004207a417c868f0f0e1e343d890850de20cb411980d101ce3f2c27183f90d3e105c21c86bb087a07742e681d1052221cc8834107820e09841cf80050f6217d44b0802105f20cb4068825d04c6089412a91f5069e04f408780c9064a0a5438f8171246209cc3ab8fcb09c612a2139c7a504e50a563508107800a1ec484a800520520e7c3d885f512c2008417c825500aa0a54132832d260e00c4087810708d20af624982a382da003a14ac39f050f1ec42fa82d712c100161fb800484e708b4368410784ca00c412087a51d410206292839280970d6c02581830102041c20a422da706478c1164245848a0416082946c846708cc334841484ab0d5419781908073035c01c4007a4661e849c685fb003e00e400382008073153ca3d853120f100de35086ec800300e401b800080af015c02c835a848b061c1ad4239971211e45d04233821e4e220ffd1891dda12848ba40eb85da03ac7e68ee883bb462c8c186f7227106e67769189093e45fa0afc14306a903e65bd84c91725025e186808784a201fa002c0050be200841cf8961044a019c043800f15ca32d438f8721046635645f0923d02960a8404b80ad1efd021e01083e7073e019c07c8171037217c44b08225010e1c7c02f408787ce077411880871472334c1a486f3247a264c5ff408784620f9c1e381ff0e4e057c2ba862515562af4591879d010d057e6f68a2d199e31ac3388349066e057c104c2a117f507fe3d280e303c7078c31286171625078e581861b1bb507763749071215a07746e78625161107760ee872908f2463ca1d917e83bb06ec59341b98be22cb43128df4800b00142fa415189aa049a002c1710009049e1c989690829043636a907924621e341a940eba9ae126c7714005873e1e7c033800502ae05dc138832f06a90016002828701171c7c57540718cea1ca40454005873e261c03386d9001e001426f807115462be45828b15156a1e742ba80878ce2111c0a84071873e261c36c800f00ce1e7c2a2807104aa0f7420a83e7211a1f24007854500ee049c0014071873e261c033879f123612dc1cf8071030a0884086800280e351ec35d8415010e01c48549187208241b48bd8f9903c6046c11c80eb2545001626f839f130e1b64310800f0f3e00140dc829506aa0a8c3c6878b042208848e980030a820af412282711f623e0c50741b9873e261c36c80670f3e07fc1ee841505460f9c84687c900ee049e09e814b15d6049c4bf878b06d2081404680930a15049e298848f063e1962002c39f130e51ec35d86d9001e1e7c0028273054608842a78625143d00161cf898728f61c9c033891b096e1b64007879f03fe105418480870ebe241c03881270a9214f40024127a0da06e47cc4071811a04042a7400583fe001409381e7041220cc46a81dd0c6616c42d4861700e2377215ec531091e00ac0db42a387ba08cc20a4295830a061c20a8e9100ee403c85486d309424292139c185030e10540438ea484ab474c0c28002848b1f2483c41db83b608be06a822e84673bdc1ad84b7250226ea117c1fb040f2cac3128df283f717ac0fd410da3a204343e541fb8be207aa0edcd470be22b343108d328363376430d8b00835f101c33341ad88de36b430a8db682930524313861915150526542861b17c9031e06386270c322aca063ccb90c362aba034c0691a0e186c560402f818e1ea40a4863d01c606c429784e101b200bc0d641a194e6185c538414987d60eba078c7a901c502ce561861b1a25006e0638231035e092c07880e4802b005400d89af002a006c01d8aa70c42321201dc01b002a26bc00a801b007631cc2ec84aa8077006c00a80b318b600ec6498c8518721e543d989270fce12ac2f48c4b0a8a3f92059c015003600ec6498c851872150c4d8403b802a006c01d85d918ce185c63e80a99df202ca01dc0150036321463987950f6624842b184ab0c3e18540a48c5b18fa274421d845d19161c745da8f591685006e01d801b0152005438f83fe8077006c38f801b007608642f781470f621c84054801503420662021c44d153a1864550401b802a00ec2f3801b0086318c3128aa48087005401d85e7003611fc338852b07fe0df41518043031a06146008356808718f47e585ef1bf214e400787b91242249c2b184ff0fce51dc781401b802a00ec2f38219028e074c00d8c630832188c0ed8c588037051c01d821903a6073400d8043058a076c2838e970c92501c949922e83b7141c7e5401b828e00ec10c80150bce066400d8199299619c40e681330f0e372a0ccc9230851056618287cc8153179c01dc0a90e3e00ea077cbad0c3a) (ReplayFast.packedGroup 6 0x200400840058022001400f85d5073e234493e85dd1f7203dc04d80370e4600b4190872106921bcc244802b037d00de7dc927d01ee234417c821f065a043c205401f80220e7c00f871d006e09846034037800a178c00f8011073e001410b80d5028e06449f386f30b8e159c0df402d8946096c12f849c803f004410b839f082a012c008839f005a0c6c00f871f028e301c16a81d2805b00b4008839f027100b60168005009600441cf84c2805b00b402a8011073e001403a8355029e09940ff80c90482405401b4075805a03241a7820f067a099402892310f1601d405a81b880eb004415186f30dda28349b5821b03a50156008839f03d900b61cf8c07002100ae2b585292515004600885df0009004600285e300221c8c0af4011813e057c38d802b02be0e7c002805503a20044523802d02aa0d6c1aa8787020e142c028831909121c7c9c680a3036d00b629281268023057c0e8802b073e0014245802d06b63bdc1aa878d0f160cfc19e810706320a2c12f80510de60544245848d0a16171c2df81910422291411084d3277a0044096941e80ab00ac06a815f073e0204042805506b60d549189281020e142c05a8a4680ab057c06a802b010202140168a4700ea4a0402a80770a15021600c808d0126427c2fd850b0e42215203bc42710aa12441308ebc80eb291c1cf800506a61e1c19e810702960d1424483930a1604040db402d8056057c1cf8005091601d4391834f00aa1eac016812506d2405203ac39f06a6052c18c402b82be1c6c015402d869e099c09e808480570354015802d073e0014378807500ee0164131825f001e05b4064841523a6044203bc075073e01dc0af83550e3e0cf446d407782be1c7c00287a700ed032675e839280ef0e7c06a8075069e00ac01686f102be00141028077054e04c475e8393054501de102858d22ee06140e78415250201dc285407581aa00ac0af839f23ca0d6c1a9814b03ba0c62015c0190056032406b909f0bf6425c39082570de611a4151402d800a1eac1cf81db021a0d541a98055020a048c016824102161b443b6874100e9043600287ab021a0884089410d83c21e2c20a84110eda04320edc0050f56057c1cf81db03d20d5402a812304ba090411d81f283d30e7c0af80d503b60cfc19d81e10de60a2c0eec31f1615076e1a9896703c1048e1a78123027a0d920e8d09f0e4617ea0e7c1770ba506fe23182a2816b0e7c77b835b000a171c2df80b503bd06e675e83d50921057e06a8aea82ab0e7c098c1850829000e0568002822306141aa878d0f0e4a5a085c7ab06d21b52083c057042503e617882e9228503de3ba86990c8a190416040eb81f22e92073ca151eaa10ca069c1bf1cc5030e0568f1b232e458482a8edb225502b6056853f0a8a2de2056cb990a822dca01cca670c422cd2002c0390009026e0fe80d2800b026c00240ab9b2a35642a18d828137085c0a380e6800b0354002408981860554088404ba13e17ea01bc0eb001d008618c815e800f477c74f870e800b00e400387110009001e0038a4d000a0fdc1cf81f112c6479419e814b006e012c389818503ba4a647c785f50e2a008423180ad03ee12dc098404b800a012c01bc00703e21e1c1cf80050f8200dc38986ec806f001c4b183f3030a294417c839f03e21e1c3e0833d0f164794002803723be1aec3878717056100de003896307e607c419e8a4d281a1e1c3c584410009001e033800729aa42541cf80050e26001ca6a85f501ce0154002871508c600dc38b8265046600c415e403781ce015438b93070629001e01b9095006e1a8404480050dda1a0c1d0840f0442061472c92170f1a1c5c0034089800a50dc38986f30216061472c921724621e2c38b936b0e261c3c84886ec806f0e7c20a8005006e012e38986f2806f00141ee87bb01ce00dc17c8055069e1a0c36c878f0e2e0cb498380d10e9203da002c39f048a012c1cf8005020e02240a58a4d06a60cf404d8185020d026e38c83f72222105420883272532026c0558f8f0e36118c0fb8131a17641d47d48a1b1e0902260258089020f0e7c1aa8787059a4254073c39f04aa1042044c185000a40fc044804b073e44443ba80e700aa19ac38c93f103fe0a8a073c00500960e7c888903f0112039c02a87750ed21b3c33587190a620994018848e81cf015438c930681130e7c02589870be9012e1cf824500960e7c0e887730009021602a91e10f1e0aa433f826480970e7c002804b06b606143b984148097001437186dd073e1eec02580892432485c9c69097041e007c2498085082a103c10882210662003c0e787cb0a4e03aa042c0050dc6012c1cf808924321eec0f49097020a0494083808507b9022600287bb0dc6012c02a8185069e0fcc132903f0062090419381cf0f1e0b3c8ec404b8e3a001201cc39f048900161cf8005009600e4002c08901ce0e7c00281f1067a1e1c52687c103ba4a647c7813081cf00140fd86f30e3e0ec2044c005045e039c1cf808903b607ec2fa896100420be419680d1021e4eec0dc41ff9ba211a2044c0e704c202220fdc00503f5076e073800507ee1a8c81481da81cf0e7c00280e7044a1ec42fa896100420be4113832d021e07fc117cae10c4a3592113c39f050e0896002820729aa039e07386a1205107a61cf8e590672401c0f2c1770719)))) (q (q (ReplayFast.packedGroup 6 0x1e3438882971d1a1bac80584dd00660e7c03e83e300ae131201bc33d0f0e0ad401b80b2809f00fc58580d5000500fe0d08003803e000c01f804f0f1a01a418f8fc3076a027a027c01f06fa00fc00a81e3003e00fc00a8003029a1e1c0aa8156807f1c54001c08101b20204017801f0f1a1e1c4ed833f0e2200fc7468093009e2bac375832b067a1e1c15a8037209227442578002809f0d34027403f81021c4401f8e688103007c1be85e702f100be38f808115d603540174081834200be38f802f0e260362017c01f067e0df4017834f0e2600540ba828b1f2a0652017c719003e1c4c1be8195067e1c4c00a81750bca028c3788088803f04b41a98081005e03fc08d8013049e1c541e2801e82371c7c07fc02f01022baa064cd3f16ba03fc68f40c78e362baa017c14d005d02060d0819b025a00bc0e1863d018e1c4400a85e7027217bc2ae800f0dde118c04040c7805e070c0cd811b0bde0324063411b838618f4017811b08024e3c2f28fcb09f2031a0e1c02f029a05e40f181b18e2a00520cdc19b034317bc002419b8e3e00bc0a68713032b005402f40398f66248447a80391cca0654310847c832b2e5c1c78b4c830b068430d862516f9058e18687290ebe241c48488f511da058c7c48c2c82bf1794002412d831200be017835481ff03fc5e840438bd2381c4e8403f878a010a001c56700060e0a004c009174d00be017871b007d03fe61d8d431a4e328c19b879b0cde154c316409182be304a01fc0ff005e00fc048812d15d5057e0ca8e20825b1c4404640dd991238741cd8ce0813f0054009402f807e02441cf80ff009e0054736809f02560e140d880dd005d013e38a804f1cd104ae5cd862114f9013e375839f0656013c57581278bd227440c78e0720fa0a24756404f878a1bac575839f0f66249c3f3804f0bd227440c6800f0ace27340568fb30386431207fc03f01221c4c38f839f01b30054734404f94de29ec53a8a67009e29b2048c5f7073e196c31e85e701221c4400a80990ab2157406c93f30e321584826846300aa1bbc8cd90092342412c28e81e701fd02660c68fca8123179c1cf80910132032638a8015010a03243128ad0819300540c2808503b603240cd82070c4a0b9454b40998bce049c02f4091873e1c4c38f85ef0c7a057c0c687851f96026430585230ad61d5c095403f873e04b401f809081e330ec6a180f11a4d065670e82e51c3505666758c2d19a603c623c82b681231c44034c0151cf900fe096871b073e04b40eb8711002a01a40ca81dd0bce056401f80f10ce20944185807f0122330a0eecb930c3629f2078ccef01e232520edc62514f9075e38c812c807f2c4c57a8b09157a2c9c5558b2b0aee13243cc803e81e3384c0788e2c832b075c59c412d825a39f40ca812d873e04b41e280150e2a010a096c39f0bce04b20ebcbb7183a2f1454b80f1181104de2b3804b03a100265d28ba116722d4c09b800883a30c448b041958bce078a078c195073500fe33a803e816b39a405a8e6481573e541ea409f9c56306404f8d3f19d202ac647409ba6ea176c04d402f96561884710401b9ebe03c400d8749005d06e611887a5037106fe3d28f6304561b320ddc121062906e631e80d906ea077a0d8ca970c42304a0cbce0f19b23024709830f001102166678c6b1a3e2fec6fa80850155061669f818510fe065a0d6cccf035a347a0b3c7a902cd055e19e81570a41056669f8ce91c4a37b464781851c52392c3cd8337128d055e0ac81568333066469f41ad97f637b46fa908f1be5066e55e8625199d05761e1815d0779015602a823e818f18f4063860d0f0a057a0cccce90792323a0cbce291c563894766809f813e38a20c2c185191d02362f48585011a27420c2ce2919d24df460c415f8c7a057a0baca6312d627544cd8a17147629020afc155068d055e0ab90a712d627542e489b882a318f45e5878d0f0e05420aec3b90f8a1c3a0acc28d04fa05620aac6650711038626c93750c860384992415182663f120a4cd0f0c46347a0a1c1970cd504e60c2866a806f00dc0a141318362189430b8b10825b005438a812682431d243d280cb04561f32021c0431ccd046e2c28153024104662eb8258818f296c9c790191f95010e0a48467018e010c1e48fda81e7046465b8bbd0c3246d41e980f31989046630b8623177605d465c4117836a1ee44908927123e24ac43d87e710e2225408d8117134606645d68c51057e46d463284f30231045e3cb83c9022e3f6c59e411b90f606d430b8623022e248c0ba8baa822f1e5c4f483371e9e0f241bf826b1f223f6c0eb811b033620b408b4127890e10b41ff87b9124221ec093812d1562189c65b412d8c4a188c55741278f2e27a41e4837f1fb606ec091ca870c462a12088c61d19b5043666f861d1999042e64e861d193504263118cc6820f08dc1de4105948e087475b942d27dd03de73c815d01bf037c1598f7c819337bc3128b26816b38cc0d640b3895e0092055c30f0fd502360468372814711841ef409f99d20a8460c408d89ca3c2c1e087d4810b37cc1048cce810301548ba40759df6465c24f919480ab015403a8dec80ef042405940758886111c6e04055888a111c6d1404ba35a02aa01bc4dd077d00ae6e486231be9007e111943303d500462428683283d00161cf8245000a) (q (ReplayFast.packedGroup 6 0x21403c861d01222e6a01ac7870f1a1f2c30593c70f9d009e38a80238006002c01d80a9000600ec01180350096009c001803b028e002c10c815103a60b6c7b6404b800600ec38b8022806b000c005803b00461c740a38ebf0bd2179c2c2872106961bcc808907d006a00cc19182f50c22064c38b8015086a1bcc00785670512011c078807101ba012c30f912b18ba09bc6e24047815a08e48d24035814a07ba013c0151b79008e051804d002a36f402680150146002c0018147041a00d40b78ebf0bd216142b285a305f6063c68880230202033c06883f52776011c021800f20fa3db41428787009e21dc3e686ef0e4e02cc03a8027168a0f245ae404f9eda1bcc0f080b301850136389808d00061c4405185f5009a1e94341874903760484027404d8bea0cac0a386eb076e02cc2d983d5217e02e49c6804d18fd02e60c6818f03a6103451e83e9015d02ce7b68c070b6a063c75640a38006051c005821902a23f2c0e98a3d1ed900d60d2803481270cf42aa408d8006002c388832b028e08342f485e70b0a15942d1818f0302159c17d8023019e0fd404686f3001e41f40dd8289024e030a046c0030016159478881a5028e3afc02340818c3e18745f1400b8006002c7a38147042e258c01d833d1f5e4f9c38f826480f32d4c5e28cf119d6058c677405181ce0d62011c0af28c2008a01dc147042e0e7c4b1841503a6014416a402380a2008a00bcb310c462cca005c00300161c6c00b803b1d0a000c00b803b00161c6c03c40178e22002e001801701261e94046809b0102028c157800a8147020400180930f4a023404d80170016051c75f85d90bd2058429086f306b2049463d80a7260e0da4750409b828e08640e981cd02660cfc1ac82db0249024e00b80030102023400880931a5e185469b40938126002a008c6eb0006051c10c80110bde074c00785090a0e1ffc33593ef02d9024e37581471d7e17642f481610a420abc38a85e7001e124c1ac824f0b660224004819702b21854048408d8e3e020600b80811d0902266788c97174e05fc7178c211de6486c16e4081802e01e62f385ec80e333c464b839b1c5d005e0d880150006051c00b87a50d061d2409086d5238e265c0b282ff01720fd200bc071000636a473b85d9078a051c3d98921125621ec44a8f8b033e005a038c0150dea000c2f387150e261c5c4d387b91256225449387e7098206bc08b80f280d33ebc9c6402f8d0a082c3c781e10906109c02a917480234dd404d92b48007000c3d3801100d200bc32687cf03aa07d49de40698606425c089839f019a104a017c0030bbe00bc0344027978a33ac5a98c2d19d2009c15c402f8e220042013c88b0c59004600180110bc20012010c459217e0d62008c0210006004400940218042000c00a86830e92048438989a48043000c01080e1002a004e2ec80128043004400180210232091c57540218022000c00fc5d9161500462ef800380221c7401780810026004403c802f0102000c59686211c45000e00187a5002200bc04080710e2e0e1400f8f4d0b0a39a4736831f076a009c1d68021029a0da40c08359025e139c0c9812b11be239c2b18311250a225448384030ec60dfc32f8c88803f3d342c287211c362c8c6478d3f029a007c0468521060e03040c983ad030205ea040c081005e0044391805e81030044391800300e216141b084ec80e300bc0088723006f00dc589861915e900de313861b1b6500be0088723006e00bc57540378022068438b8014805f004438b802e802300dc0408013002200dc038808100061e942fd8089012611cc21081eb2136088c3cb91b90ab60cdc48f854d04da2fc2049c0050cf6024c3c7815b03e1024e05f86db09dd022601b8b0b0103068400840718022000c3d287490f9a1a0c002839f211a0c54027c4b50da9004601b800300221c4404f947d0e22005431e81e28023004401b800300261e9400a86830e9201c2008c03700061e94008804f0c7a13ec0dc81df03aa07d427c860e809f004400a81e280231c4c0084037806e000c3d2804f0b0a3d340a689d100ae0ad4046831f01820b9a02bcf4d0cf6028c1d6404f8bce015c73e403780061e94027803680af015c06a801480af000c02b87a5006f1a0c3a490b10e26020400287cb0f9a0f9c01b8659090a14b4147897e806f00dc1d640818e22000c3a487a50d0601c609086d503761c4c25a86f280af013c0af8014809f1c4c0af87110023032c32487a50e92038c7b18683037e04841fa86f30daa0bfc241801080732dec5c98b9f174a05cc5c34025a26e03ec7c440038072000c012803f8e462baa012c1a1007200940018723032900e6001871d004a00e400185e700f21c84095803f19121884555403f807e0e147348e7d1cda16147a6831f076a009c010814d018a0b9c0c084e7070e237c0c9928506fd00fe6748e291c563894647819900e100e60018025005f01e400a40258e2e000a010c02706a6096c010401f84060e2a001c01f0f1a0cf419f802f000617ec012804f000a0c7c38d8e8d00661bac27e900b09f201f42624025807e39a401f8003005e007c3c6878713b60f14027805715d617ec002833f0f0e1e3415a84af004a3a34392834d0796131c26d8271036e0f9c19382e1030626cc01c4057807e000c2fd8005005e007c19f833d0f0e) (ReplayFast.packedGroup 6 0x5b401c911b227a412c8048f05217646748cd82ef0f92043c0818e4901f208d408a800101d2076403240118006427c19d80070012051c8f885df0392007c13c800b1eda17642f0818d031e003c72080110b7216ec38880cb0dd605b4006856680230f0c0d187a70f1e1034094400b800e0024001833b23e2019c7b6836d0bb2051c0da87a7213e08f400582bb013a266415582cb05a204ec00a82ad08561c8c2f0818f00aa1bbc88d91571e0a0a4c1b3400b8012000c003833b23e2177c7b68147213e002c0e4801f062e1e9c2dc818d03960ee43e7400b867647c40a387a70f1e1fe494581c90cfa0c5c0c681cb07721f32004c0070f4e000c19d909f0012005c2c5864d001606240e793830379002e266898104b619342c587a70676427c77b80ed00664e0c0c085d28013000c00380670016005400480128017000c19d8011077a0fb41e18009000e1e9c84f82790016162c0d5824724b61e3c01781290cfa00a40a5802113020bf41a086eb0bc2091c007856702da5264022400b8676427c08f801f0015004600387a700060cec00883b9002e162c32686130f1e1c347d1401f8cfa014200bc009003e001a008c0030ae2001c3d383bb0106001a004c5df000f000c03380030676427c00380091eda069c43383c323f205a40ce818b147e1a54386800d00e500260118011013e005c39180032422005c003871d0046000c84f800904be096c0c5836d00220054018833b06a217a41a5800f0de6159c808835f06c60b7c2af818d031e011c10e80f10f8e133c01b40238022005400b8723004d005e0018017000e00440118009013e06a484f863d011e0fb4125809909a23f2a011c0170062000c00381a90676116c0148585056a049421187a502de0ef43e3871b043a290c37584f909fa140480585a306a2407c03640178022005401a805e80231c5c38a8011006a2baa008c03500be000c19d80070c7a041c1e380310e22032c375803500120db419580b100223bdc7c280230dd60cac80f8016802300c43758003065602c41b68351031a063c3dc892b112a0fe40698010806b000c0038031001248441a8804280631c7c38980d90e260054013c5e700bd00460918ef3004d00262bf8002800f002439180090e2e00540038e848013001c001800904fe051c001800700120044015c715039100460038003067600240088f6d039200ac6d4402f8d061d2418a91e712fd00ae77b83d5024a427c015842302523c0401781d3009228f405780d10bd204d41948497001e381c0b6402f838e0bea015c18d0819001e0088003067600247b683ef213e001c38e871107aa47dc0158153029e01ac8ec81c5084647841de87c707da0bcc335402b80060cec0048f6d0022001c38e83d5024a08642f381d3081a1654762831704ca478474b87c70779001e00180090022001c05e8715002a382c00180bd0e2a00542f386171bd9001e001800900220cec7b6836d07de427c003809d05a6096c16d871705ae0ef47bd801507da00cc63b815306a200c401587a5027e00bc9c186f30daa09243e4833280571bac0a48277005500c65bd86191725001e001800900220cec7b6909f024a0f54392800702a6053c03591d9084604a48fc91e1077a05740e287c70285001e001833b00123db4008872507aa049484f8ef7043217bc0e9840d031e418c09a800f147a0c5c094800702d9004638f8009028e004200ec2c306de3bca008c003213e002419d8f6d01263c5c13080110e2600542f6401181560502004c0090e460074001833b0022047c0188015006a08f422d81e28063000c0c48f84802300243918010803b1c7c004401180062604004871f001608f438a80348013004400480030676007408f804b0af2000c19d811f201a1e9484f845b027a052c1b4878f23b200c49c1844101ed012e3d280030676012c22d86810e2603da00ec0090006260400e871910ee002c38891f4803b000c1b6804b001608f42118035062a00743794035867600d473c401d8f4a1d2425a801c8097000c3d2833b0cf609743c787131cf2037c8de403981d600e41218ba080231c5c0084037826e0dc4849403581be05f2013c48115850026004814d02f1008e0c38c7e801300243898011802a00da004c00300122602005c33b07863df40be4009849e05e42f380b48007000c00580230e360024326824700223d1c01380348023000c00580a90013000c011800b0012009c3918010804f051c75f80051e8e085c2278faf0631004601380030016051c75f820d00121e940118011009a026c15a85f5009e012c0a3818d23e24e3410781e11f3e029c24284b10a16085486c875528f5012e0928faf03a6012c1b493070142121421880e4809f17d43d284b5097a12fc025818d271a3e7c053850b00f60752025c1250f4a3ebc0e98369260e02841c886d48023000c011800b028e3afc0048f6d02a214842fa81471d7e113c18c80a700fa016a004c0230e46008c00181470012085c1cf89630e3e01a2004c0030016051c75f802700461c6c00a804b049e16cc004804d002201c429085e9028e47c402782fa80e3005403c8009035a032430e8090809f005403c86eb065617d4082800f0b0a168c0788505011202442a281d0809b1c7c011404b804e0054001800b028e3afc011871b1eda0544290871f0192))) (q (ReplayFast.packedGroup 5 0xf5c4c4802505b200b426386510239007e06d80128037333c30e8ce08023000401c8bcd008a03bc0188009000e004c01980170056009c1e4888d111e21ec38a803d06220e9c014801106fe064c26588930fce158c3f5829b1fa21c7c28b89a90ebe093c393801f0036053c09f802109ae0802022c801002500e601887230071010e618861d186900fe59d861d167d00e620483b700a60c44009872105d61c5c07e86711ec21a4c1278147003d00de00983c7079209d401ac035021232ea01ac61d070100ce6d4872305ed00c638e802f8e36005a014cc0d0c3a2fd2013cbbd0c3a2efa009caeb00261c7c111401388e62bac00087230026094406384df061a1c540f5807f1352426c7b0806706f1008e3d1839713690086308824d0315007e6028000803b0c2c00e401ba41a08ac63a40199a6a187468e401380262fc43128a8c802f02041d18bf080271874136400f828e0e7c10b8c07001e4f9c9c640118ca21d4ca3d400f828a3eba005c5eb0001000e2f88001800220040014009982218745fc4007966a187459940038002002400380030e3a02dca3e80bb001e1adc2dc8eb0800f002438e8009000600043d480070016006c009800f0dbe17d2007c73f0e320e5419c805d07560d52005c00900061c6400383d50e7e51f40008339072a059c005865901ae14c41a182a4801700240018719000e0f540008339024a1ea42f385951d02006499f40038012001c001800106721ea41ca83f128b20792004c001072a0ce40058009074a0ab42ef800f03f2428c585400f8016002400080b702d6177c140839502e20ce4008800700de09940a58059032217841148969001e1bcc0b685bb063900460008339001600242ef8395074a3bfc2c58b0a8013002c000801100360024a39814d007d0026003800b00020024140801707aa4c1c00cc0190549005e003800100161ea400880130036022a009c14d056a015c4e84011800251cc0a68b0b000e004c130800128e61ea419c814d0e4611ac005825b0022007c0378283027a097c1ca81710bde003c116816d12be005a00fc001003e51ca008c001002651cc0a6800704c20044585401f872a0ce40bb8dfe802700041ca81710656004c001814d002f061403b82770261004e0038009000251cc0a586a1260d00462f786f2801700041ca87a906720024003890b036605dc1aa400980020e543d48339071a05dc001400781760002001d4730003000c84f833b000e1e9c0048ef900ce051c2ec91f11eda0db400583c3077a068c1f68011013a266412d836302760ab42c6827922ee4e0c00a87230f4e17840c68181031e003c37780550ba6) (q (ReplayFast.packedGroup 4 0x5c38f81c1000d007600780230002001400f801d0e3e144c04b847a803f002401183370002001418783c90fd60fec150829f053a223c44888930ac6218c43d885110ea1f9c38f837f003e00841288a5d1eb20a647c686931e26010407a85150ef219cc030836a80471c5400040098002001415d8013008a00ac0048023004a151c187803f00521464043802680531c7c00040278e2a12aa012c71b0001008e022800f00850076007806280030004002800f00a60edc1858da9003a093c12882eb04f6129401b83fb111e21ec3898022803b00140078053076e0c2c6d480131002129401b83fb003a223c14d886310f60b2404a8a13006a0dfc0c98bee8047003c02980050576004c0e480fd26fa00d2007c00f0076004a007c0130e3e003a010ce170c3a37a200fcb970c3a2e0a00bcb4d0c3a2d2a008c013000a0aec0e48ccb0c3a3372006cdf10c3a387a004cc250c3a30a2003c11119910016000801f000a00a400b801305ee1c7c28b802f001217dc00680270e2a00f4003802104d21264008802301dd00463948671066e00943cd826f1f12226447588ed0ac624244d486910eba094c2cc844a800b0044002802187420042002c9c30009007e39180178022005c000879f003e12946d480130e3a102438b80fd076e0e8400280671386) (ReplayFast.packedGroup 2 0x1800b000a001c00780010e360062002c011000a0034150800700121fac185802507c90036003802300021c6c0064011800e004c00282bb00460724000871b0219001e00980050576008c0e4800906ba003c00a8001003a042c008801b061e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37562 : (runProg 6 (evenMask 217) (s37562,get4 s37562 0) p37562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h52 h64 h76 h84 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s37562 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,Z7140,(R u1 Z4 1)⟩,⟨Z761,Z4502,Z761,Z761⟩,⟨(R (R Z1631 u28 28) u64 64),Z5285,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2321 u61 61),Z5817,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R Z190 u84 84),Z3596,(R Z7401 u28 28),(R Z190 u84 84)⟩,⟨Z958,Z4924,Z958,Z958⟩,⟨Z1791,Z5486,Z1791,Z1791⟩,⟨(R u121 Z2542 121),Z6771,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3823,(R Z7586 u52 52),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5018,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u118 Z1960 118),Z5595,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6858,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4171 u84 84),(R Z7753 u28 28),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1384,(R Z5151 u84 84),Z1384,Z1384⟩,⟨Z2105,Z5690,Z2105,Z2105⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6975,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3427,(R Z7178 u28 28),(R u65 Z25 65)⟩,⟨(R u76 Z801 76),Z4566,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1674 1),Z5310,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5848,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨Z288,Z3644,(R Z7442 u52 52),Z288⟩,⟨Z1032,Z4958,Z1032,Z1032⟩,⟨Z1831,Z5517,Z1831,Z1831⟩,⟨(R u118 Z2599 118),Z6792,(R u118 Z2599 118),(R u118 Z2599 118)⟩⟩,⟨⟨(R u65 Z418 65),Z3859,Z7615,(R u65 Z418 65)⟩,⟨Z1222,Z5044,Z1222,Z1222⟩,⟨(R u7 Z1997 7),Z5618,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u118 Z2816 118) 126),(R Z6883 u52 52),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨Z629,Z4330,(R Z7815 u52 52),Z629⟩,⟨(R u90 Z1433 90),(R Z5185 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2177 108),Z5714,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3046 121),Z7004,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R Z7252 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4644,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1715,Z5445,Z1715,Z1715⟩,⟨Z2432,Z6724,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z314 7),Z3696,Z7471,(R u7 Z314 7)⟩,⟨Z1088,Z4980,Z1088,Z1088⟩,⟨Z1863,Z5539,Z1863,Z1863⟩,⟨Z2648,(R Z6816 u52 52),Z2648,Z2648⟩⟩,⟨⟨Z473,Z3939,(R Z7680 u52 52),Z473⟩,⟨(R u121 Z1274 121),(R Z5096 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2042,Z5643,Z2042,Z2042⟩,⟨Z2857,Z6900,Z2857,Z2857⟩⟩,⟨⟨(R u46 Z665 46),Z4382,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5229,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 Z2221 108),Z5741,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7050,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3527,Z7300,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u90 Z908 90),Z4710,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1758,Z5466,Z1758,Z1758⟩,⟨(R (R Z2479 u44 44) u64 64),Z6745,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3776,(R Z7526 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z4998,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1920,Z5570,Z1920,Z1920⟩,⟨Z2700,(R Z6839 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R Z518 u12 12),Z4096,(R Z7725 u52 52),(R Z518 u12 12)⟩,⟨Z1353,(R Z5128 u84 84),Z1353,Z1353⟩,⟨Z2073,Z5666,Z2073,Z2073⟩,⟨(R (R Z2903 u52 52) u64 64),Z6939,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4456,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1583 127),Z5256,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5770,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3327,Z7096,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3385,(R Z7150 u52 52),(R u1 Z12 1)⟩,⟨(R Z783 u12 12),Z4514,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1640,Z5290,Z1640,Z1640⟩,⟨Z2339,Z5821,Z2339,Z2339⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3611,Z7412,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z967 u84 84),Z4928,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1802,Z5492,Z1802,Z1802⟩,⟨(R u121 Z2550 121),Z6779,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3828,(R Z7590 u28 28),(R u71 Z367 71)⟩,⟨Z1182,Z5027,Z1182,Z1182⟩,⟨(R u118 Z1969 118),Z5601,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2758,Z6863,Z2758,Z2758⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4180 u84 84),(R (R Z7761 u28 28) u52 52),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1389,(R Z5163 u84 84),Z1389,Z1389⟩,⟨(R u121 Z2119 121),Z5696,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),Z6985,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3443,(R Z7200 u52 52),(R u65 Z29 65)⟩,⟨Z808,Z4578,Z808,Z808⟩,⟨(R u65 Z1692 65),Z5424,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2370 46),Z5858,(R u46 Z2370 46),(R u46 Z2370 46)⟩⟩,⟨⟨Z293,Z3651,(R Z7448 u28 28),Z293⟩,⟨Z1049,Z4963,Z1049,Z1049⟩,⟨(R (R Z1844 u44 44) u52 52),Z5524,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2613,Z6800,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z428 65),Z3863,Z7624,(R u65 Z428 65)⟩,⟨(R Z1229 u84 84),Z5051,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2013 71),Z5625,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2826,Z6887,Z2826,Z2826⟩⟩,⟨⟨Z641,Z4340,(R Z7835 u52 52),Z641⟩,⟨Z1458,Z5210,Z1458,Z1458⟩,⟨Z2202,Z5725,Z2202,Z2202⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7014 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,Z7269,(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z4658,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z5449,Z1729,Z1729⟩,⟨(R u127 Z2437 127),(R Z6729 u52 52),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z318 71),Z3712,Z7494,(R u71 Z318 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4985,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1879,Z5545,Z1879,Z1879⟩,⟨Z2659,Z6821,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z479 76),Z3967,(R Z7692 u28 28),(R u76 Z479 76)⟩,⟨(R u121 Z1280 121),(R Z5104 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2049,Z5650,Z2049,Z2049⟩,⟨(R u127 Z2862 127),Z6910,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z683,Z4394,Z683,Z683⟩,⟨Z1554,Z5237,Z1554,Z1554⟩,⟨(R u108 Z2225 108),Z5750,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3257 127),(R Z7058 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3534,(R Z7353 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,(R Z4906 u84 84),Z919,Z919⟩,⟨Z1762,Z5470,Z1762,Z1762⟩,⟨(R u108 Z2498 108),Z6750,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u7 Z335 7),Z3784,Z7532,(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5004,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,Z5575,Z1924,Z1924⟩,⟨Z2713,(R Z6843 u28 28),Z2713,Z2713⟩⟩,⟨⟨(R u76 Z526 76),Z4114,(R Z7736 u28 28),(R u76 Z526 76)⟩,⟨(R Z1363 u28 28),(R Z5133 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2078,Z5670,Z2078,Z2078⟩,⟨(R u118 Z2908 118),(R Z6944 u52 52),(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨(R u7 Z725 7),Z4474,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1591,Z5262,Z1591,Z1591⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5775,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3339,(R Z7105 u52 52),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,(R Z7156 u52 52),(R u1 Z16 1)⟩,⟨(R u76 Z790 76),Z4530,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5295,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5832,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3616,Z7418,(R u71 (R u65 Z232 65) 71)⟩,⟨Z973,Z4932,Z973,Z973⟩,⟨Z1814,Z5499,Z1814,Z1814⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6783 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z386,Z3833,(R Z7596 u28 28),Z386⟩,⟨Z1200,Z5033,Z1200,Z1200⟩,⟨(R u7 Z1984 7),Z5608,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u118 Z2800 118) 126),Z6868,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4216,Z7773,(R u76 Z593 76)⟩,⟨Z1393,(R Z5169 u84 84),Z1393,Z1393⟩,⟨(R u121 Z2126 121),Z5702,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,(R Z6992 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3449,(R Z7217 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z819 1),Z4603,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),Z5433,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2423,Z6713,Z2423,Z2423⟩⟩,⟨⟨Z298,Z3663,Z7454,Z298⟩,⟨Z1070,Z4969,Z1070,Z1070⟩,⟨(R u108 Z1849 108),Z5528,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2635 u52 52),Z6807,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z440,Z3875,Z7636,Z440⟩,⟨(R Z1233 u84 84),(R Z5062 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u71 Z2021 71),Z5632,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2847 u63 63),(R Z6891 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z649,Z4356,Z649,Z649⟩,⟨(R (R Z1471 u30 30) u61 61),Z5215,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2208,Z5729,Z2208,Z2208⟩,⟨Z3071,Z7028,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3510,Z7275,(R u65 Z67 65)⟩,⟨Z877,Z4675,Z877,Z877⟩,⟨Z1740,Z5454,Z1740,Z1740⟩,⟨(R u127 Z2441 127),Z6735,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3738,(R Z7512 u28 28),(R u71 Z322 71)⟩,⟨Z1108,Z4989,Z1108,Z1108⟩,⟨Z1895,Z5556,Z1895,Z1895⟩,⟨Z2663,(R Z6829 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z484,Z4074,Z7705,Z484⟩,⟨(R u90 Z1328 90),(R Z5111 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2055,Z5656,Z2055,Z2055⟩,⟨(R u127 Z2866 127),(R Z6922 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4403,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1564,Z5245,Z1564,Z1564⟩,⟨Z2233,Z5761,Z2233,Z2233⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7072 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z157,Z3572,(R (R Z7360 u28 28) u52 52),Z157⟩,⟨Z928,(R Z4911 u84 84),Z928,Z928⟩,⟨Z1767,Z5476,Z1767,Z1767⟩,⟨(R u57 Z2512 57),Z6756,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3792,Z7547,(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5008,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1931,Z5584,Z1931,Z1931⟩,⟨(R Z2717 u84 84),Z6848,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4142 u84 84),(R Z7743 u28 28),(R u76 Z573 76)⟩,⟨Z1369,(R Z5140 u84 84),Z1369,Z1369⟩,⟨Z2082,Z5680,Z2082,Z2082⟩,⟨(R u118 Z2916 118),Z6954,(R u118 Z2916 118),(R u118 Z2916 118)⟩⟩,⟨⟨(R u71 Z740 71),Z4484,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1597 127),Z5270,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5783,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3353,Z7121,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R Z7165 u52 52),(R u65 Z20 65)⟩,⟨(R u76 Z797 76),Z4554,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1663 1),Z5301,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5840,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨Z268,Z3627,(R Z7434 u28 28),Z268⟩,⟨(R (R Z996 u28 28) u52 52),Z4953,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1818,Z5509,Z1818,Z1818⟩,⟨Z2589,Z6787,Z2589,Z2589⟩⟩,⟨⟨(R u1 Z395 1),Z3840,Z7609,(R u1 Z395 1)⟩,⟨Z1207,Z5038,Z1207,Z1207⟩,⟨(R u7 Z1992 7),Z5612,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u118 Z2809 118) 126),Z6875,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨Z620,Z4235,Z7800,Z620⟩,⟨(R u76 Z1426 76),(R Z5175 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u46 Z2141 46),Z5710,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3032 57),(R Z6996 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3472,Z7243,(R u1 Z37 1)⟩,⟨(R u1 Z827 1),Z4616,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1706,Z5439,Z1706,Z1706⟩,⟨Z2428,Z6718,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z306 7),Z3670,Z7465,(R u7 Z306 7)⟩,⟨Z1075,Z4975,Z1075,Z1075⟩,⟨Z1854,Z5534,Z1854,Z1854⟩,⟨Z2644,Z6811,Z2644,Z2644⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z3915,(R Z7647 u28 28),(R (R Z466 u12 12) u26 26)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5071 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2030,Z5638,Z2030,Z2030⟩,⟨(R Z2851 u63 63),Z6895,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z654,Z4364,Z654,Z654⟩,⟨Z1487,Z5223,Z1487,Z1487⟩,⟨(R u108 Z2216 108),Z5734,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7037,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,Z7294,(R u65 Z71 65)⟩,⟨(R Z888 u26 26),Z4698,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1753,Z5458,Z1753,Z1753⟩,⟨Z2449,Z6740,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z327 71),Z3757,(R Z7520 u52 52),(R u71 Z327 71)⟩,⟨(R u118 Z1118 118),Z4994,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z1905,Z5564,Z1905,Z1905⟩,⟨Z2694,Z6833,Z2694,Z2694⟩⟩,⟨⟨Z506,Z4084,Z7713,Z506⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5119 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2064,Z5661,Z2064,Z2064⟩,⟨Z2878,Z6934,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z710 7),Z4430,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1579 u63 63),Z5251,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5765,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3319,Z7082,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z164,Z3589,Z7380,Z164⟩,⟨Z940,(R Z4917 u84 84),Z940,Z940⟩,⟨Z1773,Z5482,Z1773,Z1773⟩,⟨(R u57 Z2524 57),(R Z6762 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3806,(R Z7578 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z5014,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u118 Z1953 118),Z5591,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2738,Z6853,Z2738,Z2738⟩⟩,⟨⟨(R u76 Z577 76),(R Z4154 u84 84),(R Z7748 u28 28),(R u76 Z577 76)⟩,⟨Z1376,(R Z5145 u84 84),Z1376,Z1376⟩,⟨(R u57 Z2091 57),Z5685,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2939 57),Z6966,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4492,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z5274,Z1614,Z1614⟩,⟨(R u46 Z2302 46),Z5793,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3372,(R Z7130 u28 28),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,Z7145,(R u1 Z5 1)⟩,⟨Z774,Z4504,Z774,Z774⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5286,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2332,Z5818,Z2332,Z2332⟩⟩,⟨⟨Z194,Z3606,Z7402,Z194⟩,⟨Z961,Z4925,Z961,Z961⟩,⟨Z1794,Z5488,Z1794,Z1794⟩,⟨(R u121 Z2544 121),Z6772,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3824,Z7587,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5019,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u118 Z1962 118),Z5596,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2748 118),Z6860,(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4172 u84 84),(R Z7754 u28 28),(R u76 Z583 76)⟩,⟨Z1385,(R Z5153 u84 84),Z1385,Z1385⟩,⟨(R u121 Z2112 121),Z5691,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3428,Z7194,(R u65 Z26 65)⟩,⟨(R u76 Z802 76),Z4570,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1675 1),Z5419,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5850,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩⟩,⟨⟨Z289,Z3645,(R Z7444 u28 28),Z289⟩,⟨Z1041,Z4959,Z1041,Z1041⟩,⟨(R (R Z1839 u44 44) u52 52),Z5519,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2602,Z6795,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z422 65),Z3860,(R Z7616 u52 52),(R u65 Z422 65)⟩,⟨Z1223,Z5045,Z1223,Z1223⟩,⟨(R u71 Z2007 71),Z5619,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u118 Z2818 118) 126),Z6884,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨Z631,Z4332,(R Z7821 u52 52),Z631⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5187 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5715,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3048 121),Z7006,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R (R Z7255 u28 28) u52 52),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z4650,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,Z5446,Z1723,Z1723⟩,⟨(R u127 Z2433 127),Z6725,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3706,(R Z7472 u52 52),(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4981,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z1864 108),Z5540,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2649,Z6817,Z2649,Z2649⟩⟩,⟨⟨(R u90 Z476 90),Z3947,(R Z7687 u52 52),(R u90 Z476 90)⟩,⟨(R u121 Z1276 121),(R Z5098 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2044,Z5645,Z2044,Z2044⟩,⟨Z2858,Z6901,Z2858,Z2858⟩⟩,⟨⟨(R u46 Z667 46),Z4384,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5231,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2222 108),Z5743,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 Z3254 127),(R Z7051 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3528,(R Z7305 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z910 90),Z4716,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1759,Z5467,Z1759,Z1759⟩,⟨(R u108 Z2485 108),(R Z6746 u52 52),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z332 71),Z3778,(R Z7528 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z4999,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1921,Z5572,Z1921,Z1921⟩,⟨Z2703,(R Z6840 u28 28),Z2703,Z2703⟩⟩,⟨⟨Z519,Z4103,(R Z7732 u52 52),Z519⟩,⟨Z1355,(R Z5130 u84 84),Z1355,Z1355⟩,⟨Z2074,Z5667,Z2074,Z2074⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6940,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4458,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1586 127),Z5258,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5771,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3328,Z7099,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3386,Z7152,(R u1 Z13 1)⟩,⟨(R Z784 u12 12),Z4524,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1649,Z5292,Z1649,Z1649⟩,⟨(R (R Z2342 u110 110) u125 125),Z5826,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3613,(R Z7413 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z968 u84 84),Z4929,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1805,Z5495,Z1805,Z1805⟩,⟨(R u121 Z2551 121),Z6780,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3829,(R Z7592 u28 28),(R u71 Z368 71)⟩,⟨Z1193,Z5029,Z1193,Z1193⟩,⟨(R Z1972 u110 110),Z5602,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2761,Z6864,Z2761,Z2761⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4182 u84 84),(R Z7762 u28 28),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1390,(R Z5165 u84 84),Z1390,Z1390⟩,⟨(R u121 Z2121 121),Z5698,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2962 121),Z6987,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3445,Z7208,(R u65 Z30 65)⟩,⟨Z811,Z4582,Z811,Z811⟩,⟨(R u65 Z1694 65),Z5425,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z5860,Z2401,Z2401⟩⟩,⟨⟨Z294,Z3656,(R Z7450 u28 28),Z294⟩,⟨Z1058,Z4964,Z1058,Z1058⟩,⟨Z1845,Z5525,Z1845,Z1845⟩,⟨Z2625,Z6801,Z2625,Z2625⟩⟩,⟨⟨(R u65 Z430 65),Z3864,(R Z7625 u52 52),(R u65 Z430 65)⟩,⟨(R Z1230 u84 84),Z5052,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u71 Z2016 71),Z5626,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2828,Z6888,Z2828,Z2828⟩⟩,⟨⟨Z644,Z4342,(R Z7842 u52 52),Z644⟩,⟨Z1461,Z5211,Z1461,Z1461⟩,⟨Z2204,Z5726,Z2204,Z2204⟩,⟨(R u121 Z3058 121),Z7017,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3503,(R Z7270 u52 52),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),Z4662,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,Z5450,Z1734,Z1734⟩,⟨Z2438,Z6730,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z319 71),Z3716,Z7496,(R u71 Z319 71)⟩,⟨Z1103,Z4986,Z1103,Z1103⟩,⟨Z1883,Z5547,Z1883,Z1883⟩,⟨Z2660,Z6822,Z2660,Z2660⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4056,(R Z7694 u28 28),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 Z1316 90),(R Z5105 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2052,Z5653,Z2052,Z2052⟩,⟨Z2863,Z6912,Z2863,Z2863⟩⟩,⟨⟨(R Z699 u94 94),Z4395,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1556,Z5239,Z1556,Z1556⟩,⟨Z2226,Z5754,Z2226,Z2226⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7059,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3545,(R Z7355 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z922,(R Z4907 u84 84),Z922,Z922⟩,⟨Z1763,Z5471,Z1763,Z1763⟩,⟨(R (R Z2504 u110 110) u128 128),Z6751,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z3786,Z7539,(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5005,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1925,Z5579,Z1925,Z1925⟩,⟨(R Z2714 u84 84),(R Z6845 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u76 Z529 76),Z4116,(R (R Z7739 u28 28) u52 52),(R u76 Z529 76)⟩,⟨(R Z1364 u28 28),(R Z5134 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2079,Z5673,Z2079,Z2079⟩,⟨Z2910,Z6946,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z733 71),Z4476,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1592 127),Z5265,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5776,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3341,Z7106,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3413,Z7157,(R u1 Z17 1)⟩,⟨(R u76 Z791 76),Z4535,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5296,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2347 u125 125),Z5833,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3617,(R Z7421 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z976,Z4933,Z976,Z976⟩,⟨Z1815,Z5503,Z1815,Z1815⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6784,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z387,Z3835,(R Z7603 u52 52),Z387⟩,⟨Z1203,Z5034,Z1203,Z1203⟩,⟨(R u7 Z1986 7),Z5609,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u118 Z2803 118) 126),Z6869,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨Z599,Z4224,Z7777,Z599⟩,⟨(R u90 Z1421 90),(R Z5170 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u121 Z2128 121),Z5703,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z6993 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3469,Z7220,(R u65 Z34 65)⟩,⟨(R u1 Z821 1),Z4610,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1701 65),Z5435,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2425 u63 63),Z6714,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z302 7),Z3665,(R Z7459 u52 52),(R u7 Z302 7)⟩,⟨Z1072,Z4971,Z1072,Z1072⟩,⟨Z1850,Z5529,Z1850,Z1850⟩,⟨Z2640,(R Z6808 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3881,(R Z7644 u28 28),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1234 u84 84),(R Z5063 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u71 Z2022 71),Z5634,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z6892,Z2848,Z2848⟩⟩,⟨⟨Z651,Z4358,Z651,Z651⟩,⟨(R (R Z1472 u30 30) u61 61),Z5216,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2209,Z5730,Z2209,Z2209⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7029 u52 52),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R Z7276 u52 52),(R u65 Z68 65)⟩,⟨Z880,Z4682,Z880,Z880⟩,⟨Z1743,Z5455,Z1743,Z1743⟩,⟨(R u127 Z2443 127),Z6737,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3742,Z7514,(R u71 Z324 71)⟩,⟨(R u118 Z1109 118),Z4991,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z1897,Z5557,Z1897,Z1897⟩,⟨Z2664,Z6830,Z2664,Z2664⟩⟩,⟨⟨(R u90 Z485 90),Z4078,Z7707,(R u90 Z485 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5113 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2057,Z5657,Z2057,Z2057⟩,⟨(R u127 Z2868 127),Z6923,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4408,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1574,Z5247,Z1574,Z1574⟩,⟨Z2241,Z5762,Z2241,Z2241⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7073,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z160,Z3574,Z7370,Z160⟩,⟨Z932,(R Z4913 u84 84),Z932,Z932⟩,⟨Z1768,Z5477,Z1768,Z1768⟩,⟨(R u57 Z2515 57),Z6757,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3801,Z7549,(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5009,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z1935 46),Z5587,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2718 u84 84),Z6849,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4144 u84 84),(R Z7745 u28 28),(R u76 Z574 76)⟩,⟨Z1372,(R Z5141 u84 84),Z1372,Z1372⟩,⟨Z2083,Z5681,Z2083,Z2083⟩,⟨(R u118 Z2917 118),Z6963,(R u118 Z2917 118),(R u118 Z2917 118)⟩⟩,⟨⟨(R u71 Z742 71),Z4486,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1598 127),Z5271,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5784,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3355,Z7122,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,Z7166,(R u65 Z21 65)⟩,⟨Z798,Z4560,Z798,Z798⟩,⟨(R u1 Z1666 1),Z5303,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5841,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨Z269,Z3633,Z7436,Z269⟩,⟨Z1023,Z4954,Z1023,Z1023⟩,⟨Z1819,Z5511,Z1819,Z1819⟩,⟨Z2590,Z6788,Z2590,Z2590⟩⟩,⟨⟨(R u1 Z398 1),Z3841,(R Z7610 u52 52),(R u1 Z398 1)⟩,⟨Z1210,Z5039,Z1210,Z1210⟩,⟨(R u7 Z1993 7),Z5613,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u118 Z2812 118) 126),(R Z6876 u52 52),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨Z621,Z4248,(R Z7801 u52 52),Z621⟩,⟨Z1427,(R Z5176 u84 84),Z1427,Z1427⟩,⟨(R (R Z2160 u44 44) u58 58),Z5711,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3033 57),(R Z6998 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3473,(R Z7246 u52 52),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z4624,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨Z2429,Z6720,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z308 7),Z3689,(R Z7466 u52 52),(R u7 Z308 7)⟩,⟨Z1076,Z4976,Z1076,Z1076⟩,⟨Z1856,Z5535,Z1856,Z1856⟩,⟨Z2645,Z6812,Z2645,Z2645⟩⟩,⟨⟨(R u76 Z467 76),Z3923,(R (R Z7650 u28 28) u52 52),(R u76 Z467 76)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5092 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2035,Z5639,Z2035,Z2035⟩,⟨Z2852,Z6896,Z2852,Z2852⟩⟩,⟨⟨(R u46 Z656 46),Z4372,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1490,Z5224,Z1490,Z1490⟩,⟨(R u108 Z2217 108),Z5735,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3105 108),Z7045,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨Z87,Z3522,Z7295,Z87⟩,⟨(R u90 Z895 90),Z4699,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1754,Z5460,Z1754,Z1754⟩,⟨Z2454,Z6741,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z328 71),Z3762,(R Z7523 u28 28),(R u71 Z328 71)⟩,⟨(R u118 Z1121 118),Z4995,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z1908,Z5566,Z1908,Z1908⟩,⟨Z2695,Z6834,Z2695,Z2695⟩⟩,⟨⟨Z512,Z4086,Z7715,Z512⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5120 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2069,Z5663,Z2069,Z2069⟩,⟨Z2888,Z6935,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z713 7),Z4442,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1580,Z5252,Z1580,Z1580⟩,⟨(R u108 Z2273 108),Z5766,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3321,Z7084,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3591,Z7398,(R Z166 u12 12)⟩,⟨Z942,(R Z4918 u84 84),Z942,Z942⟩,⟨Z1787,Z5483,Z1787,Z1787⟩,⟨(R u121 Z2535 121),Z6764,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3809,Z7580,(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5015,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1954,Z5592,Z1954,Z1954⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6854 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4162 u84 84),(R Z7749 u28 28),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1378,(R Z5146 u84 84),Z1378,Z1378⟩,⟨(R u57 Z2095 57),Z5687,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2941 57),Z6968,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4493,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5275,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2304 46),Z5794,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3373,(R Z7132 u28 28),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,Z7147,(R u1 Z6 1)⟩,⟨(R Z779 u12 12),Z4506,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1637,Z5288,Z1637,Z1637⟩,⟨Z2334,Z5819,Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3609,Z7404,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z964 u84 84),Z4926,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1797,Z5490,Z1797,Z1797⟩,⟨(R u121 Z2547 121),Z6773,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3825,(R Z7588 u28 28),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z5022,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1963,Z5598,Z1963,Z1963⟩,⟨(R u118 Z2749 118),(R Z6861 u52 52),(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4176 u84 84),(R (R Z7757 u28 28) u52 52),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1387,(R Z5154 u84 84),Z1387,Z1387⟩,⟨(R u121 Z2115 121),Z5694,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),(R Z6982 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3430,Z7195,(R u65 Z27 65)⟩,⟨(R u76 Z803 76),Z4571,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1680,Z5421,Z1680,Z1680⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5855,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨Z290,Z3647,(R Z7445 u28 28),Z290⟩,⟨Z1044,Z4960,Z1044,Z1044⟩,⟨(R (R Z1842 u44 44) u52 52),Z5521,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u118 Z2605 118),(R Z6796 u28 28),(R u118 Z2605 118),(R u118 Z2605 118)⟩⟩,⟨⟨(R u65 Z424 65),Z3861,Z7618,(R u65 Z424 65)⟩,⟨Z1224,Z5048,Z1224,Z1224⟩,⟨(R u71 Z2010 71),Z5621,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u118 Z2821 118),Z6885,(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨Z632,Z4334,(R Z7825 u52 52),Z632⟩,⟨(R u76 Z1439 76),(R Z5188 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2189,Z5722,Z2189,Z2189⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7009,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z7265,(R u1 Z44 1)⟩,⟨(R u65 Z851 65),Z4654,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,Z5447,Z1724,Z1724⟩,⟨Z2434,Z6726,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z316 7),Z3707,(R Z7481 u52 52),(R u7 Z316 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4983,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1867,Z5543,Z1867,Z1867⟩,⟨Z2655,Z6818,Z2655,Z2655⟩⟩,⟨⟨(R u76 Z477 76),Z3955,(R Z7689 u28 28),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),(R Z5100 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2047,Z5647,Z2047,Z2047⟩,⟨(R u127 Z2859 127),(R Z6907 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z679,Z4392,Z679,Z679⟩,⟨(R Z1499 u125 125),Z5233,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2223 108),Z5745,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3255 127),Z7055,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3530,Z7325,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u84 84),Z4722,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1760,Z5468,Z1760,Z1760⟩,⟨(R u108 Z2487 108),Z6747,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z333 71),Z3780,(R (R Z7529 u28 28) u52 52),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),Z5000,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1922,Z5573,Z1922,Z1922⟩,⟨Z2706,(R Z6841 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u76 Z523 76),Z4108,(R Z7733 u28 28),(R u76 Z523 76)⟩,⟨Z1358,(R Z5131 u84 84),Z1358,Z1358⟩,⟨Z2076,Z5668,Z2076,Z2076⟩,⟨(R u118 Z2905 118),Z6941,(R u118 Z2905 118),(R u118 Z2905 118)⟩⟩,⟨⟨(R u7 Z722 7),Z4462,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1588 127),Z5260,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u108 Z2279 108),Z5772,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3333,Z7100,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3388,Z7153,(R u1 Z14 1)⟩,⟨(R u76 Z785 76),Z4526,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1653 u94 94),Z5293,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5828,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3614,Z7415,(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z4930,Z969,Z969⟩,⟨Z1808,Z5496,Z1808,Z1808⟩,⟨Z2556,Z6781,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z369 71),Z3830,(R Z7594 u28 28),(R u71 Z369 71)⟩,⟨Z1195,Z5030,Z1195,Z1195⟩,⟨Z1977,Z5604,Z1977,Z1977⟩,⟨Z2764,Z6866,Z2764,Z2764⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4206,(R (R Z7766 u28 28) u52 52),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1391,(R Z5166 u84 84),Z1391,Z1391⟩,⟨(R u121 Z2123 121),Z5699,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2963 121),Z6989,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3446,Z7210,(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z4584,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5429,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2406,Z5864,Z2406,Z2406⟩⟩,⟨⟨Z295,Z3658,(R (R Z7451 u28 28) u52 52),Z295⟩,⟨Z1060,Z4966,Z1060,Z1060⟩,⟨(R u108 Z1846 108),Z5526,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2632,(R Z6804 u52 52),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z431 65),Z3866,(R Z7630 u52 52),(R u65 Z431 65)⟩,⟨(R Z1231 u84 84),Z5054,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u71 Z2018 71),Z5628,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2829,Z6889,Z2829,Z2829⟩⟩,⟨⟨Z646,Z4351,Z646,Z646⟩,⟨(R (R Z1469 u30 30) u61 61),Z5212,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2206,Z5727,Z2206,Z2206⟩,⟨(R u121 Z3059 121),Z7019,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,Z7272,(R u65 Z64 65)⟩,⟨Z859,Z4666,Z859,Z859⟩,⟨Z1735,Z5451,Z1735,Z1735⟩,⟨(R u127 Z2439 127),Z6731,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z320 71),Z3718,(R Z7499 u52 52),(R u71 Z320 71)⟩,⟨Z1105,Z4987,Z1105,Z1105⟩,⟨Z1893,Z5548,Z1893,Z1893⟩,⟨Z2661,Z6823,Z2661,Z2661⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4064,(R (R Z7695 u28 28) u52 52),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 Z1317 90),(R Z5108 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2053,Z5654,Z2053,Z2053⟩,⟨Z2864,Z6919,Z2864,Z2864⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4396,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1558,Z5240,Z1558,Z1558⟩,⟨Z2228,Z5758,Z2228,Z2228⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7061,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3547,(R Z7357 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,(R Z4908 u84 84),Z924,Z924⟩,⟨Z1764,Z5473,Z1764,Z1764⟩,⟨Z2507,Z6753,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z337 7),Z3787,Z7541,(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5006,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z1926 46),Z5581,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z2715 u84 84),(R (R Z6846 u28 28) u52 52),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨Z531,(R Z4131 u84 84),(R Z7741 u28 28),Z531⟩,⟨(R Z1365 u28 28),(R Z5136 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2080,Z5675,Z2080,Z2080⟩,⟨Z2911,Z6948,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z736 71),Z4478,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1594 127),Z5268,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u108 Z2285 108),Z5777,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3351,Z7111,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,Z7158,(R u1 Z18 1)⟩,⟨(R u76 Z795 76),Z4542,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5299,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5835,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨Z247,Z3619,Z7427,Z247⟩,⟨Z982,Z4934,Z982,Z982⟩,⟨Z1816,Z5504,Z1816,Z1816⟩,⟨(R (R Z2584 u52 52) u58 58),Z6785,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z3837,Z7605,(R u1 Z389 1)⟩,⟨Z1205,Z5036,Z1205,Z1205⟩,⟨(R u7 Z1987 7),Z5610,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u118 Z2806 118) 126),(R Z6872 u52 52),(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨Z609,Z4226,(R Z7780 u52 52),Z609⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5172 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2131,Z5705,Z2131,Z2131⟩,⟨(R u57 Z3021 57),(R Z6994 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨Z35,Z3470,Z7222,Z35⟩,⟨(R u1 Z823 1),Z4612,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z5436,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2426 u63 63),Z6715,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z304 7),Z3666,Z7461,(R u7 Z304 7)⟩,⟨Z1073,Z4972,Z1073,Z1073⟩,⟨(R u108 Z1852 108),Z5530,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2642,Z6809,Z2642,Z2642⟩⟩,⟨⟨(R Z462 u12 12),Z3899,(R Z7645 u28 28),(R Z462 u12 12)⟩,⟨Z1235,(R Z5066 u84 84),Z1235,Z1235⟩,⟨(R u71 Z2023 71),Z5635,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2849 u63 63),Z6893,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z652,Z4360,Z652,Z652⟩,⟨Z1484,Z5218,Z1484,Z1484⟩,⟨(R Z2210 u44 44),Z5732,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7030,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R Z7285 u52 52),(R u65 Z69 65)⟩,⟨(R Z885 u26 26),Z4695,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1746,Z5456,Z1746,Z1746⟩,⟨(R u127 Z2444 127),(R Z6738 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3750,Z7515,(R u71 Z325 71)⟩,⟨Z1114,Z4992,Z1114,Z1114⟩,⟨Z1899,Z5559,Z1899,Z1899⟩,⟨Z2665,Z6831,Z2665,Z2665⟩⟩,⟨⟨(R u90 Z486 90),Z4080,Z7709,(R u90 Z486 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5115 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2058,Z5658,Z2058,Z2058⟩,⟨(R u127 Z2869 127),Z6925,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z705,Z4416,Z705,Z705⟩,⟨(R Z1577 u63 63),Z5248,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u108 Z2269 108),Z5763,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3317,Z7075,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3575,(R Z7375 u52 52),(R Z162 u12 12)⟩,⟨Z935,(R Z4914 u84 84),Z935,Z935⟩,⟨Z1770,Z5478,Z1770,Z1770⟩,⟨(R u57 Z2518 57),Z6759,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3803,(R Z7550 u52 52),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5010,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1937,Z5588,Z1937,Z1937⟩,⟨Z2719,Z6850,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z575 76),(R Z4146 u84 84),(R (R Z7746 u28 28) u52 52),(R u76 Z575 76)⟩,⟨Z1374,(R Z5142 u84 84),Z1374,Z1374⟩,⟨(R u57 Z2086 57),Z5683,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u118 Z2920 118),Z6964,(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨(R u71 Z745 71),Z4488,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1600,Z5272,Z1600,Z1600⟩,⟨(R u108 Z2289 108),Z5786,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3357,Z7123,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R Z7170 u52 52),(R u65 Z22 65)⟩,⟨Z799,Z4562,Z799,Z799⟩,⟨(R u1 Z1668 1),Z5305,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5845,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨Z270,Z3635,Z7437,Z270⟩,⟨Z1025,Z4955,Z1025,Z1025⟩,⟨Z1822,Z5514,Z1822,Z1822⟩,⟨Z2596,Z6790,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z402 1),Z3854,Z7611,(R u1 Z402 1)⟩,⟨Z1212,Z5040,Z1212,Z1212⟩,⟨(R u7 Z1995 7),Z5614,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u118 Z2813 118) 126),Z6877,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨Z625,Z4316,(R Z7806 u52 52),Z625⟩,⟨(R u76 Z1430 76),(R Z5179 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2164 108),Z5712,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3034 57),(R (R Z6999 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3475,(R Z7249 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),Z4631,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1713,Z5443,Z1713,Z1713⟩,⟨(R u127 Z2430 127),(R Z6721 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z309 7),Z3690,Z7467,(R u7 Z309 7)⟩,⟨Z1077,Z4977,Z1077,Z1077⟩,⟨(R u108 Z1858 108),Z5536,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2646,Z6813,Z2646,Z2646⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3927,(R Z7665 u52 52),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5094 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2036,Z5640,Z2036,Z2036⟩,⟨(R u127 Z2853 127),Z6898,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z657,Z4374,Z657,Z657⟩,⟨(R (R Z1495 u94 94) u125 125),Z5225,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2219 108),Z5736,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3107 108),Z7046,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R Z7297 u28 28),Z88⟩,⟨(R u90 Z899 90),Z4700,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1755,Z5462,Z1755,Z1755⟩,⟨Z2463,Z6742,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z329 71),Z3763,(R Z7524 u28 28),(R u71 Z329 71)⟩,⟨(R Z1123 u94 94),Z4996,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1914,Z5568,Z1914,Z1914⟩,⟨Z2697,(R Z6837 u52 52),Z2697,Z2697⟩⟩,⟨⟨(R Z514 u12 12),Z4092,(R Z7716 u52 52),(R Z514 u12 12)⟩,⟨Z1341,(R Z5125 u84 84),Z1341,Z1341⟩,⟨Z2070,Z5664,Z2070,Z2070⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6936 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4448,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1581,Z5253,Z1581,Z1581⟩,⟨(R u108 Z2274 108),Z5768,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3323,Z7088,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3593,Z7399,(R u76 Z182 76)⟩,⟨Z943,(R Z4919 u84 84),Z943,Z943⟩,⟨Z1788,Z5484,Z1788,Z1788⟩,⟨(R u121 Z2538 121),Z6766,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3818,Z7581,(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5016,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u118 Z1956 118),Z5593,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6856,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4166 u84 84),(R Z7751 u28 28),(R u76 Z580 76)⟩,⟨Z1379,(R Z5149 u84 84),Z1379,Z1379⟩,⟨(R u57 Z2097 57),Z5688,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2945 57),(R Z6969 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4494,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5282,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2306,Z5808,Z2306,Z2306⟩,⟨Z3375,(R (R Z7135 u28 28) u52 52),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,Z7149,(R u1 Z7 1)⟩,⟨(R Z780 u12 12),Z4508,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1638,Z5289,Z1638,Z1638⟩,⟨Z2336,Z5820,Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3610,Z7406,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z966 u84 84),Z4927,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1799,Z5491,Z1799,Z1799⟩,⟨(R u121 Z2548 121),Z6774,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3827,(R Z7589 u28 28),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5026,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u118 Z1966 118),Z5600,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2757,Z6862,Z2757,Z2757⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4178 u84 84),(R Z7760 u28 28),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1388,(R Z5155 u84 84),Z1388,Z1388⟩,⟨(R u121 Z2117 121),Z5695,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),Z6984,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3441,Z7197,(R u65 Z28 65)⟩,⟨Z804,Z4574,Z804,Z804⟩,⟨(R u65 Z1689 65),Z5422,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5857,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨Z291,Z3649,(R Z7446 u28 28),Z291⟩,⟨Z1046,Z4962,Z1046,Z1046⟩,⟨(R (R Z1843 u44 44) u52 52),Z5522,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2610 u122 122),Z6799,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z3862,(R Z7621 u52 52),(R u65 Z427 65)⟩,⟨Z1228,Z5049,Z1228,Z1228⟩,⟨(R u71 Z2012 71),Z5623,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2825,Z6886,Z2825,Z2825⟩⟩,⟨⟨Z635,Z4338,(R Z7830 u52 52),Z635⟩,⟨Z1447,(R Z5190 u84 84),Z1447,Z1447⟩,⟨Z2200,Z5723,Z2200,Z2200⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7011,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,Z7267,(R u1 Z45 1)⟩,⟨(R u65 Z853 65),Z4655,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,Z5448,Z1726,Z1726⟩,⟨(R u127 Z2435 127),Z6728,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3708,(R Z7491 u28 28),(R u7 Z317 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4984,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1871,Z5544,Z1871,Z1871⟩,⟨Z2658,(R Z6819 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z3963,(R Z7690 u28 28),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u121 Z1279 121),(R Z5103 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2048,Z5648,Z2048,Z2048⟩,⟨(R u127 Z2860 127),Z6909,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z680,Z4393,Z680,Z680⟩,⟨Z1553,Z5235,Z1553,Z1553⟩,⟨(R u108 Z2224 108),Z5747,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3256 127),Z7056,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3531,(R Z7333 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z4904 u84 84),Z917,Z917⟩,⟨Z1761,Z5469,Z1761,Z1761⟩,⟨Z2489,Z6749,Z2489,Z2489⟩⟩,⟨⟨Z334,Z3783,(R Z7530 u28 28),Z334⟩,⟨(R u7 Z1139 7),Z5002,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1923,Z5574,Z1923,Z1923⟩,⟨Z2709,(R Z6842 u28 28),Z2709,Z2709⟩⟩,⟨⟨(R u76 Z525 76),Z4110,(R Z7734 u28 28),(R u76 Z525 76)⟩,⟨Z1361,(R Z5132 u84 84),Z1361,Z1361⟩,⟨Z2077,Z5669,Z2077,Z2077⟩,⟨(R u118 Z2907 118),Z6943,(R u118 Z2907 118),(R u118 Z2907 118)⟩⟩,⟨⟨(R u7 Z723 7),Z4470,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1589 127),Z5261,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5774,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3335,Z7102,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,Z7155,(R u1 Z15 1)⟩,⟨Z788,Z4528,Z788,Z788⟩,⟨(R (R Z1654 u94 94) u128 128),Z5294,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5830,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3615,Z7416,(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,Z4931,Z971,Z971⟩,⟨Z1813,Z5497,Z1813,Z1813⟩,⟨Z2560,Z6782,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z370 71),Z3832,(R (R Z7595 u28 28) u52 52),(R u71 Z370 71)⟩,⟨Z1197,Z5032,Z1197,Z1197⟩,⟨(R u7 Z1981 7),Z5606,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2771 u125 125),(R Z6867 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4214,(R (R Z7768 u28 28) u52 52),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1392,(R Z5168 u84 84),Z1392,Z1392⟩,⟨(R u121 Z2125 121),Z5700,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6990 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3447,Z7216,(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z4594,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5431,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2408,Z5866,Z2408,Z2408⟩⟩,⟨⟨Z296,Z3661,Z7453,Z296⟩,⟨Z1067,Z4968,Z1067,Z1067⟩,⟨Z1847,Z5527,Z1847,Z1847⟩,⟨(R Z2634 u52 52),Z6806,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z436,Z3868,(R Z7632 u52 52),Z436⟩,⟨Z1232,(R Z5061 u84 84),Z1232,Z1232⟩,⟨(R u71 Z2019 71),Z5630,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2831,Z6890,Z2831,Z2831⟩⟩,⟨⟨Z647,Z4354,Z647,Z647⟩,⟨(R (R Z1470 u30 30) u61 61),Z5214,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2207,Z5728,Z2207,Z2207⟩,⟨(R u121 Z3060 121),(R Z7020 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z7273,(R u65 Z66 65)⟩,⟨Z864,Z4674,Z864,Z864⟩,⟨Z1739,Z5452,Z1739,Z1739⟩,⟨Z2440,Z6733,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z321 71),Z3722,(R Z7502 u28 28),(R u71 Z321 71)⟩,⟨(R u118 Z1106 118),Z4988,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨Z1894,Z5549,Z1894,Z1894⟩,⟨Z2662,Z6824,Z2662,Z2662⟩⟩,⟨⟨(R u90 Z483 90),Z4068,Z7698,(R u90 Z483 90)⟩,⟨(R u90 Z1322 90),(R Z5109 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2054,Z5655,Z2054,Z2054⟩,⟨(R u127 Z2865 127),Z6920,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4401,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1559,Z5241,Z1559,Z1559⟩,⟨Z2232,Z5759,Z2232,Z2232⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7070,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3550,(R Z7359 u28 28),Z141⟩,⟨Z926,(R Z4910 u84 84),Z926,Z926⟩,⟨Z1765,Z5474,Z1765,Z1765⟩,⟨(R u57 Z2509 57),(R Z6754 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3789,Z7546,(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z5007,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1928,Z5582,Z1928,Z1928⟩,⟨(R Z2716 u84 84),(R Z6847 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z545,(R Z4136 u84 84),(R Z7742 u28 28),Z545⟩,⟨Z1368,(R Z5138 u84 84),Z1368,Z1368⟩,⟨Z2081,Z5678,Z2081,Z2081⟩,⟨Z2914,Z6952,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z739 71),Z4482,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1595 127),Z5269,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5781,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3352,Z7120,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,Z7164,(R u65 Z19 65)⟩,⟨(R u76 Z796 76),Z4548,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1659,Z5300,Z1659,Z1659⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5839,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩⟩,⟨⟨Z267,Z3620,(R Z7432 u52 52),Z267⟩,⟨(R (R Z992 u28 28) u52 52),Z4935,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1817,Z5506,Z1817,Z1817⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6786,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z3839,Z7607,(R u1 Z392 1)⟩,⟨Z1206,Z5037,Z1206,Z1206⟩,⟨(R u7 Z1990 7),Z5611,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u118 Z2807 118) 126),Z6873,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨Z615,Z4228,(R Z7789 u52 52),Z615⟩,⟨(R u90 Z1424 90),(R Z5174 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2136,Z5709,Z2136,Z2136⟩,⟨(R u57 Z3022 57),(R Z6995 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3471,Z7241,(R u1 Z36 1)⟩,⟨(R u1 Z825 1),Z4614,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),Z5437,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2427 u63 63),Z6716,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z305 7),Z3668,Z7463,(R u7 Z305 7)⟩,⟨Z1074,Z4973,Z1074,Z1074⟩,⟨(R u108 Z1853 108),Z5532,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2643,Z6810,Z2643,Z2643⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z3903 u84 84),(R Z7646 u28 28),(R (R Z464 u12 12) u26 26)⟩,⟨(R u57 Z1248 57),(R Z5069 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2024,Z5636,Z2024,Z2024⟩,⟨(R Z2850 u63 63),Z6894,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z653,Z4362,Z653,Z653⟩,⟨Z1485,Z5220,Z1485,Z1485⟩,⟨(R Z2213 u44 44),Z5733,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7034 u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,Z7293,(R u65 Z70 65)⟩,⟨Z887,Z4696,Z887,Z887⟩,⟨Z1751,Z5457,Z1751,Z1751⟩,⟨(R u127 Z2446 127),Z6739,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z326 71),Z3756,Z7517,(R u71 Z326 71)⟩,⟨(R u118 Z1115 118),Z4993,(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨Z1902,Z5560,Z1902,Z1902⟩,⟨Z2693,Z6832,Z2693,Z2693⟩⟩,⟨⟨Z493,Z4082,(R Z7710 u52 52),Z493⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5117 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2061,Z5660,Z2061,Z2061⟩,⟨Z2874,Z6932,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z707 7),Z4422,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u63 63),Z5250,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u108 Z2270 108),Z5764,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3318,Z7077,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3579,Z7378,(R Z163 u12 12)⟩,⟨Z938,(R Z4915 u84 84),Z938,Z938⟩,⟨Z1771,Z5481,Z1771,Z1771⟩,⟨(R u57 Z2521 57),Z6761,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3805,(R Z7559 u52 52),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),Z5013,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1951,Z5590,Z1951,Z1951⟩,⟨Z2735,Z6851,Z2735,Z2735⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4150 u84 84),(R Z7747 u28 28),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1375,(R Z5144 u84 84),Z1375,Z1375⟩,⟨(R u57 Z2089 57),Z5684,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2923,Z6965,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z746 71),Z4490,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z5273,Z1606,Z1606⟩,⟨Z2295,Z5789,Z2295,Z2295⟩,⟨Z3359,(R Z7126 u52 52),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3425,Z7173,(R u65 Z23 65)⟩,⟨Z800,Z4564,Z800,Z800⟩,⟨(R u1 Z1672 1),Z5307,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5847,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩⟩,⟨⟨Z287,Z3642,Z7439,Z287⟩,⟨Z1028,Z4956,Z1028,Z1028⟩,⟨Z1825,Z5515,Z1825,Z1825⟩,⟨(R u118 Z2598 118),(R Z6791 u52 52),(R u118 Z2598 118),(R u118 Z2598 118)⟩⟩,⟨⟨(R u1 Z405 1),Z3858,Z7613,(R u1 Z405 1)⟩,⟨Z1217,Z5043,Z1217,Z1217⟩,⟨(R u7 Z1996 7),Z5615,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u118 Z2815 118) 126),(R Z6881 u52 52),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨Z628,Z4322,(R Z7810 u52 52),Z628⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5181 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2171,Z5713,Z2171,Z2171⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7002,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z7250 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),Z4642,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1714,Z5444,Z1714,Z1714⟩,⟨Z2431,Z6723,Z2431,Z2431⟩⟩,⟨⟨(R u7 Z312 7),Z3691,Z7469,(R u7 Z312 7)⟩,⟨Z1079,Z4979,Z1079,Z1079⟩,⟨(R u108 Z1861 108),Z5538,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2647,Z6815,Z2647,Z2647⟩⟩,⟨⟨(R u90 Z472 90),Z3931,Z7668,(R u90 Z472 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5095 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2041,Z5641,Z2041,Z2041⟩,⟨(R u127 Z2856 127),(R Z6899 u52 52),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z663,Z4376,Z663,Z663⟩,⟨(R (R Z1496 u94 94) u125 125),Z5228,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2220 108),Z5739,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u108 Z3117 108),Z7048,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3525,Z7298,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z907 90),Z4703,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1756,Z5465,Z1756,Z1756⟩,⟨(R u46 Z2469 46),Z6743,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u71 Z330 71),Z3775,(R Z7525 u28 28),(R u71 Z330 71)⟩,⟨Z1129,Z4997,Z1129,Z1129⟩,⟨Z1919,Z5569,Z1919,Z1919⟩,⟨Z2698,Z6838,Z2698,Z2698⟩⟩,⟨⟨(R Z515 u12 12),Z4094,Z7717,(R Z515 u12 12)⟩,⟨Z1352,(R Z5127 u84 84),Z1352,Z1352⟩,⟨Z2071,Z5665,Z2071,Z2071⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6937,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4451,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1582,Z5255,Z1582,Z1582⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5769,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3326,Z7090,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3594,Z7400,(R u76 Z185 76)⟩,⟨Z956,Z4922,Z956,Z956⟩,⟨Z1790,Z5485,Z1790,Z1790⟩,⟨(R u121 Z2541 121),(R Z6769 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3821,Z7583,(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5017,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1957,Z5594,Z1957,Z1957⟩,⟨(R (R Z2743 u54 54) u61 61),Z6857,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4170 u84 84),(R (R Z7752 u28 28) u52 52),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1381,(R Z5150 u84 84),Z1381,Z1381⟩,⟨(R u57 Z2099 57),Z5689,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2946 57),(R Z6972 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z758,Z4500,Z758,Z758⟩,⟨(R (R Z1630 u30 30) u64 64),Z5283,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2310,Z5811,Z2310,Z2310⟩,⟨Z3376,Z7138,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37562 ok37562)
