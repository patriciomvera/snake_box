import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s26381 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8486313005409049673752) (lf 90117) (lf 90117)) (node (lf 127554490237064) (lf 8855392018564662329398) (lf 127554490237064) (lf 127554490237064)) (node (lf 1098997070629994644) (lf 138001863180336) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 2007269)) (node (node (lf 94568470126724) (lf 8634112137980363456536) (lf 94568470126724) (lf 94568470126724)) (node (lf 134152566636692) (lf 9150593979034708475980) (lf 134152566636692) (lf 134152566636692)) (node (lf 794709) (lf 666609713886167052) (lf 794709) (lf 794709)) (lf 2105569)) (node (node (lf 30238650343447) (lf 8412724189696705167388) (lf 30238650343447) (lf 30238650343447)) (node (lf 1613893) (lf 1053965465221333082) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 8781587019075087368230) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162431)) (node (node (lf 87971467575436) (lf 9371765743541136310324) (lf 87971467575436) (lf 87971467575436)) (node (lf 15705145547) (lf 1130496974353940492) (lf 15705145547) (lf 15705145547)) (lf 15906726117) (lf 3219847))) (node (node (node (lf 1597587) (lf 7822257240352062128152) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204834) (lf 8486511180285328752694) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9076798002144061571270) (lf 1130525565549002822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130775)) (node (node (lf 5435957261) (lf 7822230220953321111580) (lf 5435957261) (lf 5435957261)) (node (lf 8120623129) (lf 1008922871206723668) (lf 8120623129) (lf 8120623129)) (node (lf 15034212566) (lf 8560054939110678544396) (lf 15034212566) (lf 15034212566)) (lf 3326221)) (node (node (lf 1253401) (lf 810742496966901804) (lf 1253401) (lf 1253401)) (node (lf 125907840311429) (lf 1117024657037197402) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 1071984262045827120) (lf 131407143526599) (lf 131407143526599)) (lf 3260747)) (node (node (lf 10625756950164884619280) (lf 8412670159695316156468) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 130305886871693) (lf 1130512368188047382) (lf 130305886871693) (lf 130305886871693)) (lf 69826438324327) (lf 1035926877187244043))) (node (node (node (lf 13221601413) (lf 8265096191712208519192) (lf 13221601413) (lf 13221601413)) (node (lf 1564843) (lf 1008908577555562554) (lf 1564843) (lf 1564843)) (node (lf 66526963769369) (lf 1130534363923857512) (lf 66526963769369) (lf 66526963769369)) (lf 1153058410315284696)) (node (node (lf 14161207443) (lf 8633895967397272535068) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 8634112170965712289876) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 8560036930209727168534) (lf 123710025179345) (lf 123710025179345)) (lf 3178785)) (node (node (lf 119307817394327) (lf 8265096202707324796972) (lf 119307817394327) (lf 119307817394327)) (node (lf 15637995717) (lf 9372026976508780085344) (lf 15637995717) (lf 15637995717)) (node (lf 1621357445551800420) (lf 8781695136252470034526) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3539301)) (node (node (lf 1351717) (lf 1116991671688183860) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 1130534358689366042) (lf 1712209) (lf 1712209)) (lf 62129856913489) (lf 1080990361923141643))) (node (node (node (lf 1122437) (lf 1026904284635807768) (lf 1122437) (lf 1122437)) (node (lf 12282405043) (lf 8634031101774372962380) (lf 12282405043) (lf 12282405043)) (node (lf 136903762026649) (lf 7969687068957837836296) (lf 136903762026649) (lf 136903762026649)) (lf 1720444884026638398)) (node (node (lf 99516339658901) (lf 8412670146501176623132) (lf 99516339658901) (lf 99516339658901)) (node (lf 17181425824) (lf 1144031961552732246) (lf 17181425824) (lf 17181425824)) (node (lf 15772475619) (lf 8781587012478017601562) (lf 15772475619) (lf 15772475619)) (lf 3244337)) (node (node (lf 85232590957988797898440714) (lf 9150611975841031946284) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15638077577) (lf 1130480481410842632) (lf 15638077577) (lf 15638077577)) (lf 16712081641) (lf 3375473)) (node (node (lf 1324114368157466630) (lf 9150666023434607001652) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14430150867) (lf 1130512369261789222) (lf 14430150867) (lf 14430150867)) (lf 2056437) (lf 9371648634557661675544)))) (node (node (node (node (lf 286727) (lf 6863008534118911098904) (lf 286727) (lf 286727)) (node (lf 1400875) (lf 8265105215404137693238) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 138003205521456) (lf 48934106488855) (lf 48934106488855)) (lf 8523817079)) (node (node (lf 918828892453707908) (lf 9150638986443679940632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691307031) (lf 9150611993433217990732) (lf 3691307031) (lf 3691307031)) (node (lf 696349) (lf 7453151215494289850380) (lf 696349) (lf 696349)) (lf 3219847)) (node (node (lf 84023517546404981246148614) (lf 9150593952646429409308) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 14295802051) (lf 1035953265466703962) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616135) (lf 1044928579018031146) (lf 61029942616135) (lf 61029942616135)) (lf 3350935)) (node (node (lf 2214846487) (lf 7822338320538517733428) (lf 2214846487) (lf 2214846487)) (node (lf 44535388921925) (lf 1130517865075179532) (lf 44535388921925) (lf 44535388921925)) (lf 16175177933) (lf 3408255))) (node (node (node (lf 872488965) (lf 7822338305145354944536) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 9371954895824997842998) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061472918) (lf 1130525565817438282) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17114783927)) (node (node (lf 3288604689) (lf 8486313007608072929308) (lf 3288604689) (lf 3288604689)) (node (lf 171531867439128) (lf 1080980466318393428) (lf 171531867439128) (lf 171531867439128)) (node (lf 17047478486) (lf 8781532961585907662860) (lf 17047478486) (lf 17047478486)) (lf 3260687)) (node (node (lf 48930482233367) (lf 9150395803058917769260) (lf 48930482233367) (lf 48930482233367)) (node (lf 12027664488512300269574) (lf 8634103170363527299168) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143297191) (lf 7969930297422576746566) (lf 131407143297191) (lf 131407143297191)) (lf 3342673)) (node (node (lf 15100813465) (lf 9371900851529957670964) (lf 15100813465) (lf 15100813465)) (node (lf 1062962225558880396) (lf 1130531059885998102) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13503584177088541573198) (lf 1080963973643681803))) (node (node (node (lf 7231862348606289805445) (lf 8855392002071987912728) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1958079) (lf 9150593969139103825978) (lf 1958079) (lf 1958079)) (node (lf 119311441764505) (lf 7969660047360073564168) (lf 119311441764505) (lf 119311441764505)) (lf 2056427)) (node (node (lf 1220629) (lf 8264979100320919928860) (lf 1220629) (lf 1220629)) (node (lf 12819325111) (lf 8855491114249139077204) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214564909264) (lf 909809593067372566) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162407)) (node (node (lf 119307817394313) (lf 963864884297777196) (lf 119307817394313) (lf 119307817394313)) (node (lf 14027382921) (lf 9150666049822886068324) (lf 14027382921) (lf 14027382921)) (lf 15638257893) (lf 3457383)) (node (node (lf 15369281699) (lf 8634085131775761973300) (lf 15369281699) (lf 15369281699)) (node (lf 12396716465226540220432) (lf 1130531060557086752) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1657386792662138960) (lf 6346382606463792283672))) (node (node (node (lf 352267) (lf 1116976278525394968) (lf 352267) (lf 352267)) (node (lf 12550856883) (lf 8265105227498765598796) (lf 12550856883) (lf 12550856883)) (node (lf 9150593986187843240088) (lf 7969885227341442498568) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 9445881521099734106302)) (node (node (lf 117110136316053) (lf 9371900838335818137628) (lf 117110136316053) (lf 117110136316053)) (node (lf 5033730115) (lf 8855446079352376918102) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 8781623044573571514400) (lf 15772442787) (lf 15772442787)) (lf 3375413)) (node (node (lf 12483526811) (lf 9371981911925203976236) (lf 12483526811) (lf 12483526811)) (node (lf 1044949476048404616) (lf 1130496974085505032) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 61030076604459) (lf 3482023)) (node (node (lf 15503515811) (lf 9371783759039157452854) (lf 15503515811) (lf 15503515811)) (node (lf 14430134419) (lf 1130525563401519142) (lf 14430134419) (lf 14430134419)) (lf 2056439) (lf 7895981166252251250712)))) (node (node (node (node (lf 548875) (lf 819738701105381400) (lf 548875) (lf 548875)) (node (lf 10994736873683535806474) (lf 1008906378532306998) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 122610110881991) (lf 1130517868833275972) (lf 122610110881991) (lf 122610110881991)) (lf 8523800679)) (node (node (lf 647185) (lf 9372062965723380514840) (lf 647185) (lf 647185)) (node (lf 135802505322647) (lf 963886874530332756) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 8559955859918876213260) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)) (node (node (lf 118207768879251) (lf 9150611967044938924060) (lf 118207768879251) (lf 118207768879251)) (node (lf 14295867589) (lf 1144039658134208602) (lf 14295867589) (lf 14295867589)) (node (lf 61029808365607) (lf 8781650071668893925418) (lf 61029808365607) (lf 61029808365607)) (lf 3162439)) (node (node (lf 4228112411) (lf 8412634130898297126964) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 1130514567077117972) (lf 42336231399437) (lf 42336231399437)) (lf 15906480301) (lf 1008889885857349639))) (node (node (node (lf 4630618117) (lf 8412634115505134338072) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 9371981917422762115126) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882133) (lf 1130525566220091472) (lf 66526426882133) (lf 66526426882133)) (lf 9372063017957162926262)) (node (node (lf 1812111379) (lf 9371756723147742019612) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814629418) (lf 8486511196778003169364) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338081) (lf 7969669061156398088212) (lf 6510338081) (lf 6510338081)) (lf 3211543)) (node (node (lf 1677893641) (lf 8486322023603420708908) (lf 1677893641) (lf 1677893641)) (node (lf 98531217821735768159698950) (lf 8634112177562782056544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 8560262138778398425162) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473755)) (node (node (lf 2886000675) (lf 8855401024664405458996) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 1130494776270176282) (lf 6376005711) (lf 6376005711)) (lf 140203907735783) (lf 1035945568885194763))) (node (node (node (lf 581639) (lf 8265105198911463276568) (lf 581639) (lf 581639)) (node (lf 167133284016172) (lf 9371981919621785370682) (lf 167133284016172) (lf 167133284016172)) (node (lf 16711885015) (lf 6272568599774962565128) (lf 16711885015) (lf 16711885015)) (lf 2105589)) (node (node (lf 46732801187861) (lf 8265060165114212745244) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325175) (lf 9372026969911710318676) (lf 17114325175) (lf 17114325175)) (node (lf 1859683) (lf 7969885235038023893014) (lf 1859683) (lf 1859683)) (lf 3309863)) (node (node (lf 972865490711134344) (lf 1035922479141044268) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14564335813) (lf 9371999958209550696550) (lf 14564335813) (lf 14564335813)) (lf 16712016103) (lf 3391851)) (node (node (lf 15369347237) (lf 8486529193584326639668) (lf 15369347237) (lf 15369347237)) (node (lf 16174948557) (lf 137999715532836) (lf 16174948557) (lf 16174948557)) (lf 1085498367919587536) (lf 7822122132363240767512))) (node (node (node (lf 80999653353768227677749252) (lf 8634085116382599184408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 1053954470105006156) (lf 12550824083) (lf 12550824083)) (node (lf 6107521051) (lf 8781623031379431981064) (lf 6107521051) (lf 6107521051)) (lf 17249067249)) (node (node (lf 117110136283269) (lf 8634040082585348653084) (lf 117110136283269) (lf 117110136283269)) (node (lf 14161584323) (lf 9371972927815693402198) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339076) (lf 1044925280483147812) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3522869)) (node (node (lf 18143888236557) (lf 7527091336166825705524) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663051) (lf 1130525561388253192) (lf 1663051) (lf 1663051)) (lf 1630361895557480490) (lf 3252619)) (node (node (lf 127005875298467) (lf 8412634131997808754742) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973385237) (lf 1130511270018580522) (lf 5973385237) (lf 5973385237)) (lf 2056419) (lf 8633850929201975492632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633895965198249279512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 1080963973643976758) (lf 15772000427) (lf 15772000427)) (node (lf 118211661586583) (lf 1130534361507938372) (lf 118211661586583) (lf 118211661586583)) (lf 7986798647)) (node (node (lf 9961593097067841011718) (lf 8264916049926136627228) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1107986125593821334) (lf 8634040113371674230868) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364451415) (lf 6272586616372495335436) (lf 69825364451415) (lf 69825364451415)) (lf 3260681)) (node (node (lf 117657945956498) (lf 9150638988642703196188) (lf 117657945956498) (lf 117657945956498)) (node (lf 14295801989) (lf 1144040757645852762) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118798886) (lf 999917870841004080) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293511)) (node (node (lf 6375858207) (lf 9371864822732938641460) (lf 6375858207) (lf 6375858207)) (node (lf 114912724082885) (lf 1130493676490096662) (lf 114912724082885) (lf 114912724082885)) (lf 69826572574827) (lf 1008892084880637963))) (node (node (node (lf 11074084997) (lf 9150503878454858579992) (lf 11074084997) (lf 11074084997)) (node (lf 129753983303820) (lf 954865381624414266) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526426882073) (lf 1130531064315183192) (lf 66526426882073) (lf 66526426882073)) (lf 1693419988264484952)) (node (node (lf 12013707411) (lf 819740900128636956) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078634) (lf 9371954912317672259668) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288977) (lf 8781695095570539806740) (lf 6510288977) (lf 6510288977)) (lf 3326231)) (node (node (lf 5972959257) (lf 918828888023990316) (lf 5972959257) (lf 5972959257)) (node (lf 127008023044291) (lf 8855491120846208843872) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 8781623070961850581072) (lf 62129454243941) (lf 62129454243941)) (lf 3375461)) (node (node (lf 15235063971) (lf 1026919677798596660) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 1130514567479771162) (lf 7449731147) (lf 7449731147)) (lf 17114718443) (lf 1117015860944044043))) (node (node (node (lf 1188959098322862084) (lf 8855401009271242670104) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1466419) (lf 954875277229064268) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 7453160220494521352200) (lf 136904298930389) (lf 136904298930389)) (lf 69826438225983)) (node (node (lf 99516339626131) (lf 9371864809538799108124) (lf 99516339626131) (lf 99516339626131)) (node (lf 17248542881) (lf 1035945568885227606) (lf 17248542881) (lf 17248542881)) (node (lf 15504023779) (lf 8781623039076013375510) (lf 15504023779) (lf 15504023779)) (lf 3391789)) (node (node (lf 50029859676187) (lf 8634085127377715462188) (lf 50029859676187) (lf 50029859676187)) (node (lf 14564237449) (lf 9150666053121420951658) (lf 14564237449) (lf 14564237449)) (lf 16712016101) (lf 3162479)) (node (node (lf 125906229436549) (lf 8855473082258443518004) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728595) (lf 1130534359360454692) (lf 1728595) (lf 1728595)) (lf 811091) (lf 8486204919017992585240))) (node (node (node (lf 95118293049477) (lf 8486529178191163850776) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517816152213) (lf 8412724216084984234060) (lf 99517816152213) (lf 99517816152213)) (node (lf 794715) (lf 5903624713299868942348) (lf 794715) (lf 794715)) (lf 17249018081)) (node (node (lf 7822230218758660702340) (lf 1053928081825939484) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15235342531) (lf 9371999949413457674326) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132901) (lf 8781695104366632828964) (lf 130307766132901) (lf 130307766132901)) (lf 3359035)) (node (node (lf 88521223397517) (lf 8412535051706494795828) (lf 88521223397517) (lf 88521223397517)) (node (lf 99740291233317385855918090) (lf 1130485979237498892) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 9224444023324234498218) (lf 3449251)) (node (node (lf 15637733513) (lf 8265096208204882935862) (lf 15637733513) (lf 15637733513)) (node (lf 1098997070630109380) (lf 1130522265135022122) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1859763) (lf 7896017195049270280216))))) (node (node (node (node (node (lf 155653) (lf 8855247886883911794712) (lf 155653) (lf 155653)) (node (lf 127554490237064) (lf 9150539923744552026166) (lf 127554490237064) (lf 127554490237064)) (node (lf 1761367) (lf 138001997414448) (lf 1761367) (lf 1761367)) (lf 2007253)) (node (node (lf 112160656171140) (lf 8855473066865280729112) (lf 112160656171140) (lf 112160656171140)) (node (lf 1499191) (lf 9371954907919625748556) (lf 1499191) (lf 1499191)) (node (lf 794701) (lf 7010429357724455305228) (lf 794701) (lf 794701)) (lf 3162371)) (node (node (lf 47832447000599) (lf 8486511165991677591580) (lf 47832447000599) (lf 47832447000599)) (node (lf 55531042086981) (lf 1080987063388209242) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 8191327237512327004198) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244351)) (node (node (lf 86321998758028) (lf 837768492777685044) (lf 86321998758028) (lf 86321998758028)) (node (lf 128656552321218) (lf 137998104920076) (lf 128656552321218) (lf 128656552321218)) (lf 15906726093) (lf 3416479))) (node (node (node (lf 1597603) (lf 837753099614896152) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 8634085132875273601078) (lf 1417261) (lf 1417261)) (node (lf 8191327264458147414166) (lf 1130531063107223622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712130743)) (node (node (lf 2214731785) (lf 810733700873879580) (lf 2214731785) (lf 2214731785)) (node (lf 8120606745) (lf 1026937269984641108) (lf 8120606745) (lf 8120606745)) (node (lf 139653010940118) (lf 936825693676109836) (lf 139653010940118) (lf 139653010940118)) (lf 3162383)) (node (node (lf 1677910037) (lf 8264952087519248678956) (lf 1677910037) (lf 1677910037)) (node (lf 125908377182341) (lf 1144046255204073562) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 8191327250706466537534) (lf 131407143526567) (lf 131407143526567)) (lf 3178833)) (node (node (lf 10805813401) (lf 8486457135990288580660) (lf 10805813401) (lf 10805813401)) (node (lf 114912724033677) (lf 1130514567211335702) (lf 114912724033677) (lf 114912724033677)) (lf 61030076833871) (lf 1116991671687872519))) (node (node (node (lf 11074183301) (lf 8412670144302153367576) (lf 11074183301) (lf 11074183301)) (node (lf 1958059) (lf 1080966172667232314) (lf 1958059) (lf 1958059)) (node (lf 123709622509781) (lf 5460866824533992112136) (lf 123709622509781) (lf 123709622509781)) (lf 1121531563521933528)) (node (node (lf 12013756563) (lf 8855256896282189807644) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 8855473099850629562452) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 8781397859094644441110) (lf 123710025179297) (lf 123710025179297)) (lf 3244321)) (node (node (lf 119307280507017) (lf 8634031084182186917932) (lf 119307280507017) (lf 119307280507017)) (node (lf 13356277897) (lf 9372063005305799114848) (lf 13356277897) (lf 13356277897)) (lf 1621361844068098150) (lf 3359079)) (node (node (lf 55528894341157) (lf 1144013269855060020) (lf 55528894341157) (lf 55528894341157)) (node (lf 62128917192781) (lf 1130496975696117792) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913457) (lf 1117019159478976523))) (node (node (node (lf 1253513) (lf 1035911484024766488) (lf 1253513) (lf 1253513)) (node (lf 12550840499) (lf 8855392030659290234956) (lf 12550840499) (lf 12550840499)) (node (lf 16711950553) (lf 7969714090555602108424) (lf 16711950553) (lf 16711950553)) (lf 140204310388959)) (node (node (lf 117108525703317) (lf 8486457122796149047324) (lf 117108525703317) (lf 117108525703317)) (node (lf 2097312) (lf 8412724221582542372950) (lf 2097312) (lf 2097312)) (node (lf 15504007363) (lf 8191327230915257237530) (lf 15504007363) (lf 15504007363)) (lf 3260721)) (node (node (lf 85232590957989897410068490) (lf 8634112148975479734316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15638143113) (lf 1130488177992351752) (lf 15638143113) (lf 15638143113)) (lf 1974505) (lf 3408241)) (node (node (lf 1324114369164140550) (lf 9372026952319524274228) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 14295916739) (lf 1130514568285077542) (lf 14295916739) (lf 14295916739)) (lf 2007267) (lf 6641602569237720039448)))) (node (node (node (node (lf 548871) (lf 7527091320773662916632) (lf 548871) (lf 548871)) (node (lf 32438613270563) (lf 8634040096878999814198) (lf 32438613270563) (lf 32438613270563)) (node (lf 52232641372183) (lf 138003608223792) (lf 52232641372183) (lf 52232641372183)) (lf 8121147495)) (node (node (lf 139275) (lf 9371999915328597213208) (lf 139275) (lf 139275)) (node (lf 34638307581975) (lf 8855473095452583051340) (lf 34638307581975) (lf 34638307581975)) (node (lf 630813) (lf 7674512144379207122956) (lf 630813) (lf 630813)) (lf 3252619)) (node (node (lf 84023517546408279848181766) (lf 9371954881531346681884) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15369543875) (lf 1053967664244621402) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616103) (lf 8191327239711350259754) (lf 61029942616103) (lf 61029942616103)) (lf 3547567)) (node (node (lf 4228128799) (lf 7896125296833490157620) (lf 4228128799) (lf 4228128799)) (node (lf 5436448843) (lf 1130525561656688652) (lf 5436448843) (lf 5436448843)) (lf 16175177901) (lf 3441023))) (node (node (node (lf 1409359877) (lf 7896125281440327368728) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 8486529194683838267446) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798001593970114710) (lf 1130531063375659082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781975)) (node (node (lf 5436088337) (lf 8633886960198017777692) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 1117009263874228308) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 8191327223218675843084) (lf 1843297) (lf 1843297)) (lf 3293455)) (node (node (lf 1677910025) (lf 7822239236948668891180) (lf 1677910025) (lf 1677910025)) (node (lf 12027736546106338197510) (lf 8855464099248444571744) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266394310) (lf 8191327255104513048646) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359063)) (node (node (lf 123156108116120) (lf 963869282344288308) (lf 123156108116120) (lf 123156108116120)) (node (lf 1062963875027648652) (lf 1130534358420930582) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 13503584177088541540430) (lf 1035930175722176523))) (node (node (node (lf 73735) (lf 9150539907251877609496) (lf 73735) (lf 73735)) (node (lf 130854635782310) (lf 9371954898024021098554) (lf 130854635782310) (lf 130854635782310)) (node (lf 15101272279) (lf 5682272789415183171592) (lf 15101272279) (lf 15101272279)) (lf 2056379)) (node (node (lf 29139004497941) (lf 8855274910680699322396) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564859) (lf 9150639019429028773972) (lf 1564859) (lf 1564859)) (node (lf 1013431976446263456) (lf 936831191234248726) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211559)) (node (node (lf 720660063086346376) (lf 8265105209906579554348) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15638143175) (lf 9372063007504822370404) (lf 15638143175) (lf 15638143175)) (lf 15638257893) (lf 3178857)) (node (node (lf 125906229436579) (lf 8855446060660679245876) (lf 125906229436579) (lf 125906229436579)) (node (lf 12396716473473078771728) (lf 1130534359092019232) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1657386792662138928) (lf 6641530511643681980440))) (node (node (node (lf 614411) (lf 1143997876692271128) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 1008918473160212556) (lf 12282388643) (lf 12282388643)) (node (lf 6376087635) (lf 7969903241739952013320) (lf 6376087635) (lf 6376087635)) (lf 9445881521099733975230)) (node (node (lf 99516339626117) (lf 963856088204754972) (lf 99516339626117) (lf 99516339626117)) (node (lf 5033746499) (lf 9150593984532266614870) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 7969759141945038684196) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391797)) (node (node (lf 12483518610) (lf 9371999926323713490988) (lf 12483518610) (lf 12483518610)) (node (lf 1044953874094915720) (lf 137997836484616) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1630363545429098570) (lf 3359091)) (node (node (lf 1499303) (lf 7822338321638029361206) (lf 1499303) (lf 1499303)) (node (lf 1744981) (lf 1130531060959739942) (lf 1744981) (lf 1744981)) (lf 2023651) (lf 774702704831594520)))) (node (node (node (node (lf 286739) (lf 8264961083723387158552) (lf 286739) (lf 286739)) (node (lf 10994736881380184383498) (lf 1026920777310224438) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 122610110881943) (lf 1130522266879852612) (lf 122610110881943) (lf 122610110881943)) (lf 8523800663)) (node (node (lf 253963) (lf 6641602571436743295004) (lf 253963) (lf 253963)) (node (lf 855784546461073558) (lf 8265105231896812109908) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825498701911) (lf 8781316788803793485836) (lf 69825498701911) (lf 69825498701911)) (lf 3482023)) (node (node (lf 118209782161559) (lf 8855473069064303984668) (lf 118209782161559) (lf 118209782161559)) (node (lf 15369609413) (lf 1053968763756265562) (lf 15369609413) (lf 15369609413)) (node (lf 65428391780391) (lf 8781695107665167712298) (lf 65428391780391) (lf 65428391780391)) (lf 3211591)) (node (node (lf 6375596059) (lf 8486421107193269551156) (lf 6375596059) (lf 6375596059)) (node (lf 5167996941) (lf 1130525562193559572) (lf 5167996941) (lf 5167996941)) (lf 8855504637150434525356) (lf 1008889885857349643))) (node (node (node (lf 4630814725) (lf 8486421091800106762264) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 8855491097756464660534) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106603545) (lf 1130534362313244752) (lf 48934106603545) (lf 48934106603545)) (lf 2039929)) (node (node (lf 1812127763) (lf 7527091322972686172188) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629402) (lf 8634085149367948017748) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018385) (lf 7674755343157132083220) (lf 53332690018385) (lf 53332690018385)) (lf 3227927)) (node (node (lf 5972893717) (lf 8633895976193365557292) (lf 5972893717) (lf 5972893717)) (node (lf 14430036163) (lf 8855473106447699329120) (lf 14430036163) (lf 14430036163)) (node (lf 9076870068535266164902) (lf 8781623067663315697738) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163)) (node (node (lf 11208532131) (lf 9150548929844295155764) (lf 11208532131) (lf 11208532131)) (node (lf 7449747535) (lf 1130496975293464602) (lf 7449747535) (lf 7449747535)) (lf 16175194343) (lf 126450683035659))) (node (node (node (lf 1122313) (lf 8412679151501408124952) (lf 1122313) (lf 1122313)) (node (lf 1369155862660481040) (lf 8855491099955487916090) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14564384921) (lf 675614714117668872) (lf 14564384921) (lf 14564384921)) (lf 2105581)) (node (node (lf 86321931657363) (lf 8412634117704157593628) (lf 86321931657363) (lf 86321931657363)) (node (lf 2089151) (lf 9372062998708729348180) (lf 2089151) (lf 2089151)) (node (lf 6913040483) (lf 8781587010278994346006) (lf 6913040483) (lf 6913040483)) (lf 3326247)) (node (node (lf 972865490711117960) (lf 1053936877918961708) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15638077637) (lf 9150666050922397696102) (lf 15638077637) (lf 15638077637)) (lf 1908967) (lf 3441003)) (node (node (lf 12148056197) (lf 8855464075059188760628) (lf 12148056197) (lf 12148056197)) (node (lf 132506252353741) (lf 1130512369127571492) (lf 132506252353741) (lf 132506252353741)) (lf 1153054011731837136) (lf 702645110793535512))) (node (node (node (lf 81000833945388945089052676) (lf 8855446045267516456984) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 1080976068271882316) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 8781695088973470040072) (lf 52232909840411) (lf 52232909840411)) (lf 17249067233)) (node (node (lf 6641530511650192507012) (lf 1008892084881145884) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15235326147) (lf 9150621006130030886998) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339044) (lf 8191327236412815376420) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178809)) (node (node (lf 15944730714125) (lf 7822239241346715402292) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979623499) (lf 1130534357481406472) (lf 58829979623499) (lf 58829979623499)) (lf 131407411962059) (lf 3375481)) (node (node (lf 15503646887) (lf 9150503894947532996662) (lf 15503646887) (lf 15503646887)) (node (lf 5704818709) (lf 1130512369530224682) (lf 5704818709) (lf 5704818709)) (lf 2056403) (lf 9150359763266782461976)))) (node (node (node (node (lf 1204357) (lf 8855256894083166552088) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 1116992771199811638) (lf 129204227498147) (lf 129204227498147)) (node (lf 135804653068487) (lf 1130514570432561222) (lf 135804653068487) (lf 135804653068487)) (lf 7986667575)) (node (node (lf 1140957193) (lf 8855211860285916020764) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220062870) (lf 8855401042256591503444) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825364451359) (lf 7969732107153134878732) (lf 69825364451359) (lf 69825364451359)) (lf 3293449)) (node (node (lf 963870386017198226) (lf 9150666010240467468316) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 15369543813) (lf 1080992560946430042) (lf 15369543813) (lf 15369543813)) (node (lf 128108608643271) (lf 1044953867785797680) (lf 128108608643271) (lf 128108608643271)) (lf 3342663)) (node (node (lf 1318945) (lf 7896161325630509187124) (lf 1318945) (lf 1318945)) (node (lf 114912724082829) (lf 1130494776001740822) (lf 114912724082829) (lf 114912724082829)) (lf 62129856929871) (lf 1035913683047514123))) (node (node (node (lf 13221568645) (lf 9371864807339775852568) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 8265096210403906191418) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769429) (lf 1130534362850115672) (lf 66526963769429) (lf 66526963769429)) (lf 141303956185305)) (node (node (lf 14161191059) (lf 8264961085922410414108) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078618) (lf 8486529211176512684116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510223393) (lf 7969714098252183502870) (lf 6510223393) (lf 6510223393)) (lf 3195163)) (node (node (lf 5972893705) (lf 8633995055385167888428) (lf 5972893705) (lf 5972893705)) (node (lf 126458200121538) (lf 9150639026026098540640) (lf 126458200121538) (lf 126458200121538)) (node (lf 66527500755045) (lf 8560289168072744091736) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)) (node (node (lf 12013887651) (lf 1035926877187555380) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 1130517866014703642) (lf 6375989319) (lf 6375989319)) (lf 17114718439) (lf 1035953265466703883))) (node (node (node (lf 1188963496839159814) (lf 9150548914451132366872) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3691421747) (lf 8265096220299510841420) (lf 3691421747) (lf 3691421747)) (node (lf 123709622493337) (lf 7969669054559328321544) (lf 123709622493337) (lf 123709622493337)) (lf 1720444884563640414)) (node (node (lf 117108525670547) (lf 7896161312436369653788) (lf 117108525670547) (lf 117108525670547)) (node (lf 1556640) (lf 1053959967663145046) (lf 1556640) (lf 1556640)) (node (lf 15772459235) (lf 8781650060673777647638) (lf 15772459235) (lf 15772459235)) (lf 3522861)) (node (node (lf 50031738740763) (lf 8855446056262632734764) (lf 50031738740763) (lf 50031738740763)) (node (lf 15637979273) (lf 9372026982006338224234) (lf 15637979273) (lf 15637979273)) (lf 16712016101) (lf 3244399)) (node (node (lf 8412526040113556504708) (lf 9150620987438333214772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5839167571) (lf 1130496976098770982) (lf 5839167571) (lf 5839167571)) (lf 811059) (lf 8633778871607937433624))) (node (node (node (lf 112710479093893) (lf 8855464059666025971736) (lf 112710479093893) (lf 112710479093893)) (node (lf 134152566751396) (lf 8486511192379956658252) (lf 134152566751396) (lf 134152566751396)) (node (lf 745557) (lf 6051198665889813790732) (lf 745557) (lf 745557)) (lf 2105593)) (node (node (lf 7822230220957683957892) (lf 1080949679992815644) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14161633475) (lf 9372026971011221946454) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 972868784883105830) (lf 130307497435301) (lf 130307497435301)) (lf 3391803)) (node (node (lf 86322065875085) (lf 8486322028001467220020) (lf 86322065875085) (lf 86322065875085)) (node (lf 129206375243971) (lf 1130488178260787212) (lf 129206375243971) (lf 129206375243971)) (lf 9224435015574619766954) (lf 3473785)) (node (node (lf 15637717129) (lf 8412670160794827784246) (lf 15637717129) (lf 15637717129)) (node (lf 1098997070630109332) (lf 1130525563669954602) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1728691) (lf 810731501850624024))))) (node (node (node (node (node (lf 286725) (lf 9150395792063801491480) (lf 286725) (lf 286725)) (node (lf 15570616456) (lf 9371900852629469298742) (lf 15570616456) (lf 15570616456)) (node (lf 52232775721031) (lf 138002265882672) (lf 52232775721031) (lf 52232775721031)) (lf 2007221)) (node (node (lf 112161729912964) (lf 9371981900930087698456) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228309031) (lf 8486529206778466173004) (lf 4228309031) (lf 4228309031)) (node (lf 794653) (lf 7231790286609372577804) (lf 794653) (lf 794653)) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 8634085118581622439964) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11953868503918561476612) (lf 1117015860944044122) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074085041038983332) (lf 8560262118987189125158) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277119)) (node (node (lf 87971467526284) (lf 8264979113515059462196) (lf 87971467526284) (lf 87971467526284)) (node (lf 15705137346) (lf 1130512367516958732) (lf 15705137346) (lf 15705137346)) (lf 15906726061) (lf 3359103))) (node (node (node (lf 106663500726404) (lf 8264979098121896673304) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055131685) (lf 8855446061760190873654) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798002144061571222) (lf 1130534361642156102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783975)) (node (node (lf 3288473609) (lf 8264952078723155656732) (lf 3288473609) (lf 3288473609)) (node (lf 171527438237720) (lf 1035944469373599828) (lf 171527438237720) (lf 171527438237720)) (node (lf 17047486687) (lf 972854491231944716) (lf 17047486687) (lf 17047486687)) (lf 3211535)) (node (node (lf 18143619768329) (lf 8486313016404165951532) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412670172895966150788) (lf 1144050653250650202) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941383) (lf 8191327254005001420868) (lf 135805726941383) (lf 135805726941383)) (lf 3244369)) (node (node (lf 123705863938201) (lf 8855392017465150701620) (lf 123705863938201) (lf 123705863938201)) (node (lf 1062963875027697860) (lf 1130517865746268182) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 69826438324303) (lf 1116991671687872523))) (node (node (node (lf 13221666949) (lf 8486457120597125791768) (lf 13221666949) (lf 13221666949)) (node (lf 1564839) (lf 1116994970223067194) (lf 1564839) (lf 1564839)) (node (lf 14564384981) (lf 5534653800828964536328) (lf 14564384981) (lf 14564384981)) (lf 1153058410180968664)) (node (node (lf 14161240211) (lf 9150404801462079504412) (lf 14161240211) (lf 14161240211)) (node (lf 1432179320012849182) (lf 9150621005030519259220) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 123710025113761) (lf 765694403246637078) (lf 123710025113761) (lf 123710025113761)) (lf 3277089)) (node (node (lf 88520954912905) (lf 8855392013067104190508) (lf 88520954912905) (lf 88520954912905)) (node (lf 14564335815) (lf 9150621013826612281444) (lf 14564335815) (lf 14564335815)) (lf 132506789404901) (lf 3408231)) (node (node (lf 11611185315) (lf 8412724202890844700724) (lf 11611185315) (lf 11611185315)) (node (lf 62128917192721) (lf 137999447097376) (lf 62128917192721) (lf 62128917192721)) (lf 62129856716849) (lf 1144040757645852683))) (node (node (node (lf 106507) (lf 1053925882802683928) (lf 106507) (lf 106507)) (node (lf 12148170915) (lf 9150539935839179931724) (lf 12148170915) (lf 12148170915)) (node (lf 15101272217) (lf 7969741112153366380552) (lf 15101272217) (lf 15101272217)) (lf 140203773386943)) (node (node (lf 99516071190661) (lf 8855392004271011168284) (lf 99516071190661) (lf 99516071190661)) (node (lf 1597507) (lf 8486511197877514797142) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 8781650062872800903194) (lf 15504007331) (lf 15504007331)) (lf 3309873)) (node (node (lf 102814874558611) (lf 8855473077860397006892) (lf 102814874558611) (lf 102814874558611)) (node (lf 1044953874766020804) (lf 1130491476527284232) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 2040041) (lf 3441009)) (node (node (lf 10847144912192639614982) (lf 9372062981116543303732) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14295916691) (lf 1130517866820010022) (lf 14295916691) (lf 14295916691)) (lf 2007251) (lf 6715389545532692463640)))) (node (node (node (node (lf 155659) (lf 7822239225953552613400) (lf 155659) (lf 155659)) (node (lf 58827831877675) (lf 9150548930943806783542) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511432038939215151174) (lf 138004279394352) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147479)) (node (node (lf 139271) (lf 9150666008041444212760) (lf 139271) (lf 139271)) (node (lf 105015642841239) (lf 9150621000632472748108) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 7969660049559096819724) (lf 1826911) (lf 1826911)) (lf 3285391)) (node (node (lf 84023517546408279781031942) (lf 8486529180390187106332) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111747289283) (lf 1080989262411497562) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 8560262121186212380714) (lf 57731273252903) (lf 57731273252903)) (lf 3178821)) (node (node (lf 6375612447) (lf 918833286070501428) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921869) (lf 1130534357749841932) (lf 44535388921869) (lf 44535388921869)) (lf 15906676941) (lf 3473791))) (node (node (node (lf 2483101701) (lf 918817892907712536) (lf 2483101701) (lf 2483101701)) (node (lf 1351106279510458404) (lf 8634112154473037873206) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1777753) (lf 1130534361910591562) (lf 1777753) (lf 1777753)) (lf 16577781943)) (node (node (lf 5436219409) (lf 8855247889082935050268) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 1144030862041104468) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338137) (lf 8560262104693537964044) (lf 6510338137) (lf 6510338137)) (lf 3326223)) (node (node (lf 48929945346057) (lf 819749696221659180) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027736550504384708614) (lf 9150612004428334268512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266394278) (lf 8781695123058330501190) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490135)) (node (node (lf 2617548835) (lf 8265105214304626065460) (lf 2617548835) (lf 2617548835)) (node (lf 5436465227) (lf 1130491477735243802) (lf 5436465227) (lf 5436465227)) (lf 13503584176538450182222) (lf 1035940071326973963))) (node (node (node (lf 188423) (lf 9371900836136794882072) (lf 188423) (lf 188423)) (node (lf 62125695672337) (lf 8634112156672061128762) (lf 62125695672337) (lf 62125695672337)) (node (lf 136904298930391) (lf 5903633718300100444168) (lf 136904298930391) (lf 136904298930391)) (lf 2105595)) (node (node (lf 46731190542357) (lf 7822338307344378200092) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325179) (lf 9371999948313946046548) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564843680) (lf 1071939182068629526) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227943)) (node (node (lf 7969714099905612644488) (lf 9150548925446248644652) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14564253833) (lf 8855491124144743727206) (lf 14564253833) (lf 14564253833)) (lf 16175145191) (lf 3309929)) (node (node (lf 12148121765) (lf 9150593965840568942644) (lf 12148121765) (lf 12148121765)) (node (lf 12396716473473078755344) (lf 1130494776941264932) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 1657386792661942320) (lf 6715317487938654404632))) (node (node (node (lf 1155085) (lf 8412724187497681911832) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 1026932871938129996) (lf 12282388627) (lf 12282388627)) (node (lf 6376087627) (lf 8781587002582412951560) (lf 6376087627) (lf 6376087627)) (lf 9445881521099197104318)) (node (node (lf 117108525670533) (lf 8265105201110486532124) (lf 117108525670533) (lf 117108525670533)) (node (lf 13356277955) (lf 9371954913417183887446) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 8560054952304818077732) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 1286173) (lf 9150666019036560490540) (lf 1286173) (lf 1286173)) (node (lf 1044953874766020744) (lf 1130514566271811592) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1630363545429098538) (lf 3391859)) (node (node (lf 1892519) (lf 918834385582129206) (lf 1892519) (lf 1892519)) (node (lf 48933972369477) (lf 1130534359494672422) (lf 48933972369477) (lf 48933972369477)) (lf 2023635) (lf 8264916047727113371672)))) (node (node (node (node (lf 548883) (lf 8412535036313332006936) (lf 548883) (lf 548883)) (node (lf 10994736881380117200906) (lf 1035927976699183158) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311441649815) (lf 1130525565414785092) (lf 119311441649815) (lf 119311441649815)) (lf 8523800631)) (node (node (lf 647179) (lf 7527046286976412385308) (lf 647179) (lf 647179)) (node (lf 1107989974220161190) (lf 8412679184486756958292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701903) (lf 7674521151578461880332) (lf 69825498701903) (lf 69825498701903)) (lf 3178761)) (node (node (lf 118209782145171) (lf 9150620974244193681436) (lf 118209782145171) (lf 118209782145171)) (node (lf 13758931077) (lf 1080990361923141722) (lf 13758931077) (lf 13758931077)) (node (lf 61029808136231) (lf 972886377069330480) (lf 61029808136231) (lf 61029808136231)) (lf 3227975)) (node (node (lf 4228112407) (lf 8855355988668131672116) (lf 4228112407) (lf 4228112407)) (node (lf 5436448837) (lf 1130534358286712852) (lf 5436448837) (lf 5436448837)) (lf 1957999) (lf 1035911484024225803))) (node (node (node (lf 9463472261) (lf 8633995044390051610648) (lf 9463472261) (lf 9463472261)) (node (lf 95119165653132) (lf 9371999931821271629878) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526963769431) (lf 1130525566756962392) (lf 66526963769431) (lf 66526963769431)) (lf 8121147481)) (node (node (lf 10134659219) (lf 7822239228152575868956) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814563866) (lf 8855446078252865290324) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690018337) (lf 8560262109091584475156) (lf 53332690018337) (lf 53332690018337)) (lf 3277079)) (node (node (lf 2214797321) (lf 9150404810258172526636) (lf 2214797321) (lf 2214797321)) (node (lf 15503777987) (lf 9150621011627589025888) (lf 15503777987) (lf 15503777987)) (node (lf 9076870067985174806694) (lf 8781650089261079969866) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145)) (node (node (lf 11476967587) (lf 9371909858729212428340) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 137999044444186) (lf 5302214727) (lf 5302214727)) (lf 17114734831) (lf 128649974726663))) (node (node (node (lf 9739988966106397196292) (lf 8486466127796380549144) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1369155862660481040) (lf 9371999934020294885434) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 136903762043033) (lf 7231799291609604079624) (lf 136903762043033) (lf 136903762043033)) (lf 140754267570412)) (node (node (lf 99516071190675) (lf 8855355975473992138780) (lf 99516071190675) (lf 99516071190675)) (node (lf 140200551866551) (lf 1008923970718351446) (lf 140200551866551) (lf 140200551866551)) (node (lf 7181475939) (lf 8191327228716233981974) (lf 7181475939) (lf 7181475939)) (lf 3162411)) (node (node (lf 1269787) (lf 1116987273641672748) (lf 1269787) (lf 1269787)) (node (lf 14027366537) (lf 9372026979807314968678) (lf 14027366537) (lf 14027366537)) (lf 16175145189) (lf 3457387)) (node (node (lf 15369412773) (lf 9150611980239078457396) (lf 15369412773) (lf 15369412773)) (node (lf 16175079633) (lf 1130514568150859812) (lf 16175079633) (lf 16175079633)) (lf 1153054011731804368) (lf 8264843990133075312664))) (node (node (node (lf 81000834017446539126980612) (lf 9150593950447406153752) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557072917) (lf 1117004865827717196) (lf 3557072917) (lf 3557072917)) (node (lf 50033349713947) (lf 5534689831825006821388) (lf 50033349713947) (lf 50033349713947)) (lf 2105599)) (node (node (lf 7822122132367603810436) (lf 1026906483659063324) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 13624729795) (lf 9371981935014948159574) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 8781623046772594769956) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3227961)) (node (node (lf 1946378261) (lf 819754094268170292) (lf 1946378261) (lf 1946378261)) (node (lf 99739700883462732043010058) (lf 1103463281961631756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 129207851638955) (lf 3408249)) (node (node (lf 11208532105) (lf 7896161326730020814902) (lf 11208532105) (lf 11208532105)) (node (lf 119311307530389) (lf 1130514568553513002) (lf 119311307530389) (lf 119311307530389)) (lf 2056371) (lf 7527082313574408159256)))) (node (node (node (node (lf 1597573) (lf 9150404799263056248856) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 1144014369366687798) (lf 12550758563) (lf 12550758563)) (node (lf 122609976533143) (lf 1130517868967493702) (lf 122609976533143) (lf 122609976533143)) (lf 17114800375)) (node (node (lf 2214731789) (lf 6715425576528734748700) (lf 2214731789) (lf 2214731789)) (node (lf 3691421721) (lf 9150548947436481200212) (lf 3691421721) (lf 3691421721)) (node (lf 69825364418639) (lf 8560027917512914272268) (lf 69825364418639) (lf 69825364418639)) (lf 3326217)) (node (node (lf 117659959230615) (lf 9372026939125384740892) (lf 117659959230615) (lf 117659959230615)) (node (lf 125908377247941) (lf 1117021358502264922) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777095) (lf 1071975465952673840) (lf 131407277777095) (lf 131407277777095)) (lf 3162443)) (node (node (lf 10625473221738958618640) (lf 954862083089530932) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 130305886871749) (lf 1130496975025029142) (lf 130305886871749) (lf 130305886871749)) (lf 69826572574823) (lf 94564040146951))) (node (node (node (lf 10000375941) (lf 7896161310237346398232) (lf 10000375941) (lf 10000375941)) (node (lf 129753983254668) (lf 8855392020763685584954) (lf 129753983254668) (lf 129753983254668)) (node (lf 53332287332377) (lf 1130531064717836382) (lf 53332287332377) (lf 53332287332377)) (lf 9445854497302812360920)) (node (node (lf 10403111059) (lf 8412535038512355262492) (lf 10403111059) (lf 10403111059)) (node (lf 1126004372998013082) (lf 8855464092651374805076) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287299617) (lf 8191075027137100775446) (lf 53332287299617) (lf 53332287299617)) (lf 3244315)) (node (node (lf 88520954929301) (lf 7896161321232462676012) (lf 88520954929301) (lf 88520954929301)) (node (lf 14027382981) (lf 9371999954911015813216) (lf 14027382981) (lf 14027382981)) (node (lf 66528037642343) (lf 8781650096957661364312) (lf 66528037642343) (lf 66528037642343)) (lf 3424613)) (node (node (lf 15235113123) (lf 1053941275965472820) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 1130525562596212762) (lf 7449731143) (lf 7449731143)) (lf 1144046262788374758) (lf 1053968763756265479))) (node (node (node (lf 10268778629) (lf 9371909843336049639448) (lf 10268778629) (lf 10268778629)) (node (lf 3959857203) (lf 8412670172889455689804) (lf 3959857203) (lf 3959857203)) (node (lf 16711885013) (lf 8191029983444245594120) (lf 16711885013) (lf 16711885013)) (lf 1720444884563640382)) (node (node (lf 117110136283283) (lf 954848888949997596) (lf 117110136283283) (lf 117110136283283)) (node (lf 2097342) (lf 1080981565830021206) (lf 2097342) (lf 2097342)) (node (lf 15369789635) (lf 8781695096670051434518) (lf 15369789635) (lf 15369789635)) (lf 3178801)) (node (node (lf 85231410240267290920763402) (lf 9150593961442522431532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15638143185) (lf 9372063010803357253738) (lf 15638143185) (lf 15638143185)) (lf 1908965) (lf 3285391)) (node (node (lf 1368103) (lf 9371981916323250487348) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 137999849750566) (lf 6107603027) (lf 6107603027)) (lf 1666396739890462770) (lf 8855139800492854706200))) (node (node (node (lf 112711552835717) (lf 9150611964845915668504) (lf 112711552835717) (lf 112711552835717)) (node (lf 134152566751380) (lf 8634085144969901506636) (lf 134152566751380) (lf 134152566751380)) (node (lf 745549) (lf 6124985642184786214924) (lf 745549) (lf 745549)) (lf 17248952545)) (node (node (lf 7822230220957885309060) (lf 1116978477548650524) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15235375299) (lf 1026943867054456922) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229124) (lf 7969849215037097885734) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473723)) (node (node (lf 88521223348365) (lf 8855256909476329340980) (lf 88521223348365) (lf 88521223348365)) (node (lf 13691871426) (lf 1130491476795719692) (lf 13691871426) (lf 13691871426)) (lf 9224444022773874507946) (lf 3506553)) (node (node (lf 11141415048) (lf 8486457137089800208438) (lf 11141415048) (lf 11141415048)) (node (lf 9002984002601856041108) (lf 1130531061228175402) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9224480056518695862450) (lf 8264952076524132401176))))) (node (node (node (node (node (lf 548869) (lf 9371756720948718764056) (lf 548869) (lf 548869)) (node (lf 15570600072) (lf 963870381855916086) (lf 15570600072) (lf 15570600072)) (node (lf 52232775720983) (lf 138002668585008) (lf 52232775720983) (lf 52232775720983)) (lf 2023543)) (node (node (lf 112161730035853) (lf 8855491081263790243864) (lf 112161730035853) (lf 112161730035853)) (node (lf 4228309015) (lf 8855464088253328293964) (lf 4228309015) (lf 4228309015)) (node (lf 696397) (lf 7305577262904345001996) (lf 696397) (lf 696397)) (lf 3195139)) (node (node (lf 84023517438318590189256710) (lf 8855446047466539712540) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13758931139) (lf 1144037459110920282) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 972870983906361386) (lf 1892455) (lf 1892455)) (lf 3309887)) (node (node (lf 2214846491) (lf 9150422829054728552500) (lf 2214846491) (lf 2214846491)) (node (lf 1679437) (lf 1130514566540247052) (lf 1679437) (lf 1679437)) (lf 16175177957) (lf 3383707))) (node (node (node (lf 1089541) (lf 9150422813661565763608) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 9150593966940080570422) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076770979996205891734) (lf 1130517869235929162) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783959)) (node (node (lf 5435957257) (lf 8412526031313100505116) (lf 5435957257) (lf 5435957257)) (node (lf 171531867439156) (lf 1053958868151517268) (lf 171531867439156) (lf 171531867439156)) (node (lf 139653010940118) (lf 1044912086343614476) (lf 139653010940118) (lf 139653010940118)) (lf 3244303)) (node (node (lf 2214797335) (lf 8633886968994110799916) (lf 2214797335) (lf 2214797335)) (node (lf 1630279) (lf 8486529217773582450784) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 8781650085962545086532) (lf 135805726941351) (lf 135805726941351)) (lf 3293521)) (node (node (lf 15100813469) (lf 9150539922645040398388) (lf 15100813469) (lf 15100813469)) (node (lf 936861435992506508) (lf 1130525562327777302) (lf 936861435992506508) (lf 936861435992506508)) (lf 13503521126143666995278) (lf 1035927976698888203))) (node (node (node (lf 13221798021) (lf 8634031073187070640152) (lf 13221798021) (lf 13221798021)) (node (lf 1958055) (lf 8855446063959214129210) (lf 1958055) (lf 1958055)) (node (lf 136903762043093) (lf 5534689829625983565832) (lf 136903762043093) (lf 136903762043093)) (lf 2089211)) (node (node (lf 7748434236364146507923) (lf 837755298638151708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1432213954964668446) (lf 9371981933915436531796) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 141302345375905) (lf 7674611229068567592982) (lf 141302345375905) (lf 141302345375905)) (lf 3293473)) (node (node (lf 119307817394325) (lf 9150539918246993887276) (lf 119307817394325) (lf 119307817394325)) (node (lf 15638077639) (lf 9371999957110039068772) (lf 15638077639) (lf 15638077639)) (lf 136904835916005) (lf 3424615)) (node (node (lf 12148056227) (lf 8486511179185817124916) (lf 12148056227) (lf 12148056227)) (node (lf 12396644407632502292496) (lf 1130514567882424352) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129454063665) (lf 1080992560946429959))) (node (node (node (lf 221195) (lf 1080947480969560088) (lf 221195) (lf 221195)) (node (lf 12148170899) (lf 9371900864724097204300) (lf 12148170899) (lf 12148170899)) (node (lf 16711884953) (lf 972852292208689160) (lf 16711884953) (lf 16711884953)) (lf 9445881521099734106334)) (node (node (lf 117108257235077) (lf 9150539909450900865052) (lf 117108257235077) (lf 117108257235077)) (node (lf 4765294659) (lf 8634085150467459645526) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 8560262115688654241824) (lf 15772442819) (lf 15772442819)) (lf 3326257)) (node (node (lf 10470252690) (lf 9150620983040286703660) (lf 10470252690) (lf 10470252690)) (node (lf 972891882010476680) (lf 1130494775062216712) (lf 972891882010476680) (lf 972891882010476680)) (lf 1925227) (lf 3457393)) (node (node (lf 12282290339) (lf 8486340043499488362550) (lf 12282290339) (lf 12282290339)) (node (lf 14430134467) (lf 1130522264866586662) (lf 14430134467) (lf 14430134467)) (lf 2007219) (lf 7822194189957278826520)))) (node (node (node (node (lf 286731) (lf 7896026202248525037592) (lf 286731) (lf 286731)) (node (lf 10994520700901422022666) (lf 9371909859828724056118) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 103367511432038939215151126) (lf 138004682096688) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147447)) (node (node (lf 253969) (lf 9372026936926361485336) (lf 253969) (lf 253969)) (node (lf 105015642742935) (lf 9150666036628746534988) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 8191020978444014092300) (lf 53332690034775) (lf 53332690034775)) (lf 3318163)) (node (node (lf 100615582834835) (lf 8855464061865049227292) (lf 100615582834835) (lf 100615582834835)) (node (lf 125908377182403) (lf 1117018059967332442) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365639) (lf 8781623050071129653290) (lf 61029808365639) (lf 61029808365639)) (lf 3342661)) (node (node (lf 2080595991) (lf 8265060178308352278580) (lf 2080595991) (lf 2080595991)) (node (lf 5167996997) (lf 1130494775867523092) (lf 5167996997) (lf 5167996997)) (lf 15906676909) (lf 3506559))) (node (node (node (lf 4630585349) (lf 8265060162915189489688) (lf 4630585349) (lf 4630585349)) (node (lf 1351104630041640972) (lf 8855473083357955145782) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53332287348821) (lf 1130522267685158992) (lf 53332287348821) (lf 53332287348821)) (lf 16577650871)) (node (node (lf 1204243) (lf 9150395794262824747036) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 8412724220483030745172) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338129) (lf 8781650055176219508748) (lf 6510338129) (lf 6510338129)) (lf 3162391)) (node (node (lf 5972893719) (lf 8264961094718503436332) (lf 5972893719) (lf 5972893719)) (node (lf 12027736550504854511622) (lf 9371972933313251541088) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8781695141208057757862) (lf 8191327257303536304202) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391835)) (node (node (lf 2885984291) (lf 8412679166894570913844) (lf 2885984291) (lf 2885984291)) (node (lf 5436465223) (lf 1130493676758532122) (lf 5436465223) (lf 5436465223)) (lf 132507192090855) (lf 1035944469373550603))) (node (node (node (lf 319495) (lf 963853889181499416) (lf 319495) (lf 319495)) (node (lf 167129056116752) (lf 8855473085556978401338) (lf 167129056116752) (lf 167129056116752)) (node (lf 123709622509721) (lf 6124994647185017716744) (lf 123709622509721) (lf 123709622509721)) (lf 2056429)) (node (node (lf 46732801155093) (lf 918820091930968092) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564855) (lf 9150666041026793046100) (lf 1564855) (lf 1564855)) (node (lf 1153045214162190496) (lf 7969849206241004863510) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3260711)) (node (node (lf 972865490711134356) (lf 1008900880974168108) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15637995657) (lf 9150639029324633423974) (lf 15637995657) (lf 15637995657)) (lf 16712016103) (lf 3359083)) (node (node (lf 11611185285) (lf 9371954894725486215220) (lf 11611185285) (lf 11611185285)) (node (lf 15101206733) (lf 1130496975964553252) (lf 15101206733) (lf 15101206733)) (lf 1153054011731837160) (lf 7526974227183351070744))) (node (node (node (lf 42334217805837) (lf 8486511163792654336024) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 1035940071327088716) (lf 12550824099) (lf 12550824099)) (node (lf 6376087579) (lf 8191327221019652587528) (lf 6376087579) (lf 6376087579)) (lf 17249067257)) (node (node (lf 117110136348821) (lf 8412679153700431380508) (lf 117110136348821) (lf 117110136348821)) (node (lf 13624713411) (lf 9150611998930776129622) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 972867685371478052) (lf 57731139018789) (lf 57731139018789)) (lf 3473717)) (node (node (lf 18143888236565) (lf 9372062976718496792620) (lf 18143888236565) (lf 18143888236565)) (node (lf 1044953874766004360) (lf 1130517864806744072) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1630363545428901930) (lf 3424627)) (node (node (lf 15503646887) (lf 8265060179407863906358) (lf 15503646887) (lf 15503646887)) (node (lf 5973385285) (lf 138000118186026) (lf 5973385285) (lf 5973385285)) (lf 2023603) (lf 8486276976612030644248)))) (node (node (node (node (lf 548899) (lf 8486322012608304431128) (lf 548899) (lf 548899)) (node (lf 12550774955) (lf 1053942375477100598) (lf 12550774955) (lf 12550774955)) (node (lf 122609976631495) (lf 1130531062973005892) (lf 122609976631495) (lf 122609976631495)) (lf 7986798679)) (node (node (lf 647199) (lf 774704903854850076) (lf 647199) (lf 647199)) (node (lf 1107989974220161174) (lf 8486466160781729382484) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 69825498701855) (lf 7969669056758351577100) (lf 69825498701855) (lf 69825498701855)) (lf 3227913)) (node (node (lf 100065759912082) (lf 8855491083462813499420) (lf 100065759912082) (lf 100065759912082)) (node (lf 15369674949) (lf 1117019159478976602) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118798918) (lf 972891874627551280) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743)) (node (node (lf 6375596055) (lf 9150503893848021368884) (lf 6375596055) (lf 6375596055)) (node (lf 44535388872717) (lf 1130488178931875862) (lf 44535388872717) (lf 44535388872717)) (lf 62129856929895) (lf 1008892084880637959))) (node (node (node (lf 10000343173) (lf 8855355973274968883224) (lf 10000343173) (lf 10000343173)) (node (lf 129753983303844) (lf 9372026953419035902006) (lf 129753983303844) (lf 129753983303844)) (node (lf 53332287348761) (lf 1103509466550960216) (lf 53332287348761) (lf 53332287348761)) (lf 8121032793)) (node (node (lf 10403094675) (lf 7896026204447548293148) (lf 10403094675) (lf 10403094675)) (node (lf 1414162721943142426) (lf 9150593983432754987092) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 8781623037976501747732) (lf 53332689952801) (lf 53332689952801)) (lf 3293463)) (node (node (lf 48930482233353) (lf 9371783753541599313964) (lf 48930482233353) (lf 48930482233353)) (node (lf 15503909063) (lf 9371981940512506298464) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 8560262142076933308496) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 12013838499) (lf 1008905279020679220) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 1130512368456482842) (lf 6375989323) (lf 6375989323)) (lf 16040943847) (lf 1035951066443415563))) (node (node (node (lf 9739988966106397196292) (lf 8634040080386325397528) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 167133284016144) (lf 9372026955618059157562) (lf 167133284016144) (lf 167133284016144)) (node (lf 15101272277) (lf 7305586267904576503816) (lf 15101272277) (lf 15101272277)) (lf 2089087)) (node (node (lf 117108257235091) (lf 9150503880653881835548) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325175) (lf 1026938369496268886) (lf 17114325175) (lf 17114325175)) (node (lf 7181492323) (lf 8560262110191096102934) (lf 7181492323) (lf 7181492323)) (lf 3195179)) (node (node (lf 32437673631771) (lf 1144008871808548908) (lf 32437673631771) (lf 32437673631771)) (node (lf 15638143173) (lf 9372063008604333998182) (lf 15638143173) (lf 15638143173)) (lf 16175145189) (lf 3539307)) (node (node (lf 15369281669) (lf 9371972909123995729972) (lf 15369281669) (lf 15369281669)) (node (lf 131956429430988) (lf 1130525563267301412) (lf 131956429430988) (lf 131956429430988)) (lf 1153054011597586640) (lf 8412417942723020161048))) (node (node (node (lf 81000834017453136398098442) (lf 9371954879332323426328) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1387137825643986964) (lf 1144026463994593356) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765570287405265141786) (lf 5682263784414951669772) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 17249018097)) (node (node (lf 7822230220957885309074) (lf 1035913683048022044) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 14161600707) (lf 8855491115348650704982) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727093284) (lf 8781650068370359042084) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3277113)) (node (node (lf 88521223397525) (lf 8264961099116549947444) (lf 88521223397525) (lf 88521223397525)) (node (lf 99740291179273090748661770) (lf 1130484879725854732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9224444023324234498250) (lf 3424633)) (node (node (lf 15637733541) (lf 954863182601158710) (lf 15637733541) (lf 15637733541)) (node (lf 117112149942421) (lf 1130517867088445482) (lf 117112149942421) (lf 117112149942421)) (lf 1859795) (lf 7822230218754297856024)))) (node (node (node (node (lf 1335443) (lf 9371765728147973521432) (lf 1335443) (lf 1335443)) (node (lf 15772115115) (lf 8412724203990356328502) (lf 15772115115) (lf 15772115115)) (node (lf 135804116066455) (lf 1130522267014070342) (lf 135804116066455) (lf 135804116066455)) (lf 16712130791)) (node (node (lf 3288473613) (lf 7527082315773431414812) (lf 3288473613) (lf 3288473613)) (node (lf 8120623157) (lf 9371909876321398472788) (lf 8120623157) (lf 8120623157)) (node (lf 140202833862871) (lf 7969759128750899150860) (lf 140202833862871) (lf 140202833862871)) (lf 3195149)) (node (node (lf 117659959222418) (lf 7822230229749414133804) (lf 117659959222418) (lf 117659959222418)) (node (lf 117111747289221) (lf 1144042956669141082) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288199) (lf 1071978764487606320) (lf 135805324288199) (lf 135805324288199)) (lf 3195211)) (node (node (lf 10625756950164884652048) (lf 8265096207105371308084) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 112713566560397) (lf 137998776008726) (lf 112713566560397) (lf 112713566560397)) (lf 69826572574799) (lf 1035922479140667403))) (node (node (node (lf 11074117765) (lf 954846689926742040) (lf 11074117765) (lf 11074117765)) (node (lf 1400999) (lf 9150539925943575281722) (lf 1400999) (lf 1400999)) (node (lf 66526426865689) (lf 1130534363252768862) (lf 66526426865689) (lf 66526426865689)) (lf 1153058410315284712)) (node (node (lf 12013723795) (lf 8486322014807327686684) (lf 12013723795) (lf 12013723795)) (node (lf 1126002723126591642) (lf 9150611997831264501844) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738332016672) (lf 7969741119849947774998) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3277083)) (node (node (lf 88520954929289) (lf 954857685043019820) (lf 88520954929289) (lf 88520954929289)) (node (lf 14564253893) (lf 9150666047623862812768) (lf 14564253893) (lf 14564253893)) (node (lf 66528037642341) (lf 8781695132953935151192) (lf 66528037642341) (lf 66528037642341)) (lf 3457381)) (node (node (lf 8338730055520019054755) (lf 1080962874132348980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 1130531060154433562) (lf 7449862223) (lf 7449862223)) (lf 1974385) (lf 1053968763756265483))) (node (node (node (lf 10268778629) (lf 1008889885857890328) (lf 10268778629) (lf 10268778629)) (node (lf 3959873587) (lf 8486457149184428113996) (lf 3959873587) (lf 3959873587)) (node (lf 14564368537) (lf 8781325793804024987656) (lf 14564368537) (lf 14564368537)) (lf 1720444884563509310)) (node (node (lf 86321931657349) (lf 8265096193911231774748) (lf 86321931657349) (lf 86321931657349)) (node (lf 17181425824) (lf 1117010363385856086) (lf 17181425824) (lf 17181425824)) (node (lf 15369789603) (lf 8781559990880253329434) (lf 15369789603) (lf 15369789603)) (lf 3211569)) (node (node (lf 85232590831888008332066826) (lf 9371954890327439704108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14564335753) (lf 9372063014101892137072) (lf 14564335753) (lf 14564335753)) (lf 16712081641) (lf 3342703)) (node (node (lf 1324087979878400006) (lf 9150639001836842729524) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 6107619411) (lf 1130511269750145062) (lf 6107619411) (lf 6107619411)) (lf 2023669) (lf 9150287705672744402968))) (node (node (node (lf 112711552966797) (lf 9371972893730832941080) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098977826827436180) (lf 8855446073854818779212) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 745501) (lf 6272559594774731063308) (lf 745501) (lf 745501)) (lf 2105585)) (node (node (lf 1237015) (lf 1144000075715526684) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 1035951066443415642) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 7969930279830390702118) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522875)) (node (node (lf 87971467575444) (lf 9150404814656219037748) (lf 87971467575444) (lf 87971467575444)) (node (lf 128656552321218) (lf 1130494775330652172) (lf 128656552321218) (lf 128656552321218)) (lf 16175177963) (lf 3187075)) (node (node (lf 15570616484) (lf 8634031089679745056822) (lf 15570616484) (lf 15570616484)) (node (lf 1098995421161226388) (lf 1130534359763107882) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2040053) (lf 8412526029114077249560))))))
set_option maxRecDepth 524288 in
private def p26381 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac40058c0f04622ffc03482230c8e17cc2f481f517da06c41678af9027e068c0a481a9175630ec2528289187e109420388b695f3013c0fd8c41171a1b2436886850d1e1b7438c824f012202b461983550692306461282e715f12e3602781df03c20a242868bab184a36a408e841d06922f0461f8c33032605c257cc50d065523c63bf86c89047066c6e446b1801605863278093848208e2005c24117fe37246078093044e2e341128bd9007e01a4040808502fa2e540bc8bc102c205b40054161981e193c32685f10bd204cc0988c3b16e60d8c1af83591882173c61983a5069a07d42e380ad02c230942958bed0a1a2c52005c09304822ffc6e48c0f044e2e341128bd9007e02040be8b95010a01a432380b111e2002c5d5804d031e373c08286b10d661a2434586bb0d4e057c04c81611b3a30b461f83ad1b75002e47885f50bc2024c1208bff1b92303c1138b8d044a2f6401f808102fa09f4042838700d2193c323800b02c230b42398c3f1aa230cc1d2882308062be420e8c2495f30eb4175805106521c4434286950e460f242e3805b18820d6c5b948238c8e069c2514161870e19243238a8d073e0e6c6128c19186601441d782e702c230fc25284a90956100c6aa47218efe1c420b0c3af00a2064c04c86a30d4e1a1434587230e2a0f1c24783288017303c1138b8d02fa2e54058822517b200fc0348649001630b4546839f073630946198051075e058461f819302be1afe04c86bb0f021a920b0c649151a191c1c284a50046130c0ed855d06c9002e6078227171a05f45ca80b1070e01a43248af918660eb40058da3187e208c390868d0d7e058410681a310c9208e034864b06f20dd410682eb104630940d28d648017057c35d86bf0d121a3435287210132002c1ba4af9870e191c6a883a3187e30646ce81931b9923c66e48c0f0126191c57c8c2d015a30cc6a88c3f11e211cc5d5864f0c9a303c12680ad014a30cc5b98361027e173c4334af9812609045ff8649181e0e0411380ad1b7d23c6246808f011a3724049824117fe01a432486470be617a407f8d991b9e041435886890d7605740af820d08e630b45468c250856102c478885715f206942488ae69b9f0a241228bec9b9b0ba40af83750d7e1d743904db9813236e4355419d809e077c0ce86c90efe1b026e5c19f0d8105a632581689b9319341714dc7816a045a6e2c10503be370635a875d0d9d36d608280550f3b1abc0b7c77f0d29024e1208bff1b6a1e7404980690c8e17cc2f48dc1059e303c0b8816f18662f2c6a88c3f1b3a1d9c0528b73027e0d7c08e8349084137065d58db5048a0b3c5f68289125936d61208db517fd36f63c3876a9b6b024c32380691b6a30fc1228bed181e013c6de4db580d236d40498d9d0c9209146d48bed181e2f04027876708e605c404f8dc11859370e1cd83809b830e046dfcc3307362e326ccc0af016636626dacdb5187e2eac02680930c8e09046078bff00d236f60b78171179636ee6a88c329b6b2eac0268d9d1b6a01ac2398bc10c9605a40498c0f02de1d9c5e5809f02f22e326dcc1df1b6f1a3c3684db58c961924616846f178236ce0b58021070936c60d384cc9b5f091414c4dad8f121d463c187509b571b4404c868f0d5536a63258da09b4f354461f4da58362077a049c647048a09046d18bed181e2ffc61f81b1094a024c0478da5049e2f0436e81870d0a2f2c36a81a7041e056c0ab88969b4b192c0b4816b034e02f45e581891755368e325819703262eac5e08da1817a05aa3b3c24f0dc7026436e819f8efe1a8a0b8c649015a093c36e86850d4602641d683af0ecd05be32586470152093c36e86e30d0a1a3435186c50132367461f84a50956067c0b6816f02d22f020b7c16d02de05c45ca8b8d1b3f00f40404d9d8c920eec1db8767984a2a3461646938d261d9a6cdc6090cba35266a486389b3336445e04d938be617846c94d9787820e926cac1d51515364e18b83f89b23192c0b545b18ce216c43344d8f8c060c441fc4d8d8c3a17fc2b28d6e9b17018c1024d8982260a626c3c6090cbd1bae3c186ea9b0b03846c1c60504c209f26c0c6231af135fe0db80249afb038c0bf44498c060f8422480e307f535ee31084511af319ec320c5ff0c811dbe3b785dc9aef17fc2af863c8e571e1c39546ed8ef21bb2275c01f004213aa6bac5f10bc61952386c58d063a0e92341c30500321c343bf86829ae7196c2e487850f0e1d826b8c60107f135be337863e9adb0aec12082be9ad70b3415d4d69883a105c0634a8f85ea0df2546c2f507092a2e302827a950b2a14543ca870a7214fc5464a87951e14ec5454a8595122a1c29e8a849acf1b243bf86dc857f192c15f4d65883a1282380c77f0e01358e25081b9084d147e3ae86b48a37146c28f85fc9ac3098c13d41b98942189c25241b7836e06e42fe46458cf619126afc61f0c85357609f81aa96e3191c6a88b709ab702d407a4d5988c619126abc5ff0c89295632386490c9629526aac329078e1c44214c77f0e45108e21485ed0845131e263865496e32db42398b709aa71a0432a4d4f85de353a6a8c4c50949353e1cc837c839707640e580249a9b1dd439dc7830e7517962f985e51a97164432a4d498ee6351e3c387849a8b351455a843115d1351621a843b1535350e1f183e50049) (q (ReplayFast.packedGroup 6 0x2ff2579c5e90c9a178431e85f307f2220c5618b53087e09045fc468d846217a42f885350c9e19342f985e1013a0d841aa835f0b9e0fe431e8af30b86220c3468ac316a61b7421f868517ce1b240504af38462308c60b8beb077a0b9c498c0a10656095636887330e31027603482310bd217c429a864f0c9a174c04e825501421b2436686850d161b74353868d0b8a30745dd8c31077a064c04c468d8c9619245a68a4f041a094a12ac0690c9619245f28bb117d20ecc2e28193169a293c04c820d04a908c6027805117c10276034864b0c9202741d985c5169a2c54527820d04a61b7434286a30d920264050815b176102763238be5183a02841de8930811b09142f485f10a6a002c0458647011a024405480ad013a08c43468be5183a0284498c6d10d1e1c64197840309511a36327864d0c92191c1b08d510b9e1ad45e48bc70b8615a45a642318c8e24946a8824117850276056808d06f21a3404e8231124b09045fb423180c600d432785f50be617c42f485e106c20d541af84fd0842047408c8283003e02d40f181ff04fa2f6c11881da8d1b09045fd4379815a02341bc8be9186202841af83610d9230d461e86850c6e170c3a5854286f302b4046864d0be617a42f0809d01422f945f0836106be2fac31f8be7084218dc2028af2814306c40f0409d815a024404686c90da21a14347874b0e32027460e835f06c2307c61186370b86150a04ec32b065e0b9c202809d06aa0d7c609409d98220d64617408b848a002c5ee804f184a0274050808b0d1a36a41208bb517de06c44988379180e02ac5e2813f124a302c5c181e10da21a3c38c8b9f18060cac19782e7080a30041ac8c08973f2f745c186490be217a4546834f180a14b42b4847316252e0e2858515181a0d3c60149259b52013c2fa8c0f0e321a3c368892503c20a0c28a8117023a300c05a8d6896d70bac1954379806a06c46d48bb516d61b2c36886890d1e0de438c8c0b184a013c32386b5180a12a43f7840318061454175833096d7013c0f0850b06c23032498cbdd04822fbc0d88da9176a022c027864716d6028c0538bc5180e35440fe8205181600fc1bc86890d96078428a834718050de661286d70e3e1ad4602856908e608441bc822310470e1c04246b58c92370a346c0a1011e02741228bdd009e2e7c1208bef0362208c5b580a3178a2e341448bb503be02cc367868d0d6a04ac0824823848a2f7404e824117de06c45cf80a1011e013c3238dc905122e340ef8bb50d9e02cc34686b5020a04340978403181212a41a68c0b0816300a050c09d048a2f74005882304822fbc49880a1170524c60d8804f0c92191c6d48bb5126207842858515181a300c5468c050ad21fbc6058473163e16742b18b1a8fdf191c3f749319b522ed4612804f0c8e1b34368868b0d1e1a9c38c80991262064c5e28c0b1aa2303c603482380d2208a5c1cb9f184a013c04c86a70d161b341448925809e3694411c24117dd02864988823171a2f1204ec00b184a09145ee804f0c8e2e0c120806517de0b3c04e80a1013224c45e28925173e208c0cb8169181624ee0d384a4924b06c402786471b5224945da8c030326145460581e11aa230646034931830e06245da8da9173d24963238da9176a064c60587ef883a12a2050c1b100ca013c32486a30d4a1a9c34286890d161a5436b86cd1b4a07842858515181a300c5468c050ad208441148bd103f62dac144802900aa2e7c090813b023a1054604409d859e191c0b0824117de2e0c1228bdd0016193c32686490bd2178404e80a101362f146038b6b185a1fbc0fd863f0b9e30341af850b181218dc5ab8b4f0b322d4a3f7cb830bea178413d8bd1045224ec601851512622494144829d173e04fc3f7493b9706193c3248a8d067a301460083a90ad20e4449d4c2d8be217a42a9852c984b19241dc83bd180a2a346014c198da21a3c38c8c0f8766013c32384a9080610746018515065d2ffe0268029013604ac0ab400980d2089c04f80088d670134052812b01321a8c35386850d161a54359800380aa000c0824b95815a0ecc5ca4bed84aa0262038c071049e1a7e34f86df8f021b7a5eccbc101312f2e3b886b297831acc5d5c7710d4d2e5604c85c504ab1aac12a86e58d1e1b925b9cb73177a065c5cb4b73831e064c5d34b6f800e0caa004c649049e1d9c36e8009009a01443428b9d17421b5454682110ad22e8a57cc06700d22eca521c0ad014a2dba411cbb5031e2e7a358cbb3031e2e72357c17d1b3d101e38f8376833f1dfc357415780aa02640cf86948017055c005864f02e3090411b4159809e1d9a0abc24510461ac40058c0f02b22dcc1188bff17da06c402784070446055a0b7c16f0d91055e052816d02d22f04034864715f21a1436a820f02ae05c43b38c331b3a369a0acc6b1001608c45ff8bed0362013c203816d02d22f0401f8083181e01a4111864f0c9a192c4118b95035607ec1e78c410b9e30cc2e3817102b2055c5214b95809e048409f8bab1b320a240c78dc49047208c5e54407859e101a5c6c17902d12be605288b78dba093a203c6b10016303c2038b73014a012c4118bcb04622ffc111824517da06c412786dd0dc21a1434586c90d2e077c1448bab116e045c05a8b95005604c402a48b78096048409e805500562e52203c8231796) (ReplayFast.packedGroup 6 0x89c4b54159801609146d4802902be0dd40438af901161924323804f0a16056454687ef031a30ac6148223044a089c1df819317aa2e1c0fd803f16da029404c86a30d0a1b746e480810d5e068c12b8b910b3a165c098888a82b3002c28a81b10116306c347815904221b5434286dd04a2093c2e2809f183a1ad45c2415980161454045864b0c8e168c2cb85a10d4a1ad40b08b8512ae24dc04f81588d4b022c327864d0c96191c2e98c1d1646295c056815982b60562347c00b0a2a142c611808b0c9e19343258647044a089c5e98b8503f61ad42e98c1d14860ecc2e285510b42083452b45518362013c3248b1b0a231a3c342850f8dba095a1bac64917622ee428a8a8d176d057e0438da90052022c122800b0c9e193432486470ad2057c5d8850b0a2a2efc5db87ef177a0dd41a385d316362d6c24c849115ee2ce420a84c886eb17141a38bba82bf002c04380290116091416083750ad2057c5f487ef17c2143c284856908e2193c32485510382089411b895284271a8c36a8211042606bc0ad8bcd013207ec0528b6686eb002c04385691b522be4014808b058214442858375055e089423885508d1f1a8c36a809902b608522a8c64f0c9a19243238b1f0b3a2c6c2e785610aae2c7458584f31b0e144e6a3873888eb2dc45b242af8a16144428981b10ad2193c324864704221b5434286dd04a216744b58b1f14aa08dc0e88475055e07045a384f30bba36f439c43758052002c043856902bf193c32686490c8e11cc58f859d163602c62b185ce810f36a457c80290016022c12286490c8e2f6c5d9804f0a2a2fcc54687ef02be2fd45fd83b9032611cc04c86a30d0a1b7412b859d0b2e2c7a014cda90016022c122864900522a343f780b104822f6c5fd8bb317ea0efc035815f009e1fbc5fd81930ece1fbc5fd8473032601ac02780870132057e05680a517ee0d245b44087844601ac02786a50d4e1a2434586bb0e3e1b340f08013002e057c1ba816d070e01bc0438b80816300a43f78da90016022c12280b1031a15a40508bb10aa22fa2050c069009e06c405082110d961a363c086d68aa3002c122808b005202c40c685690412193c32485f10bd211cc58989530a5a154411b81cd163a26f4324829f059e285a0c6c0690fde19245468da917722f8c6148193077e056405680a5184e0d245b640b180d21fbc3248a8d1b52088c1128227016217142e1824d031a2ee45f18c290326013c05083bf1b55101e5d586cc831b19241dc8569080e0634027868f0f6906361dc8569080e01a4346818d0d161b340508be5068e2faa2d6c1a705c5063632486a70eb602642d68193092e063424d8baf16022eb401f81a70101101e0348b8b17ae2fa4618803f009e0214050838707461b2c60a868905d2101a058c7ef1b5202c41dc85690b4e1d6c34586cd0e222fa43dec04f01411c46327864d0c921f1c2e7854d0f7a1c4458947c78c921f1c58d871181421a3e2398bb08163089c112822300d21fbc3248a8d170e2f8c5ea8c29009e028401f83bf0d961b34344868b0d761a9c3ad85a7041a19245468da9177202043f7816d18520efc0c9809902ba02a40588bc70d5e2e42046c225044601a4118864d0c92191c2e2808d049a08345a88b130d1e167c35a87110132056c24d8bbd1aa20b8a388c06904621a9435386890d161c7c36680a117c22f8c5e682eb06ee00fc411468f80d208c45f28c1d177602841de8b550d991a360348b7f16f62e2c57980a086f30104042409d806a0202046c64b0c92191c5288599149900a612282310bd217c429a800b0116193c326808d048202745c08bdb17e6027c1de802916d2018c1bc85d317ee17144418b8317690de6327864d0be617a42f0836106aa0d7c2e78bfd0c7a2fe41fc85c31586220c21f8b52805300a42d2805903c21a5400b86850e220caa04ecda9011a05841208af9048a17a42f885350016022c3248647013a0de4346868f07020f44492822712c625a42cc8964924b08c45bf8b8516c202841de85a48d1b018c34643798c8e02a4052809f16fa2d846a88378813b0274056809f1711023612285e90be214d46d4808b001602341208af9124a2dac521809c96d71ad4347c64916d61a3c05480a516ca2d8c5b68b710ad22c4a5b5c3b9077a306a347c2310c9619243478be1176e306c05085690d9a29345898b558d16056c527468f96aa028436885a50d1e2db438c8b6a96ab192c3248bb117c615a41758a4d16260cac0ad86918e36026434886ac8b4b1b2436886850d1e1a5438c85a4924b091412082310bd217c429a8da90016022c5ed8bf316d20ef405289250d6a2fd4175832b0e221c64342868f0d2a1b4402c800503c12bce36681930d16293e3538098924b193c32685d31486192c57c8bb317e62fdc5b483bd0b8a2c54527815b01321a8c35386850d161a5438a85a596de0162046c245046217a42f885351b52002c045864f0c9a192c324864700c602343468af30ba624943e08b4d162a293c5aa85a517062e7c1ac824117662fcc5f8815b05ce026419586a717871dc438a4bb58c9a17a42f0863f16a60a841678a2e973f19342f485e10c7a2d4c1208bfd0c6e2fe25c1c063110617d42f081fb0aca09ec5a982a313b124962e2892495e7018c045800b0c9e19341b0835506be173c57985c30482))) (q (q (ReplayFast.packedGroup 6 0x64411886aa8f0b04ac0c7868b85121a2a3bbc49312911db601083248ecf02dc012475b866e109a397c13903411aa650a8a190a72284a04cc6a901311c0e23284ce846308c4381472d8b8a0f2238fc06900151c6e39086948da3012c36841618492058238ac5c504ad101e20380988d47012c04c86a30efe1a5402c80050d751c4602080828df702645e081068d4f026435186a70efe1dc434a87150df60ca2382c04b0df7001c02c46d588061b5237cc28b0d151b56090811c8da3095c6b38da48d5b1ab404c46cd80521c92364c6a301311a5e34b87710dc2095a02dc04b00b51af604c86a30efe1a5402c46bb9b56078235bc12b0d151ad66b382568d631e0c3b685dc80ab012c02a46ab855a0b1202ac02d00a9028e09280a30d15015e02580568d4b012c01780568d1f12dc1e5468b8096000c39986d103be004c0028db48007012c34d86b70005101e20381e28d131d7438246858132372c0d045e197961af22d1c41302311546384871a885302641e584290d45083e156820e8a2301a4107449b8f061bea23ac7830e5d0e6e3bc877686eb1aac04c42af8e5a1cdc3c7427b83d60a52129c1ef052908c63b886cd1b49084e0d382e08423184c249865e8417022c0b0418d816e05aa0b0c64d05b9057e35782e282b71e1c3c28d8682b3255424c894c811709240044087816e364203ac4c1084d00ae3b886cc80531dc434b400b809a02645e0810c80130914005808b005205640158be30c922a345f083bd173601341098dc90482021c5ed800900d22dfc04c86b50d462f9434285c50a1d00ae01580290016022c12286490bea17c42f4804f0532090403a8a8d070a14d4172815b17422e741de85151261056e3248a8d0c9e1934323828902b62fcc28a8a310b3202c4517415b809e192c3238da50d921a1436e815f015a027c11885151462279c2cc820d04a101d612280291b9209042f485f50532013c01581590016022c32785f1174601d414481b103be1b2434286dd02b6057c052809f16da2e1c0fd8237037e082a0afc64b0c8e093c12b820d0b3227a20adc64f0c9a17c42f485cf0a5a057c615408d8f0e1be2015c029005602341208b9c811b00ac0ac8029048a002c32485f10bd201d45468535011a09045ed408d8c922a342fa85e9053209040c68bf280eb09045fa402b82b200a404582450c9217d42f48069053237240158ba317c601340d882891b4a1b2c34486d70422088c112822717aa2e1c357803f01022e440d18252805709140148dc90bd217d414c820900d20564005808b0c9217c454683850a6a00846c88161011a2e6c03a8be1010e07ec1de802b16cd02362f485f10c922a3429a85f505320824327864d0c8e02342e983c10d6a35445b9815b04f608c461083bf001109ee324818d8a2a0a24516415b84122e845bc83bd00110236324815b174214545a680a1011a089c5bc415b8bd217d414c828902b505862f485f50532193c32685cf02b606341448160846319245468381170a0e6c60e418d8c922f8c5f58a8d0b862f842848b4c82d3084436a8685116d0586327864d0c9217c42f485cf0a5a2ea42e1850b169905660ac800b077200a404582450c92191c2fa85e905323724120818d173a15a40b0800916f22e345cb8231044608945cc803f0102069c2528ba708e605a450b42318ad201ac15780a082d319242fa85e1034605f4432827d053a26f20b0c00b00523724120818d173a15a4323808b0c9208c40b48b8d034e05845bc84a5044e2e9c4b5849b12a508c6047800b00523724120818d173a15a40ac83b900d6022c327864d0c8e2e5c5b98d510ba608c45d2418d848a00a46e482410c8e17a42fa829902b2022c005864f0c9a19240c6818f032e0a2413d86b116e615a46a885d317761714519427b8c92191c6c88169016e069c0d184a517f62e4c2b4825382462062118c5c50aa1063612280291b9209042f485f50532066c0ac804f00160ee41b8806b0116192414486b3031a08c45b485690012369450b8b610d9a2e343458b630d4e11d452180988463372412085e90bea0a641b8864f0be207ec11b81bf041607ec03585530ac60d840ad8569179e2e045fb822b1729082e2fa85f30be22e3401a86af010a031c0128307069e0bfa0c6c64f0c9a17c42f485cf0a5a056c2b48bfd02bf170c2858a2e82b719243238a3514661674516415980160ee4035802901160914327864d0c9217d42f48b9b04822f6c2b482991b9201d4043802b00122d9c5bf81fb171a173c5f58bb10b8611c458d402b809a029409580990ece2ffc351822316fe1a143578695171e00ac02a40878c8e063c0cb8bb117d224ec0b4407597b6193c32485f50bc208dc5e681fd04f608944938933053a09d43f88145171d00a612080291b52002c04582450c9e19343248af9010e057c1ba815917c62a341188be1077a084c0c685970b42056c2e986b51a9e2dfc1c08bdf044e00c41c382530d3e01d20adc64b0c8e2c8c52b820d02b62fb20c6c2450116084c0058649151a2f842848beb031a082a109c0ad013e2f9435a8b7e8417002c1228649151a2f841de82310116193c326820b04a61b74342821312a62c6c0b086b50ba5082e3248a8d0462193c326864b044e2dfc35a85d31636294c1058510831b192432385c50b3a2f9435a816116fe) (ReplayFast.packedGroup 6 0x1ebc15a842d0f661004188879e856b127c3d784750eea1e543dd8b91056a1f1430486390a7e1f045be87b708ae19f41ea83fb09920f84254447783521a0426744758f2a1eec3a8847517061efa23ac47708ea1edc33e875116f619243d9847b171111d623a8b910f5911de23a8b9108ee1edc3d6c4810f5e2ec41ff84830f59176622b83fa88ef1e543dd87c10a7e11d439d8b91056a1f14033806b093e1ebc5d883ff07f60c0422184f10f62176423b87b297630ad43e2806700d60f641f087b30f6211de24c8476975f098c13e4bad863a0ffa5d4c24703fd2e8e31782968f4319fc2e7479597461edc5d487a10f2a117c24087ae97532e8c5c88bab0f5e12043db4ba397522e8a5d5c31708011e865c887a097532e442328ba897472e445d18ba98f2a1e8615187a1174f07541404ba58d0213225d1c1a917222e860318152973f0f841fd4b9197221eca1e8c58907a12e7622b83f88f5b0c443d64b9b863a140a5c8c47f08f62e425ccc62f02260a5a5c8cb910f5d2e5e3408b958c0a19522b7c5990add2e4e340821297231e6c07780e30f420a8c3ca4b8d80c60dba5c0c67f05c51e9e33f8654856b19d415a475781da0ffa398c4df09ba009215ac7b3056a1cc43a686470eae1efc5c187bb0c0219542c6879f88fa1eb23abc6470f4d199e2ef8654856b0ad43d7849f88f61eca15ac2b517021edc24f87570b6a199a3abc5ef0c060ad432387570f3619542c4848b0f591d5e301806500d219542c3858b16f61eec3cf87570db608bc0e081c30f422e2e077827e856b2e043db849f0c8e0ad43d987a788fa11ec3d687af0b062e1a24fc06700d6123424f87b30f620f7c23b42b58f7e2e4c3d687c117021edc15a85ed0bbe181c31386290c3a1ec43d387c30f6611ec5c587ae856b1efc03580690cd6199c2ca856f056a1d5a5c5c64717222e343ba875117152e4e23e87b2972314fc3dd8457171f0c5c1fc4b8d8c7210b421c829f07f61e5407487a097172e0c44587ba8dff115c26442b58dfe0ad25c0cb810c8e12045c447ab89b613fa15ac06700d20b0415a87aa97131ebc5c3c6030ca92e1613182b88f570b343d54b8380d601a45bc4b8180d601940348483090a12043d6879b0f5e16442c1858d0f3e1efc3dd84d50ae21d5c36d822f0382070c3d080ef05012dfe1cd875296fb11e43d94b7b80d601a42c3857f0f761efc5bcc4d50ae12dce0278719178636dc527800f03c12dc61c0838505de0eaa5b7c0a701360294651471b86561c6c02c4b6d805e2dae052805896d30dd435b82c496cf00d404147ef817a1fba5b2c59107512d8e2e085090b4d2d8625086270cd12d6e14381048827045c08f841302a52d5631b85428fe3019c02781911b71149627487f085f3148429285fc85ef0be417b85fc969b15441944b4782de078257cc26115152bde4788a548ce7189c339849f0cd52bce2c1857a94af136c27e4a55850a24da529c6750cd10576156819102b9294607a80fd01722a2a526c44507c2363a521c2e7065128d605a811e94670784517c017065528b6148828d0bf90a961528936846708cc32a49e9881604324f3c0d9038e00924b5c6e504ad25a6176833a92cb19d417149638a0e0cea4a6c1b703b51ed66db869b00b51e1e173832a854b1b3c36282a48f070f542eb43d187a2175a3c0c5830ca91dfe00f80bf04fa076a0b4c3130b1a35d427e4071844e01a4038800502d11de61d786c885e7093c3af86e085e30bcc17885fc8ee319dc6ab476f85b2195214dc1190c5e0a52149c2930bde0a6a3b5c1e30ed3095419542a98c6e0aa23afc02900b10676054819c80e3019403846bb809e1aea203c04f080d169602885a4841f01a4107468f87621a3a3aec64b1ad9028e0c480a28eb3192c6b547558bfe356202cc04b00b10576033815c83bf013c0ef416380ce058a196c05106590cae028832a86ef01ac1bb432980a20ca2198c05106610cbe028832e83cb013c0f241e1809e07820f1c04f03c50436026810c820f01340834109809a0422085c04d02150416026810480e70194039407780ca01da10ac06904291d3e2ff87b48e8f1de43b7473d8ef21d1a39bc7790e791b663c186d88deb1dc437a46c98efe1b2238ec77f0eb11c2e3bf871c8dff1c2c37f46f18e161bc236dc70b0db51cd639b87348e9b1da43aa47498ed21d2239fc7690e7d17763c385dc8e871e1c3a747338f0e1d0a384c7090ebd1ca638487288e1f1c2438746f78e661d32362c75d0ded1a1e3ae86c480331e0400c45dd8ed6177200cc687003124ee1568191058924de0278da48b63191c2d849338bfe35ba498c6771aed249e2ff8d5e8c8b17fc32244ff8c0213fa13fc60504fd15e632485788cdb191c33646698c8e19a215dc64b0575199e32386668cd7191c335463d8bfe18f21fdc60307f515ee324857a89fb180427e45058c021412280c6010a01140e30085028803180c20043fd8c060ff21fcc60307f10ffe30183fe8afb19242be45778c9215da13ec60504f90a0630282808c7f17fc31f46438bfe190a15ec64b05790ae632582b8924b18146b048b78ce61952445c58d0ca9208e09e8dc68fe3139c01247ef827e045a3e3c591046d1ed622886210c791e3e054824e8dbf1a0416e46d78dbe1b5a383c4c509411ade39987068d57029435b4231809e)) (q (ReplayFast.packedGroup 6 0xa7c45d4e4997620b247214e478c5e044c21245e78a66179c65882cb1c892f9e3118be69c8b090c15c4e43847e36622eac2fb0ba93906218843b15c538fe26b85a10ad538f62ff8677181538ee13482c9057538e63168d98919b38e471d88cd0906237a71dc4850916296a71cc48709021224468403f807e020a71bc8e70916299271acbdf04ed38ce29d8c089c63074411b4e2f97ea13f2716c5a1179e38ae16082dc9c5318ac2954e2785ea0dfa712c6090c222d1215fc64b0cfe08dc11c8233070a179c0108167057d388e17d83849c430e641fc83e30709387e23c88609c3b0d7427e4e1b9a860fe41fd82ef1c33036c0124e1797f22dfc7024981900e0a844c0476787f20fec17787669c2b124c56b4e13863e1d5a708c7530e6e3002707c869053a286a706c3e70049382e6fd89cc8f4f192c30087a6884318ac2104625853e285a29ac6250a6938261f480249c0f0a7c5004e058a7a3022701c5f70bd61082700c31317d137fe2ce853d1b3537f605e81669bf711e44e04c2f83a214122a3c547185d37e60e8823c9bef151c5f94df58c22167432d4df3829206aa6f8c479133d37b66f68ac89bdf156427e4ded8b3a2b026f5c5990b422cca6f4c5990b422b0a6f3c49109262a426f2c5990b4227626f1c49915c9378605a82989bbf16846a44ddd8b42366a3cfc5ff0f3d376e1e98b70899b19f42664dd98cfe0b7238dc71b02a11ec62ff87b0958f165c5634dd78b3214fc6a445718e8e1d4c2b84dd597fe18e430689b49ba70f041d54dd181fe103a6e7c3cf08c613226e6c5991b35372e26c8dc98a9213fa6e2c59d179d370e14f8a1e9b832cec6dfc29f14452ed60268bb49b5710d46d5456f8a7a15bc5bf8c089b7b154c2974dbb853e22f26dcc35d068a14ba6dac29f118520f621a883c9b5716742498d489b531824307898093cf074c4f3477f816a1dfa3e2c5390f891a461dd8690985718446154715815a1c525b1c3bd16c501c604f80708da3029436841638326058a603c603180d2d6e0ca8b5a8f0719f43c1468f81561a3a6d3c0a904ad369629c8b7a8eab19e43aa444d8cf211326d1c5150b49367e2b185d09b3b070c11747598bde1d626ccc2690529294e22283f88c4f189c5294d9189b6160427f4bc5978a15e26bcc263057528d6173832c8e37047451a81528b4b1c6c2d24d77836207926b6c47b1ad935be1818bcc9adb122424388ce8c2f185c306861316ad35ae623847b090e20b2623c83f08fe1f42099c133188d359643d88370606212220bc4170951358625e83ca9abf025c0ef8dc1021535662fe82f11aaf13940124d498c12352432d4d55903e201c14f8890996319fc2e94ca3850a101a62fc58309ce0dec2bb47c589a62dec2ce87c498b3068c33a82de8853171c2144c49989204ac6584c4d886610dc21c8ab68d23019c028840503261a445214c3f8a2a0782260c4c1094130f627e85f707fd30ee28680a918672dcc1988c318022005c35d40a38516028a617c4d909f930b60d681de9857167428b4c2983621aea613c7171786147c527800d020d309626c84fe984717dc2f584269843134c27845338cfe302a297c5330bd614ba5d6c3e11759307e304865a983b164403f83aa9837070c27b471b802e001438d49338c3a24ca60cc10319a9305e2b28644982b04bc626410d83ca37040864c138c462fc2608c4d90a611a2e095868a8b4b16940f04c0f8bee17ec0df475f8ebe1c92239c2ef06f9058e23981628bab0bf42fe413d827a04622e8c5d10ca6175220cc0c10832047a2d3c1950219028628a806b0ad206c435d81e101421b4c12687090b4d1f9619180430a0519ce1688672831b06040c6818480df1f9403787cc981b205c29d88149817192c32a4c098c1618e2603c3e10c5e17f2602c33b06d5300e22e8d8e980313542784bd78c520b445eb42138ca6084a5ffc6090c712ff60c0817f007a02125f4c4d917d12fee317842097f3165c26b856a97ef164403f823897eb0c2c18d80248edb006c3b64bf38c3e2fc633d863e97df073411a46418cf611843204b47968e01625f6c063040d2fae395840e97d3152427e45b18c4a16c25f3c55f0c7d2f961ad83f888eb19ec2b2863e889b113423a4b6196c219b25f1c45f07f52f86031855308a60cdc1b54bdf8e7e1bba5eec443173d2f6e26a84f297b3165426a820d0ad92f5e33a866a8dfb1d3437e4bd583460b7a22ac7470f1506f631084551af106ee0dd81bd0bf92f4e26184a697a30ee41758515066103960728280979f184432e439d873a19520adc15b0ee52f3626a84f4871b0e341c48c849793172c5e3c6930ef504b6646812d18e92f162be858306f92f0602180f8977f2a345478bbd8b0615e25ddcc5f0ad2316237dc04d0df5144612786d70a212ee61de850906552ede05e811e976b06245ec810a976715b4160820905712ec6164826905712e4603f81849713119c3224b8383520b8a5bec287197d2dee26984f28f8b146439987388f87073454547c181c209f23dfc0e904f903f633b863e81ef03f400d80f68f6f166432e47b3862613f23cdc31709f90ad615a879b08fe1eca15acb7d0f6e0ad43e186790b591eee2fb84fc8f6319ec32a47af8afe19523d6c4f10e6e1d4a3cfc6770ca91e562c385d6893f17ac27f44758c42190215acb91093e) (ReplayFast.packedGroup 6 0x2eb431d84710c262baa66fc7670b7911c62c683ff175a17dc75e84fd08df14dc6b9421d9c762ec40bd83ff043a350a236c46d1a6a11bc66f446d88da11c46724e61967e300c2a38ae90b7a37ac59984990cda11c4672817b0c7710041ff863b0f75388618b82bf1c420a7c151847d1d623b5c4174e218b1a0ea403d829f0546380440980e307fe17dc7308d429c0338ec164817905b52ca65808b29167619ec2358edc98070f8422383f896530c5c14f82a314463b5c43848f98b3a14f42e445338c02161c2994545862e151215fc4a504e60afa3b3c58d1c0111ae300858d18150afe15f83810c02192c2c6831d1da6195427e863b1c420fe420083ab02f62ca215fc2bf180611ac3b388f908f22c94777c29f143923e624184791dde3bcc47c8ec49de729347794ef585462042779ced30b1a0c7427e85370b320dc4779829f15be124c3368be9162d3bce50d8a071de3124c21a8d489ddf286414f8b209dd307d42974e1b853a21d2235c64b08d61ec42c683830046007422e8e1a9d63284423e89ee88d71d9c2358b431c3b0a7c514446b857e38743b38eb11dd611241f08c03151a0dc423e8ee907063b144f780210c12096c08b846b085618ac53d4ee988920dc42c6831d1da613f4777825b0c2a0a7c2358ee89ddf289c776c2a310253ac63b38eb11dd739ec5824eb18702300c15f8e1d0ece0dc42c6831d1d62096c30a846b1da613f414f8ee98a962cd2235cbf909ae19b43a9846b0e8d3ac62c68371141212643368e0114411d9e3b383809c3b192c581847d14fe16343d88b3f0ece0a7c5124767863a163471d8bb102ca08741c2801d05f60bf43b38e1d1d61188e3118ee784d23b02721c2c9176218bc7214bf38a9e2fca772c09d06d1300e6018ee39dc22a9e2408479154d3b865b88ab2965317ec3ae4ae7967225645948b3d038614fc14f82a3144621c41648bb1047e0a4c6cc81130c5a2b9c598840589a6369439c873f1a8e1ccc3bd8df5185610147024edb85920b7a730c1c91735300e6018a7194e23b745804c038622398476d8ee108f2300c58e4ee18bda11e458e8e630c82285c76fc29d10c93b6e5808edb1cc22cec76f83ff01c621c4731829d14453b7e7308b3b0bda398c3208eca9dbb11f453e4edb88fe241276cc63b09f9398673082ef06220e0a730ce61053e0a8c23c8ddb142e219476bcbb10592038c11f83ff0bda366276ac55d09f93b4e17e83849cc30e041888e6107fe0a7c1518a2310e238ec06b80e302cd39862f685fb053e288c5d882c91cc13b460bb81669d9f2724766c479137929c6241847914e1376e2428dda9d97288c14e88709d37192c74d4e1589223852764c48308f229b215fc2bf07013b1e26b8b449d8b3b1423e847915013b16582848314e9176e2ed82769d8705dc16f4ec19c860ae275fcb0f08f22cb275ec49909222baa75dceb9160a11fc4844eb988f2121447e4eb7931e11f44db42bf9d4a0afa71fc23f05711eb626a8e3f0a761eb275ac9c708f226ea759c9c308f2273a758ce13004a0bbc1d5817b07fd3abe4dc847913893ab675688a508fe26da756c479090a228a755c29f1d430a8c40a4a779d4211e42418a769d530a7c753ca1f08f2284a752c6031d4716242994ea1950611f45834e9f94f211f457e4e9d9a9a18e274dc269180d3a6624c8ae28e6f122c4cb44f58dda1cdc13b8e8f09e927ce14e89f2917f0a7c45f4e97853e0a8c3e64e95853e27ba749c4df039213fa2a2c58709b2151427e4e918c5617f2747c30101920ffa746ce8d11ae120c4844e8d891612145404e8b9d16120c24288d29d1729e424589009d133a24541848b12153a26241848511b13a1e14287530e7a1462742ce85131e122c4524e858906121444f4e7d9322122c45345e780860ffa15fc381057e192c2efc5890f3d1336552847d14bd13262d08e3f1b5a2f3a07ec55f01f90afe33f84c9070216242f382bf099a177c73acaab08f22ada2efc5890cfe0afc26684c90a66177c724829f1cdb27dc23c89f89be324fc23c8940857f162473a8217057d179e1c084c9133a16242f38df091bb11f453247a78f4e11e423f88de8f4f2a8424288dc8cdb38fc6d68e82899319b4264467189121e9a336c671059a16d433644c9899216241c04e3d88f6121c4c64db185421ffa47cc29f13d9132624484c91c7a39b423d867d1b6223e271ec4c916e1376e23c88f896e311ec2408b00899338f426447a788f6120447944cd9cda36c46ed44c98f4e39f473684c916e213340d38dda96e33a146b644c99cfa19f424483711d0e0e041e984c9085a32c42ca8b7100fe11ec47a88fd09aa15ac3a9839b17fe14dc3c14e879cfa122423d848711fe29dc1e98e85834e1332741c5a10c22196a73ece731cfa3a0623d8481160939f623d8e7c9cff0a7c4974e7d890214cc2ef8e491cf70a7c5084e79853e24b273bc2c91c7307bc71c4e75842e2fda739c47b090226da738c47b090e12045354e6f88f612045834e6d87a60e026edc385003a02046ed4e6b89162972734c98909162282733c48b1311399637b87189cc709a45d882c90c46398611f82949cbf119c60b4e5d890e25c272dc4930cb5396624389989caf120445d4e558876271a2f3c3d30bcd394e14f89f89ca30b246ec4e4f890a267a726c62d053118fe311863e9c97)))) (q (q (ReplayFast.packedGroup 6 0x20b2311c49308f2398c798892d1432070c31187890e762fcc3548bda9e63190423c8f3103860a743f54f318926135423c8f310f16188c7418bf316293cc612d861b09eb0f6427a4f2f886e05e423c84810c9629646f88de70bbe070c3a786230f121cec5f98da515493c7e503829d109d05e621b8e6302f22ab43208479143a0a74435461b84b6186c3a34d6389022b3221bc17902f6192c5f384a3136a10dc2ef8e0e886f17fc33d861d1816398c2c984791e562b6c21b455f8abe2e2260cc48113512ab623c84811559115612d845497cf19ec1318f1f04fa05dc1714adb976e046c138875c88ab115478a46418c8217b46b14437935625d43fd845d086e3062311cf150c4524c63108451126119de33b8be68cc3070454546239e5e2b6c50385990c460b043304f2f8c26084432d82c10b32188c50b4add8922124c56e4f2d890239b2782c4811be11dde24887769ac7038c23083fa8cab1244249884e85ab13542b642bd8aca07fa117c1c3045e2f6c36d874082f30b5432a82bd02ca3bec0de811702f11d3e2408f048cd7120423c8aa28c3b120423c899c82f30b3430e866b0cde1d3c2288b6105720b842fd81791ac60d1c1a08a8d074d3cae1888ca88cab19bc2ff817b0c963bec3a7855f0b261952794c4a508492e161668b8516c3090c5b04f2794023c96150884896c319d45b04d9786e2365a791c1d50a013c861b8830107493c7e131875c9e3b124c6fa40419e0e01040c14f1b8636140216ac2d50c452a0e55c848715053c662438a7e9e2f165c59b4f1386260e924c4c48109062622532cf130902299278ac5990c2a196a532c48314c93c4e55b848715010af616682bc86430a7c4fa417b864205ec52c4f0b859a19a47858974978f23e45e38e049e2313642804f0f8aba13fa786c1a3170139c631683370a6129667388a589e170a8462c87fa9e0f02140c14a599e0e120c23c8a589e0f296c23e8aa08f67075c28243218b1a0c84783855d0f650c862c6801d00f60c845344f09957211044264f0789be137466f43dd960a0f7455b4f0588f22aa2781c47915553c060d1817f176e053a518c6090c1e182c5184eff85920464149417b862e05ea77ec9c1086a26aa77dc61d1bed3be64ba8ef785421fea779c9771ddf0a843fe49b3885a10040718ec3139a26cc21b88049ddb135c2cb856c9dd707b42984ed984c63b5e077827c9da70fe432987ba936b3b4c4e1848f13693b4e24984911355087610e88029d832004150897a843b0a844be417b843a05ec76080ef1cc13b0e76187fd087226b2761c441086a1fe2760c3ff0bf609f410e817b1cc3383c75b417b8b1a39842ae84fd0bf213743ae817b14d139862c6840107fe17dc27e835d1c460e92710c5991a9138662fb84df09ba0ffc06d80ed0049383e241847913191e7e3cf82ba9c030fec2f68df7894219aa6f7c869086e2b7a66fc79f004a2ece0b2875c843b0c5c10e479f84de09c4012466984d20b543148ec0843b19a410e83ff0eb319d41668ec3057b0af415d46698cd208743cf87590cd51e7e3cf83ff02ee087433a82cd05bd20b6241847910592c6e241847913d929a61c283a8857b17bc15e4a5383ae1402334c3e109410af633a82cd057a090c33448198c1a183c504479f843a17b4335c675059a19aa31dc29f054620622a3c2ef06fd14ce14e8a2688d7166460f4393853e3bb210ec317043a0afc251421d88d60e4c18b821d14ed0afe1f08a52843b087415f858d075211e403d858d0a8e2c9210ec317043a29da258c2a31aa908762c682bf075201ec23c821d1ddd11ae18b846a88e321a42248ade88df135c2d08bb3179d11ae6fb879f0726192c2358ec50f62194c2ac8bf10bda17bc17183ff02ee1d72235c2bf0a66163438683a9078201ec2388b1b0b3211ac2a3821d14d2286c27e861508dd11ae15f85330b1a1c341e083a900f611c458d859909260afc2c683a919be01ec23584ad096237bc31d86af14d23b646744def857e16341d4807b15be08742248e0e98070a744344b1b80f61634590854794d237ba238cb1b163a300c2a38a6915b62c4c27e84930c2611c26fbc479072534d622e8c168f3f0e4c3cf847909060a8c654882c90cb0a8c4324ca981c6117c2004b298c12167429e8d72902318b40f784d90a9614b23cfc2bf072614cc2c6870d07520f0403d84790f3e2ca42cc8ca90ec2351c60f829f0546124c70088110892281a654c5c90a6e29a427e4b2980f6087414f8a188f3f01ec10e862488e314dc236c59d1ae50e4e18b8393160e0afc2388b4314ee192c3cf8b41167a163423583a90a8e18ec2de8b3702f6165c236479f8b0e1e7a238c2bf08e229da129c62d04a511c62c683a900f6087470e4393965211c418b8393160a398c5088ca9080211842b74ca981c615be14e885e87270afc299894f1606166469a8a6b1cf62c0c2cc8e3b1762082411f8d990bda18b41fc83ff0b7a2bfc216817b0ade0e3e1c9838f195136661648d989a6b163438683a9078201b403d8a69173613f40e085370b921d8c36c822f04122ec42ad8eea94d317dc26f84dd1c320ffa238c3171652388429982bf08e234d42cc847d1d8a300c53484990c260f7c32d878b1cc627bc12d874709ae37dc53d4d3588fa29fa238c70d0b1a0ea466f83c108d639842cc846d02f6) (q (ReplayFast.packedGroup 6 0x10c432049538a7e13544a08a931542070c24c84f30a2611aa3d6c7ad053e390c514493f8dd205dc23889530c1226cc49f8dea936718244d9893f854611ec4a7885f0386068c49f85dc936718244a08a931542070c24c85dd1bae11f429b8ab512a2296a4a9c32108e21aa2432c4e503d214c23d6cab9059b10c4576417788e205dc1668ed713910b360bb8603059a254c2388bb302f2192c55f89b715c210b44d983e1173e0fe4076830110ca271c52687ad06e6263a4d9c9b306223ada570c17708e22afc4a982cd176611be570844908dd2b864db89ad0932375c4e58ea51d6d2afe76b817792a611c40bb89c91cc61f0451182a110e105de2388177152339cc4cf446f8ffa0a845c2897682ef254c16684711766192c0bb87c112aa2a2c0e08a9117b61ce46a3874308de2afc21f8adb88f6217a548c9550c0a14ec55f843f152221ba55fc60515622a467088ed892ab11545498439108105de4a982cd0c1211c473187c1151609f40e0875d0bba05dc29f8b81144a0a84439493f8a7e2e0458142cd92a611c44aa8ed7139e0b34334893e943b0c341ff495592a611c419089cf0f8221dc73182a11451254e238817912a62732207c2af081d254e76b86e888e311e423848658c563562330c2a1100516c607f829288e311c42d8895308920f84330842d08820fe4188882c8cc319844a985b1089211c443285b11c8619842d8895312aa11242388a1d0c12285449682a10fd528764ab8a1d0c1e2852330c5b11c8619842d8895308921fec23882a112e9254e2d88e4308e2198456d49518cfe0f423bbc9bf05422e040d187fa8b6311c4330817915222afc2d88777085a10d477080e3053e0fec50385ed1c911dde31282c9176208fc6cc862d0eee254c58981c309a614ec7198d4d09e51dde3048ae10bba070c3bb8ddf12a12b8629d853f1bb22c52312c6250c1239e450ac1c3053e177429f8a191d4a2c6a2d8ca9108e216c421684351dc22b840718e008b6305e4330847115222afc2d88957163e2b840e1860d0bba0a7c29d8a1d1cee2c622d8c1790cc211c45488abf059a19a477786251cf2070c14f85dd0a7614fc50a85b114312afe77e89bd1e16270c4da8dd7137e3a947074a9188e21984748861d16422ec411f8d990c5a2a9c548860917d61ddc55f895097d7070c2ee853b16c312045524b218c4a39e454882cb0c12070c2ee853f053e376450c4abf8b4214ec6a44a91886a10ec54849c1886a10ec49e44f597d61dca238c4790dd205e433084f5138211c47218a1a88e3100c14e847092ab0b34722862689eb1ba40bc866112aa2c7456f84d516c227040e1849309ea286c5d88209047e36643168b170b422afc74144f58c261354301825b09ea3c547628ea316412d860bc8b25059a2d8415c44f58f121e2c27a86b08cc33b5c24086609ddf18343078a069dc310d4220884e9dbf11145cf4ed9838e074c0124ecb8c5a07bc27183350a61198637487c11cc6198442382a113fd19863748e911d963b6422086609db3398c3e0883f101a124454581c10eba09f45ed81770e722e046a38f151091198630486609d97398c3e0853f0eba09f40bb8b811e4d3a461908aac8cc319842ee4ba188a62e826c4c33706c935ee3178d888dd31ba46bd4e6384c61f045d98b849c230f9c2718e909af705e473a4b8597620b2411f8ee70c5e3bfa55fcdad0ad90c860bd8321157e35ec5c289c5053e19a450f4d7b82f60c843354abf864205e40bd8b2d0bbf120455f43218642177c6bd8e11170a390c7314e6f88f6253a731c47b1cf639ca729c29f139538466bd83210bbe2e144cf8deb9c86394a6bdc5df02f22ade7408ab68bbf12042ef4be780c60daa2efc3210bbe2e147218adb8c3a2b5614f8f2c9417384416a464188f62b52190c669064219043748a0b053e2aa623d8a10941719043348321170a1ba4166893f92ee316477746e982f23a02320c3210cd205e455b89f9170a0a7c4cf432189020c8230dc29f14150c8633482cd170a177c30e8321154e183421a861b0386177423c853b0a7e2a942d88aa88c3711e449f45df82f23c0a2eec6391a9a2f6a22ac43f086221420bcc17b02f211547318a1f0bba2abc320886d1db20a744e245dd88aa05e40bd856f88f62bf222ac17908aa15bc4e48e6316e22acc3208eca8adf11540bc826304fa03bc77044559af605e4731845517ce15bc23e898f13de2964320829d105d15be4db8a110ade296222acefb1cc613540bc864b0bbe2f9c6f585dd0c361154491461b82f2398c5f38efb1bd6177423d861b141226b45498641053a214230dc1791cc6192c2ef8be709aa3bec6f585dd0c260f7c24c86e903862b6c32d87890f161cec30d8bdb144a14e45f98a2095b72fcc21b46e982f2398c77d8be71bd6192c2ef85dd093211ec25189771396267c2cc864115b61ff40818bf30b7a336a2eec9b7129e2b5450881c30c26096c2ee8aa10adf19042b745dd89aa0f6c2ee87390dd22f341f9827688ab252c497845512b537ae51489cf0d52190414e88768d5339bc55c44558c260f7c24c84548c4701ec0c244379bd63c5c5a041799af605ec731817917ce3abc335864108f23a9c14e886082f3398c21b847902f22a9c50b86411dbd05e60bd843702f211e47318f2f0c823c7c73186410c96188c2ef8b1b053a) (ReplayFast.packedGroup 6 0x2ea633f85571752173a750c29305b635741024e9197e619ec48182dd05820bbc48385610492173a177cdc50a263692023c04705dd087e10f821702ed1cb6056872c8d7b012c35e4e7f851224da73dc3bb14852efe17a8a8d177e138419d49e9832e27a23d5c5810aba1eaa3cdc58109b615743cd4e458b9239146004e798d32015a73bc1c103f91da61de81ad0ed10ace12e82b29cc715946094e478b161e82233c4671b0139161c48a229c870c5c5f447c58c221f12355c2890d55327e2a68c9e96cb01fc5b249518aa63b2a3d3c56312a119c633887a6973716345cd413d816a04f25c1c6811705309e0268c269c6b0a146164e338a2a2f4412a81e28ed314543b48c3e9c430cdc229836c9c3713f47498bf49a0f099c13e4cef88b60fea109c2d30425294e136826b09b23b2c5fa8a5319bd056e0ad8bfe99d7043c14c4ca58226391c2fd8ba2993f16cc2e840c78bda17bc0634c2389ba0c3c27e4c038bf217ac14b444f889e308a293c5270bf92f060d38184962718b42984b05830a060405b8bc095bf011407c479f9d7a2b7c5824165804a05943cf461787ce0bfa0ecc6171625072e0ec81ca94b7110452d4a8398062a0a64dcc9b1a0e32941148cee9937326c112822b193d326e64d822719d531260da822082633124098812318b5384605e8116810f0604043818485df0bbc0124e01820e00343644df7887620826f5c9df1251379e0608e0d023d377e2fd827c9baf046414c4dc38bf2308c3e0827d01b2045a6c4cd8504c20a6e14d82928397072c6ab8d88955b18b466f85fc8d532ab43544dc1853236fe06085fc9b3f337c14a49df930e08344ef4d8981b209f26acc0d90049355e13282670049337e1358cde829b043c0a64cdf84da009256fc49315bd2e166f38b84980712042418a6697d718bc1f4826d0bf92f8e6a1802501b60fea5e6c11305252f262fd8294976728c431c4b859526126455046558caa217c24c8850964321ac247885c817302e405d85fc8a9f18242a74b1f84da0a52589c60b15e92c2e2c286491aa52a6654c8431087e215a49ec43910911fa649e8431087e1fa249ec93d08721f9a54cca990872211a573c6810b592b8608b842695af158c1b24a378c12183c51b4ad5976e05fa55fc53b0a7e2762540c86908fa20e2511c4d50ad50b7e0bb8681034e0b2c16f4a17866e112c1b54a1587aa367a4d9c44b1b11237676c8a8a8f5b16645e48bfe8eb3069c5c047038b26354a374c06308ca0dba30fcad308f62c922a7c6130c2a2832137c61f0cf2118c2a7863c82f705ec23d88dc82f72aac2438a7482f30f3c381417782ee05ec1378179165a1d644d9817702f609bc0bc8b2d0dd227143d68449140f0a8c43647ad82f605dc0bc826f165a1ba44e289b317660a7c50f8bb1047e1eb24e4c29f138926ce0bb826f02f6255e2b78aae929321b421c8ae28eb3098c1348dc313891ba60bb826f02f605e45968e630f82287c334c2a110d909be0bb817b04de11e4585426f8cd209a4131826f02ee05ec7548eae8cd305dc0bd84790eb2284c72181770dd205ec23c875914262ec411f8ec91d4a2c34137866915ae366458884350c5a3854584853d1c411d66137817702f61d6414f8eae8f5b36642f688191dfd1d6676b86e888df10d423746e982ee05ec33546258c4a3a844bc4625853e36c2237c44110a50c8621a8a9484df05ec0bb81791d7d05de0bc817704c609a4190826f1b822722137c62502ee17ec237842d07f603b41fc826f0612337a237c46f0eb21ba4312832102ee09a473f81c3053e28a475886091d4a177429f8a2488df1d643748625064205dc131827108de273a3acc7590dd21894190817704d217bc6fb844907251d660bb82630642189413785fb0eb23adc1ff8e13061a337a374c179064205dc13189cd0bf618941348a2704e209bc7628e13004a0c341ff80e31c351896374832102ee09a4312829f155227e2312c32102ee098c548432182ee18944a4832104d21eb24a4c62502ee098c766481981c62f8a3d6c29f08f2285a312c17704d20c8431287ad129220624aac1c31c6a2f324a4c29f149a2c6a40cc8190f5b05dc1318269064218943d6844908f23be23d6c7ad02ed1dde14f82a310191896190817704d217bc6fb877712aa26cc23c894912ae10d431249b388f23bbc14f8a15086a281a4aac777103305dc190826915a91dde0bb82630bde37dc134832102f211e44da8efd138625d46eb87768f5b098c30e447188f22482190c17902ee098c13486e90bf637ec138826f08f23b1450d8e13004a0c341ff80e3180505de0bb84710f5a0c845808179167605ec6df866915ce3a9476e47ad9032390c190881908921eb4238839302ed206619087ad02ee11c440c8bb1047e2ecc1648eff12a7068c16d48199cfe070c14f88190a7e28947528eb0903320642ee8393085a038c78047ad88e205e419081770f5a112443a8e430a651eb60bb847102f20c844a987ad144d254e238817906422c140bb895d03862ec4334823f168611f46cc8ebd150218b47528b35167e14e45bd85131d051eb6762829d0f5924fe2718d568f5b3cac43a432182ee11c40bd83210dd21eb4573867f05460a7c4388a2303463b6a3d6c93f0dd20c840bb84710f5a254c6f5847b1c8639ea4a9c95503462e046a289530c83))) (q (q (ReplayFast.packedGroup 6 0x1c3c350477f8ffa1fe424988068ecb02f408c474585ea0cea36cc261008609f2358cb7318620caa2abc5870aad12562cf84950cb51a2605a811a8cfb0b2c16e4677822605422afc3ad0791127e6ab802501aa09f21f6c52f069208121cdc3d50cfa1bfa100c34304010e2e0318e208673138c19c8530860703a422f83fc857b03bc6c14147828e1fb421d87e68293251c4ae843d0fe5051e220843f1281051632485830f6102c605881470cee051448482bd0292241a15ec561170219146f982068293240c32982dd058237143c682bd1202156c5f88645040e17ac1ac8500828b19dc48180b1028e194c0a28907029216042c6890511a20b741608dc509921e34349838b11f1052633b89030162051c48084d3028a241c29e859d0c66194c1cd81490abe16142c1873b1132234427881c30606229446f828115f2127a0a2c58b0b0e15fc44c8901120a14ec2d083ed0f12051233bc0b1028e154c2ebc1ed03fd157e30487891c5619720a4c909120e240429f86090ca624142cc81490b2222641f684fb8f1238ac3db43ed8e761d445ed82d50386083445289251191052648389050b322424480853f0c12194c46882dd05821edc3c4878d0e761d443498e44828f194c0a388a502922fcc484829f04b222ea1c7c65304b30b3c16e4149828e22940e0890304b2241c2c38b811bb224041cd89090ac219dc32288bb053a1f540a482450409096648181c10cae16fc2ce822d05820bbc6e289010f12163c2c081d70b1a13ec3a889050b7a2344044838f17f108b632982dc828f070432981d5120209644848bf3120608b45c0856117e219142f7827d028e06aa12cc1d5120207041cd890304b2241c5c08dd90a9a06ac1228d8a84b307040ea89010736240c329853f04b238ac1f642598c12075448081c703a607043278bff0bba1dd4482873b09c2160c27b825911a20c0476c830311be25446a183ff093f22ec07482a10fa90fb60ea89010a7e071c0e981c10c9e10b41f687890e7613dc5ed8301120a160c4688303058a237a1f6c553085a182432e87b70b2a127c48288bb09c20a8412c87d51db2018c19a8e2906d623b4184843111bd0e6e329853b16f61ce46a38145045b241c71582ee828b194c2bf8e2d120902c60a2822d114a0e6c1f689070cfe02c21f6c1c103aa240474889090abe240c3e282ef07da0774160828511da22ec31782610529157e0ea890103823a44484853f0c120e6c0e6889903a6175c12685530abe1a242fc84e109c609f44828ed901aa17743bf87d5025e3372344c5531882141c12c8ed905ca254445d82a10faa0cd40318e291a5a14ac63988ed0bde016c3df869511be1c84218832b0776352212cc60504ce09f406a80b90faa18b412c45d783aa24040e08e91121214fc1cd85d70aa634822ebc1c103aa240474889090736157e2cc890509c215e42a9849f11760a843ea823f1b150e6e0ea8901039a074c0e0839a880b1f1414282ee87370e6c48383f1849237621cdce911212020429f86090b2a0e6c160865d0f121e3439d869309ee172418083951ba623421cdc2db0356091c03182050aa6240c3e282ef0d120a1445d42ab83de0a4a12cc2a1117508b60a2822d04b2241c15589090cee22ec14e855f0fa90aae14f88bb059e158c0f58ea084b3232412e81c104b2242414f82a311761f54202849f0bae24040e481d707e20b0435881ef12060aac4768b990bf209b470d42ab8a7a0e6c1558d488d63242415187d5053e22ec149810f004a137470d43f18c1219743c486eb17d209dc6cd83f1019210b41cd88df173e23b22ebc1c10bae10146c5468985de0fb41608bcd11d9175e0ee81ef0f8a240a24fc5950b3a1664481890503de18b424ec4e10a5910162028553120510160e084050f121cec6d2855d120110160fb8dc51bea0b045e688ed0557126447942598aca304c45d829d17121f52116c64b045a1ec4484422d8556070414f82a311761f541648bb104d208240da8dd9120e38e4481859d0a7a2e6447683ed1202096411643ed8a7a101212cc53d0b3a1e643cb81d103ae2264126825911f20e6c6ff8d4903320ec45b4439b885a10c446f8317058b350c1fc425991761e643cb87650ec20e6c6a38e051b8a37d4216848d0332329416288ed0d12127404c422d8382172c3b1873b0db2369448081d1045a22620a2c5d71202127c4848145120e14fc3048cf903ba07ac0f682451176240c16d829f09a616740d588a50a322a2c14087450e920964074873b0d621dec46f84f107da381267cc1fd1aba33e445d4d5d893e242415080630fa9051624f89090cfe35744528af905022e0416e88bb05421f54122814503f9357624f8909053e22ec0f581fd19f30b3c1498d5d05b532e62a98202979f0b040ee82948baf127c48486090cae2ea44838dc90bae157474984ff0a0a13442fc84d909b613746ca89030b7a229429e8cf9053e09d445d8cb9008a009405a8299052e07741608519179e3a8e3a4878c8baf17ac787449f8bae24042ad849f17e1175e75185d7120d3a8e5f989030cf60af43c68e2b1b890af62ce853909a618443a4851903ba0af22ebc67b0ac23a8c2eb45578cfe155c2e74dc98b321674482890309b6372275bc1d515f13aa605b816697d314f44818be90ece0c5c468848711bd3a8e322835f040d) (ReplayFast.packedGroup 6 0x1a4527414382420a0c02f8c430286321c1de8d5f1e8e324a0a1c11300be310c04881210506050c3a28969191232141dc86a519261a54123824311e231f428ec93718fd050e089805f0286054c0ce8c8b1886024409082830a3a324c1dc8c890b4607cc63e451d8a0e090c2948c7f18fa1ed46bb419d8122025c1d783ad07620ecc6438c89191e324c3a2851d1901050e02f8c430122044c09082830286322c1d783ad0766321c6448c93067e1d1464285070a521a940ce8c7c8287044c1a28c8707761304647405f8286017a2d1c1dd0226014c5da8c870e8a0cf42dd862d068e36e4642852d0b463bfa5dac1210506357a2ddc2830242044c5da8c8f0e8a0d140a984c50b76129a5dac091077e0eec6498c870e8a0d242838529067a310c63e8c850d4a06760b781e280bf04fc02f8c8b033a2ed4641405f82260ebc1d683b3190e322464982f50e8a2d54316852900be367a0cec19d02a5357e04883bd1926090c63f81b10f6a077a0cecc79021e048414180970692321c1de8c93048e090c63e8c7f190206c40ce823102da059c63b45a385060a3c63e85a302a62d546458bb58492324c1de8f3696ab0ecc38bc2491925168e0908091027e310c01780570d2a23c449b8f34835b0d64642834d06be321c64582e7075e0d8c6488f4b0e31015664681430b4500560d68c7d025e005438b851f021606541228c82802b06b463e812f16aa310c05280550d2a067c084810b002a025c1944b55825e2d541d780ad065200445da8c7903f20cbc6484b5599162d54659c3bd1773091c6494b5594860d5464241ad825e0a240d68c2d1abe1b3c369851f0aa23cbc08447f199660d6c1738c848a83100c3f8854118e91fc620484ee8a8304fc3b2811d18ee0a0c1248243048e0d846408c8318fe31f464580ad03621fc2277c36319190cae17383af0e3213bc64085c71e920caa284c0a700b10cae2a0832a865f142400880170e323d0c7a483af065e100c2048c75027e1d941248c77048e3204641819118fa02b435d471999260bac64045099e9a324c2848bb90b821c6437bc6f716a93d361d78f4b9e860cac7a4c50d1e8f091c63e4f438e3236dc7a14f45815a171c1e54f438486091c63f8c7d036214340f04e65991a0d6464245419cca1502614c06918513cee1b08c910b8614541de835f191a18dc2a1874b0e4223c479d4f4186c2322a79fcf3d0dc21c5279ec515077a2f0c0158f3b8656005c61f4547815a2e221ccc3990a8d1ad604786b49e6f0d2464346b59e6e170c28586b503c13ce62858f3900d23cd279cc6bb1e6f06c479ac24118fd3cce28585210d452d1e63c818b0833092464140a39916141c2908b7716ea1a8c1d783b30762321c6498c8f0a3a31e41248c830146106463a45218002003c5a34419866a0cdc290850708320a0c0f188f10d2a016c02c8121004e04640608aac99771aac63a451d8a3a32442948c7d0a0e090c2dd85b718fe01a40d887bd0d761b4c3948337094e12ac2628c8b0b8e0eb41e68c89070e389a5b1c08f032a31d420e8765024204fc02d8c428833047c20c80bf05f11be663a812d0df11cb663b81851bf90dfe32b84a685d71c541d786e10dba1b9c5e1871d0e522ee45b1872d05ca0bac2b3838706fe3222382cc810b8a02b465d8c9112d61c6434d8705177132ee0568b8918fa17140fb8c7b005a1a5c02c4cb383f207ec63e876918f5318e0d8834f187e321a60ac51505ce0ef41984ba3887e110455741498292318c0958cba829304ec60a4147828e052220fcc0d10390e5e20f85fc8723337c5d14389871232cc1c88c8a87130e5c1c48c888ebf029c3af855e9ac30ebc6b046cd87661b322afc3890abd1b3605383cb0d9a015a798c6fb184e3cbe00a83289e5b1f6447180cf11513c9e0d482da9e3f018c7804f178626376a618c31318612f5e2508bd68f770c5c3dd8b9c9e2b0c5c15f4f0f88ae2eaa785c0ad0a213c0e0fa836a9e0307bc1024df98b1e37e2628c3590a092eee5dd8c509dff17e414a4e9d8aca18fa6edc58d09f92c1e74e8c009193121424088e0916f191c45b48c79192290424288c6919311fc23c88c891ff23fc2428b06960312b425c8d72920b376c482847f16013bf614f8a2a9df712043fe477781a21dda77ccabf13a214f44e94eef869610aa76ec29f134102c6058890a8e230e8c3884ed7956211044224ed5887610fc4374ecd91ce033c4574ecb887610fc4394ebd957a14ec5614ea18346054a748c1eb04092c8621f88528cab195459088768dc702b43714e4584ba0ade10682b68a271edc2898bda9c7302e40124e2d8c060a646e08c07023138a616082b09c43121c4204df3866e154c7144dd383de372652982949b47163c27f4d8b863a0fe26aec67505a20b7265ec18f030e064c65e4d2d809601340288c569a4314fc486440f8c26103c32f4cf987b6184c1088493085e103a01ac035010932965ee8443193301141fc4c738586097c1584c418b3215b2618c58d0a09304e1e983a497f30b6c26282dd0cea12925f4c5811da92f262f68bc88d6314343584b998c56219419c802497130ef46d14b7383de07fa09ac127026a04e462d4b69817203ca484c29f100523b63728da691bf0a3c16d479980d2019c64c46e38dc61c52288c1af044a14423cbc29f0f951c3e2b480708d43)) (q (ReplayFast.packedGroup 6 0x2a65b5800503bd023e00a8c7500422ddc5ba80a9190602ac0478097032e06240c78c8f18f231dc00180c3018a310c1228c7d020a0cec05e82f91916324c1a380991921041600a8c75015e100c208812d021102f6640802116ee2dd419d850705f2078c64986d30b8a1ca438483cb0b5612ac1bf40ab802a31d405781050032083a054c01518ea02bc01081950b4e0414201833b0a0e0064621812d024a0cfc1a2834b18f232146458c91033a00bc05380a9190231f42e385290d7a17440f787a881531484203401980060d340558c788003147c0008e78802f006400ac0af00422ddc5ba80bd017e030463b80670326005464982490486091c6408c8318fe31f405282ad009e02a400b8c870d6a323c1cb8c8902c60edc35f4017802a324c1238c7d0492320c1218c7f14aa0054649824718fa013c05e8c770492320c1218c7f055a06c464080a50326019c01086cb00561a345278215076a159c00b40a9802a324c1238c7d048631fc64080a50492320c05e8c77018202fc5bb8b750a0e0be43598c86802b00546404017870a322200ac01518fa005c621804b017a31dc1228c83047e31fc15680a50326019c0f683b906ea1b9405285110216094200bc01518fa091400182da802b02940c980bd18ee019c09f8c8f077e005c62180a9190e055c285801482af02946148c7f0482328c64140a99e7e3cec64540178326013c05e8c7700ce293c5e183751b6e02a46438515187e101c00b800505060cc436a81568153064c05e8c7700ce1af4799802f0152324209fc51b076604fc1de83b9191632346438507067a0d241a38c85188632442e18b6d0dee1a6a28dc04f014a064c05e8c7700ce030405f802106ea1b946db851b19061a8c621800318f2369c2e185c51e823242351c193017a31dc03380210d46321c28a8ca28d47107419d85070d45146e05282411e7231fc64881b118c630fc621851b190d064e05e8c77018202fc010808f012e064c0c38191191e31e46418249000609146498c4318fa146c5c48c868a372ddc5ba8099083a324428d833a8d67064401081b1055a30a43de83b50d96322434683850ace08521cbc33b0d660e5a35ac41d0675079651781e4877302fc05e83bf077a0ee46478c87191235a43a2452786ea1adc49d425184a23242291c5230a4d1ace2b98384879b12cc1d880a707991a1e62184b3014e016c1d880a70d3a0f3639483cc8cb30ecc5274541897a029c09b8c8700a20ebc6b085c51926090c1248c7f190601a40c585bb0d821cba1e6c543078d04de64284bd079a0d3c2a08c43192600bc09b85c50d990f3625e80a71922171c1e68543870e2a3a2a0c4bd0336029c1a783411886321409b86a50d321a1c5a381a08977029c1e08c8907120eb41e3432f984e0ca2195c6a5190902ae0948c8c81530d0464240a7814e02ac19540a581520294195cc790006310a154c51f0d32016a128c1f718f5083e0958c42835b0ec435e419f825631d209fc3bd0766167c643410b8b86095a056c33d19090266120824518fe31f46408069036236fc05286b50d7500561a78c90801b000c63c8189024e0ebc0558287015a00345e586c3002900360018c7903120144082800d013102b60018c790156049c0c48687002b12ec0d040038a8232440568003190e07d463d832b191600540854019850e31d200ac0ad03ea31ec1978c850066000c64382e7033e1504648832b191601441228c83002a31d409f81170fde04740578c770806019c5fc8c8f1cf61c4c11f8019035e31fa00ac2870029067e0f580ac82170d7c64640158812005464040039902150464880ad0006091c64985c3015a07d463d8245190608fc0f58c7f0fde08940d78c7704a21b5c1074003815a09146418541192231d40018c8f035a323408582870551042e0568247192632040d68c8d048a320c37a86e10de6067c3808195050e04bc16387150216195c6458403098a129a001c0ad048a320c63a81950a86324c32c80030de60a1c38082c6800702b41228c830a823244640828700063234154c12f0551150e12380ad815a06b464640ad8a8602b4118c24318fd02b663e8541192202b4643850d0a860cbc642824919061acc36287bd18ea1b4c2a88a35080604743b28283046231da362c28b126e1b4c2a88409146902b63628543048631fc2a18c7d0a8232441248c83190202b42e3828504ae359c49b432f86b232342a08c9106aa0d0c645832f190d150e2a08c9118fa324c28586cf0e32323431b85430e9623c46dc47198a8232441af834d19161c6464346cf8a8232442e18c808d8b0d2464546b3836215046488121027e31d414481df0d9e1b141544541869e321c3598c8303f231f43f88c9303f631ec1b0835b050a30b46458c850da60ebc17385510a820ca2359c7f10e2d0cae195832f1cc9167e1a28c8a800706541a68c43014a1a2c0958c7d00061adc37282c704ae08fc63f80690d66167c5dc4e01869a32326dfc50b0e2d36e63de81e318fe043614282411905004e11f8c7f00d232041238c93009a02b41d985c50d5a1c242d586570cb212a4647400b832a0134145810d149e002c015801303c90436006800f0219367e1228f3f18f90a3e0c4818b18ea0a3c6414d77817e36fa6afc11718e92ed620e8c8e8f6b1c943918bcb1c0116ee0c586c88b47) (ReplayFast.packedGroup 6 0x165c64883470f0e321a016c02d044a0bca028cc850d2e2db2027c3c107121d7c17485090b2e1a54385837680232ed463a400d804a0bb417a8c850abe3222001cc81001a322c1a48c8700060b6c0068c8b048a31f479d8716801b000c63c804f18ea06240938011001a321a008c0111922171c052800318f201440d0896b0d8d01460018c79097a3802006c04f18ea004464882eb001a1064649404f800631e40278c7d002232442e3800100aa018c08b828f1b4e02ac3738c870e520ebc7a2404f802232442e3800318f200040278c7500aa0144643806b0dce1ca47a2868f191e107408f805f023101ae052825680a30ebc2868f450e4a2f0c0158a32809f02940088c91000631e40c4804f190e0ebc358404f80a23804035800318f206240088c910b8e02941a1804f075a322409b88ed0e4d013e027842880d7000c63c8189009e02940088c9100d602540078c8905ea0d3464681291e8a1c943da802b0806258c0f04051800631e40c48011192212ac25b84bd191e323402880950942100c2088c3b190d01460018c79097a32340c4804f002232442e380a5069a095c64387790db90046057805118ea0d84645800318f2029c27783af031204a420480a900223cc2054c1290151014600183611916014463c81870e59014602880af869e321a055cc79014e0f040008119082a10746468c8f099604e41d887930f221a1202ac00318f2000425b84bd00aa323a028c363000631e41d78051014e323425e813903f2068463e86c30d823cf436480ab192502a60c48409065d028e051804b190202a419d841d18ea04b40848029014e091411f8247190631fc649819500d21962054c2ed190a00bc17a8c890ebe17145dc40a3867e10446428745069600bc6448c911902171c3af4091814a0004014802b00b602a4090812d0506045a047cf45020901d61e080a50145014e642802f078210b402981630ebe32241b7869d0e5210b40528745068232141e68c8f083a31d400c8c8302c61aac04b8156803331d40ca86f8802f3204648835d191a02941248243048e320c63f8c7d050a24dc478869506c2310c09d805a802b32ec621400b88061c1a000cb7716ea00840008c87003231dc06180c500160ef41dd83b5075e324c6478c8919160e141be85730bfa198c1e784a48017005c0478c7d0002321c00a8c75012201d464985150016320c1208c8118fe367c3de8c8b0da615445e88c151912353c6424075802e023c63e801518ea02bc1248243190631fc0ca828b0e3d005e00b8c8f0002321c00a8c75080610246468075014e130464540758002321c00a8c7508123234201808f18fa005c64780bd0312065463c8c83000601d46218b89192502f600a8c75011e31f41448403011e31f400b8c8f0002321c01080bd00d201ac63f8c8904860e1464984a90aea145429a82b4817b023c63e801518ea0134527802b017a324c121851c817b0004643851503c5023e00b8c8f047e31fc0348c81014a005463a804d048a320c0ca86c90d820dd435b80af011e31e405e81950806128425484ab0cae068408182c6811f005463a8017191e0004643808f0806102464684c30941023e0018c431902029400a8c75048a320c0ca823f18fe01a41238c93002e323c0008c87015e1bec09684c30e0a322c6a88627094101d63328bd2802f01d463e82450122320c0008c87015e005463a801713d22f2c03a8c7d032e01342d1823f18fd01d6640801518ea065c0008c87081602bc05280751886000c63c808f192602ac05ec1270df502ae0348230811f029400a8c75032e0004643840b0a2a30ca03ac0a5002a31d40cb868a80333204052808f192602ac63e801502aa031c63a8001190e00841248243190631fc145801907760ed41d78c8f1912322c1c285b9095212941f48074811f02ac63e801518ea063c0008c870a2a0ef464080a5017a0a2c0478c82817b000464383bd002a31d40c78067009a1ab42a883751b6e02ac63e851503c902ae04880ab002a31d411f824518fe320c1438018815700046598c86812302946404019802a31d4033818f009a149a000c001003207b463e408f8482320463f80a51851006600a8c750512023a000c01518ea02bc010833b0806006464583450692310c0968001012e0244083879d01550006640801919160d2462183471922005463a80a50002065464182490132324a00cc0210676005463a83c1014e02f464784110032310c0968125012e06546418c81027e0d0464286a50d3a1ca40b183c9070e2a3c1c441638b8a1c5a0abc02f014e1d7c1e48543191104fe6218c8d014e324402d85c70d3a1ca425c83ca824b008419d80bd191e104400a8019188604b4053840318ea02bc15481068033008419d80bd191e10446468403002a31d405780030686006463c8c85031212f408386b90e52320409b84ba817b029c1e0802106760fa4201801518ea0134057848d032e0ec40008c4300060d3c1a6801918f23244646842509961bec3da868f096a188415a853d0f710006010833b0806005463a80af017a041c00086fa817b00540cf408f802a023c28f8699017a310c6408109025a0cfc5b68c848213029402d410586823242055c345067a02aa05ec08f0d721ca4001834906860d3463c8c8b190a323425e84bb0a823202055c12d0655))))) (q (q (q (ReplayFast.packedGroup 6 0x1e820f8c36f12d20db20f2c3d91ba201520f0c0e706320ff20efc1931d9d077626c8c11048e14aa0d9c6210c8506c60f881be835b15943aa40ab8aba02aa0d0c30907f1067e27a8638833b16445c341938d02064a0ccc55d185d065e0e881958aba30c20c9c5ad115611fc4de41918b1e38c20c5c2451c7d06262798bdf0271061e0c38b530b422d620c3c5990b3a2d3a0b9cb5716be165c5ae415d96b617840ae416f8c56109a0b1c3bd0a2a1daa0abca9f087e21720a4c4d31bea3a8c61541438af6090c2bb4141884e02d4570413f83ba07fa09cc25d04ed04de12281fc826b00d40a5413389563c12098c1a301c22e82039c0e102a500c601883050d4201ca096c1c30e761bac2ed84f2825319d416e41259e5a049406680d11001049642280cb134504363408c0a8217166416a4109841a3bb2083c0bb1c1904160f582cf179904062b686fd0561020e01e8082819f114c3ad40c78f3e2d0a061c0230442090c62f40bd87861722057c45317cd02b632487ae8157386c749873117ea1eca054c5010bf209fa053c31f07fd029626c85491e35028e36c8af881330cdc04bc1ef1b79025619b8c108123024406680cf1159024647280cb134901ae626806b087e1104549408f9daa3b5a001c003194e32741128ca080d731340358aea80eb0f3c1d5406b989a10f454e4069891e2bea02fcad909262bfa02dcb0315ba2c8a02cc05910ea212c217885a80b3016422a884080b310ec41e4057905220bc21d883880ab17b42fd829680a7223c15189e280a304d40a4404f84ba070c722820d1b3a05cc13b404b86221002017c5ed171d00b61068c728053121c4c7401995aa052a00bc5830b2205da00ace811ce9004e32980810751004605b8ed0801f1e7c32d400d8bf217ac14a400b8b1e07446e54007826204bc09d8132800b0d645f14003800634241148cf0800708ac1138cec8003003c0068c8b001631f464080031886000463a8195190609041248c7f19261714002802d0da100160058c7d001e000463a81951906090463f80150d2a23c473f4001802200346458013000e321c0058c7d0006310c000811f02320a0c09080150d2a23c449b81df03c631fc00285070e8a25a46448c850486013c64940158006310c0848c808023001c64383370022320c007800d1916004c0038c870006310c640800b18fa029400a8c75032e323c2088249191a04b4649809900b632441a08052802b00346458013000e321c0058c7d190202940018c43082a10746468c8f027612cc343809119121c941e3808f071900460078007190e06540cc8010801f003464580131902002c63e80031886029400c8c7f002e321401780150d7a1a5400788f1021a077a00bc01918fe004c640800b18fa000c62180a50096005c5278243192600a428385208053001c643800b18fa0d0415a850b192100660098c810006310c052804b00d2293c00bc003188632040058c7d001a322c0148015190a001c643833f012100560178508801b004c0038c871902000c62180a50096005c1218c7f00d2003452780290029003600b8007190e0924641824318fe002c63e81990322062c0068c8f18ee31e449b816f16c5005e6498007190e32040058c7d0006310c0528347068a024464886e10215004e0038c871902002c63e8003188602940098017003204b4641824118fe0154645805119260cf4642802f00ae0d1c34a8c9111e2142c3de40559902002c63e80a50006310c009801700322d5464140519902002c63e80a50006310c00980170032106200bc007190e005c64783b10b3d005e0038c870822167c0018c43012e001c6438c81001631f41d68c8900ea1d12009c007190e000c6218c81001631f40008013022e0464141841d191e0ec41df8c8b1926090c63f893711e21a5400acb6d0159004e0038c870006310c640800b18fa029400081210286047c20e8c8f077e324c02d824904861a546418af718fd001e0008013012e005400384030232050c08f4013801631f40098c8b002e32040018c43014a1692016c283000204840808d5e804f050408c40178a2a143400b8c92800f004c6458c81001631f40018c43014a2e2464980170486143463f87bd0da623c42a88695065a001c5b540159902002c63e80030029004e640800b18fa000c6218547192608c40058c7d0006310c6408547192610640058c7d036201a41d7800318863204052804b0002004c3648a4f0d4e1a54015840300b6077c090828b023231d2009c3af0006310c640800b18fa0294000819518ea00340ef86d311e21a545b5805b000e048408c840316990036005828518f9002e1238c931902002c64585c5076608fc63f8069048a320c0528003188600040168c7b03660144643800d191e028c283833703e6047c63a8195002500360018c43009600040cc81ad0d92009c391800c80a3000c3828c428017320411f8c7f00d209146418247192602940018c4300a2170c648834706a6321c64283bd05ce00bc02c86bd0d2a06640c58721191e31e4005832880a3091c649823f18fe09146418055014a01442878069014a000c621804b0e3a1b242dd85a9033231e432b8d51191d01461238c930006310c05283bd190e0cf402840558006310c05285670ad232241cc8c85005e016434a869b0e421b9412b85c30b36) (q (ReplayFast.packedGroup 6 0xaf615e8ac308f62c52157c53b0a7e0982128c62d056214fc0f7840f04a216ac4d84251881e157c158853f0c5a07bc4a88541100610e412880530a6e16b430189bf055e278c32382d10a862f242ec45ad8c5a07bc4a8854109122692207c2a3081d150e4a881ef0c5a0b442a18bc9163e095a207c55f056214fc12883df88fe219a157c3df0c5a103c24c85f9055d09460f7862d00a60ac429f825115ce22b42d5c9510a8109462af82b10a7e014c573823385461f72029c2b10a7e14ec0298b33090a0ac429d853f00a62ccc4898251157e0af41194251856214ec29f805304a20986151888284a30ac429d853f00a62ccc12884851225094629d853f0aee08ce2408ac280a70ac429f855f0c5a07bc4a88233090a014a119c541081903fe151884880a718b4158853f03de25442af80530a8203fc3ee82a3115903fe31681ef12a2150429f85750a6e103407f860304c205842d48e2d05320a542fb82510eca05fc1ff818305b20c44020823316e516a62fd8cdf06321d5a206c9cb054621ca07fc62d0a7e14dc2d489a513620f6c24982af0bf2003414c82c101fe33e2157c6090c5a2c4c29683270b2a10341578c1e8b5314fc15185a589022122130c1ef0c5a14dc04b852d0bee09441fd833f07fd014e2af82b10a7e014c6ae891c80a70ac429f82611aba014a2bac57515d210e44394575888210d442c454383de14dc2a1820286eb19241ba452781ba149a219c44b00c606a433b42b18aea169443d8433121e0ac42448abd0546274c57c80a31b0603740e38d430a4e169e1848b9c8b4b167c15845a381ba00922bac53d0aea10cc486847f1611167e1678f268aeb10cc2af81ef0c5a25442a085750b3e11fc4dc459f8546166e23f88608b170a8c421457b887210c44214575914e0a8c3eb440f89320f7c14a8299058203fc2074567891211ec47a453584da33aa1f8c3f110f510ce57382b1856214d4595853d164e09844e2855f140d0ac62b385750a6a360c077857a84c318b46c282610a6e360c2198af903de279c14c82b1023115d62b389d30aea159c29a85770af7120455e457780c6038c22f8ea08aeb0a8c43d45678a6a159c29e8d8315f2279c077895109022aea2b9c5370adb07bc29480998132092400645678ace15b22b8c853054626ba2b6ceaf0546387a2b3c5350a7a18cc2af848309022a147958aba8abf14dc78f455181b601aa2a3c483090229722a1c95103de18b40308cdf05ae0a5229ac53503de18b429b854312a2150445382a31e3e1f5a2a1c48508fe2bf22a0c2611b06378429345358a6a14f4593853d090a243229ac90f090a2caa145c28b1bad14a60f78e708a4f3b6457c452191921224480451f84c62a2c0e9875d175e02dc07a451d9e16172228dc5af0f4114560d58b808887110c066439781de0e5c1fd4511841a042a287c20d0ae10b5639c874305a9132e26582928a1b14fc19d450b82d6060a284c591172913d62c887b085670b04159423b8b2201fc11d44f385a23162278c30d07f113be0758d5889d302d408c44cb9aee0462261c583172d13062c48b86897b01fc2c8823c897703bc6ef83fe896f0a1c1428cc0896b165c2e4430389a614e4278404f8e721d0404686db0de2013a169c2d3025107863df85fb096a078209acbb7026907860f0849f06120c0a25ac2650f7d12ce2c6831d187903160628f068943156418b845d1da618f222ac5ed08ba2e3a21ec9c1129610c44a044338042360c4f38af8885f17042e38d1c878f26d41e389b687670ecc3714429824e195220ecd290b8a345217cc60d05f110662c58782882b115c200406b9a860ffa02cc06b00b10ff607383fc87cf3314666856919910c0e6a18302819f033c1f38e0880eb164403a441187aa2b5a204c55b0c7d101e241848b01610fc615189d287d30a8c55f43cd839a0a021e5c43716710f26218893c86770cec46a848514fd026e04d8b88878f273c24c89ac877f3a6459743bd9c0a2dfc77643bb806e38e2091c12319ad0ede1db8e3681a325844b6896f05de259a048c0910fba034440143b9890e23521dbc489090e235a1dac4890fbd0ec61d883b5103a10c440743b5886610fc50643b1901a27d421c8a02875f34e42e18d16875b2d5c5af853916950e66569843d1685061e49a8929053a1fca0b9c18702e50e5e2fd83e307ca3b645c5439180fe1644534438d87ca03ca196c3e506590e266c585f717350dfe22f804a86ef13a40df437599be00942748c068697337c1a5436d838a073c012434b8c5e36bc1c840cd87c20fe2065c34b1d9a033406589a68697212c3ef80d110090d1615188768677120c24589068673120445243318bf209b4717432f887e296a196c07d01e5047e11f8234817f02fc08f432b8bf217bc11f82430a590ca61ef849908190c1630d81de85f3183c3048a0e85e71e7c59242ed8c122c1a073c0d701ce00920a4c5390291033e31580ce85d7184c72d42e98b0e2ea20f0c45f03c10b9e1d78a42858f162460942b589b62fa2158c62b0671076631981d8855b19e46e7408382fa020a154c58114ad01960328798851f0f84652428b84da370213fcee11bdd02861de80a083b318240ec4257808635fa128c0ed01b624fa118c58d079e3c4a115c0e308be2eaa114c553071508561618dfe841f0fc472341f3845a) (ReplayFast.packedGroup 6 0x1a8c474848711b11a8e244848b14cd132626489f9090a22d2350c489090e234a037c06f10151a6e459848311751a6602986990d3639a4029869d853e1a6234dc489090e0a7c44f46998d3227ac24588b48d33122424388b2812b18ac04a452191921484557450f84be143a34bc47d09062bfa34ac2a3102d00fe01f82368d1f0a7c4fe468d85422002345c68b11aa11f447d468b891611fc53946878cc619b614f86608cc725f432cc2a3103504d622480e30346061409a817e8c4f2c442478af08c43122c23f89ec8b7723d423e88d28a0b11fc53643b989120ee2264c4891cad0e0e0998e6f1be1049605c80f480a7357402940a38146393c4504091863a376a029c0530122049418b80a9029a0e0c29e8193138e120c242899306e622a20c9c31708ae064a1c1c53700a6024418b80a90bc204941c188ad06e6064c4ca84570906272a1c1c383091626521c1c58d0f7612144e540a983aa02a2092c2a30249064e29b84df07060fe2092c125032614f404880530a6e0c5c0a6819909921f641b98833090621bc7878457173a036c26f83e309f9132629e84c9091620ca264c53d0a6e16343dd848510dd064e029853703260aa418b809083270a8c0c944b388ae2e7426f838387c60bee1f284fc8327014c04885e10a6e064c092819905f61f741b9883709062b9c43943738a6e0cc62c684b301b602aa17dc199091620dc441888f066212144394199862e018c22f8c0507c635c2092c0911e2a014a048c09100a6049429e81991d6e05344d1419980a63adc092853d0122064c24089c700a614dc34081691c79049604885e100a604940298eb700a61784048853705f618040cc858d1bb617c46a9867885f70c4c0ccc487132902461518090821f163c0cc409185f6024429e8193108a014c087831314be120c2cf8ab0821f14f4422853d00a6167c55885bb059e043a17dc09103260bec29e859f08f6218a17dc091032614f4240847b15fd043e29b858d1bb602ac0878c02829b204429b862d03de09246e440918546014c29b8091055216042f0814d109202ac1898063021e298c31f846502a2069414cc48b11c9053614c809100a614dc15485810bc202ac1898487091220dc46a806308ca06940a6429980a614dc04882a90bc20c4c31f4091854617840c9809105320bec2cf884885f7178417d859f111d0bee17d85e100a614dc19884870b3e20da198cc3104620c4c1e783710e8a376c1b4806303ea221c00682c109910bee2f0859f11050a662f082990e9e2ad214cc5e10532120443942998bc218fc02985370b1a0c4c74983310156376c08785eb03d60a62130c7450749064e02988110492014c29b862d1ba502462f080530a0a18842de81050cb2024417d853d0706189c21f844b04c23adc0c989dd132626ec2cc8373070234ca313c0530a0a024417d853d1d6e268a1c1ceb710010bee02985e10122196431081050a0a16f475b819313b226944f188031bca10fc22582610c4e19b4699848d1c4e0e0c17d8bfa824b3adc4d240918546014c2f085050c42024429e8659020a16f444288810b32112c31b827315ce03dc0928cb684c314dc1a8409180a617843108659020a14142de82610c6e09cc1518849111e221c2d0844b15ce03dc0488cb68cb3014c2f085050cb2075433186790a7a1a164e38481134519e64d284811395198e02981050a0a198c29e82a30ccb2114240886e8cc7178408282a30b4b1694439465980a6141429b8c310cb214f432dc5bb14f6121c55846598bc2014c29b8c310c7f18fc55a848314c518fe2408f188c7b3b2c55a84411091189e4ca81df06e626fa310c53709b616046c882a90c363a4c02381428a0b14dc26c852889fb075c0e480248647350c191435186260f3c11882a9151a0d9219ec1a902a5077678881dd06a20cf219fc0bb15bd0cf661286531e220cfc26741dd984a194c78884cf067a077226fc5010bee0fe2054c5370a0202a426e84df06710cfe19f81dc8647039c677425180360c8c28285371846180427e85f70be217ac128461b8c02192426d8bea8bc30b3c6ec414d81a6053211ccab9086a2a7a01fc03f0471141629b850509fe0c8c39840a199c634ac6978d031a32342c69e8cbd0141176e29b820e8af715ec5908a948b8311e45b045bb8902120c52f45b989d62faa2d7c86d0876210a2d6c30917c5169e24287d88b471d9414945739ada157e551847f11c113366b684cc8a8727741518884810b006c042454181de2962029c2cf1bb2014a1dfc3bf15f9149e2438aae827b04f4149443988be053a1e3c65505460f1a219c2490ba10ff622f85370a5a14bc2fb84e509c60cf41fe440f9332120c4e7436f8c06350c556403786320dbc01b840086430c8455743e9970a307a19cc0f10b450af615883fb07f20c3407342b187c6350c073831f08010abe23d84811481095e64c83fa84a3095c1ff415782ae1fdc21c899a82af10c421f87f8819b055c21884391099028e244833880a70ac429d853f00a6028c128844b0866220c1578ac317ba0334184852707d10abe29f853b15ce122448942518c66028c02982b10a7e14ec5998251158629342418a8684a30ac429d853f0146120459940a38ae6014e158853f0a76014c128859f055e2afc57c80a31b06071c15e891309122b0c6a185a70a4d))) (q (q (ReplayFast.packedGroup 6 0x14fc1508111908612243eb408981ce052c29e853f157602242408b268113039c2ab848915ce0222039c1a500e5039e0c9811101ce1d9c2ddc29f1cc1039e0738111829614f40c9844f022216ec11586c28b77052c29e8193089e0a7c34244dd88be03a45d54193889e14120a5c557032613740a585bb022215dc02986598cb228922ddc55700a6052c26e8a250b761ae432cc4811401052e2dd81930aee155c26e86590cc216ec26e81930aae014c33180e58f82038403181a301ca02fc0a546638d721b442408ebc8cc3064c2dd844f045613742ab8659853e19e231bc481134916ee26e819300020784128449f893e007c46e450595ce000226ecb83032511de23283cf0db508765648ad1128a00b451e41938aae014c10e81930cc508762ab866d0327064c35c821c872f115c1cb421d8aae11dc10e84dd00a6155c2d282a10902289226ecae7032511de227855700a611dc484881a88ef155c02982a1054625f2227c5370827075454583df8bf209941338bf51e4502a618b80a882830f8422281408327155c02981930aae014c1ef847f14310f7e2ab838b85420f7a0a0c62b066e0504355827c867b07343e1832b046d087679286ca83271f7415088c2815f0004073805304a2119403180ff00c6119429b8a170c560cdc1c580af0eda3bac49f844f1c060114262841281ff06a438d40e789b214dc1198f231b2a0c2c6ab40e58a6e0e2c05783d680df074c0724001800201bc02980e701fe14f476040ff8002155c029821c81cf00042ab806f02223be40c980e70a6e1ba418d80fe80df044403780010ece064c1dc40ff88ca018c19e406f80020444073805301fe14fc4bc806f1b6103fe00085570222039c029897d00de1982044c4dd0a7a3482037c46508ed002e2dd848b0a090006037800b0a7e14f4000811100a6064c77e406f801614fc29b80010222115c073803700a601bc75584570c063c3c26c8d93005e2da2005c29f00a6002c037c0010222115c07384768003014c000806f0a7a1a3c24488be80df155c0298e070aae014c2448db48017155c32c400181fe002c3b382330112014c31b8e9701ee0a8c3bb829f00de000231bc0630222119407f8233067b06a419e83fd01f508ce0eb80a481ff014c07f853f0c4a04442ab81790d4103fe0888557079208cc24480fe87930a640bcc681035205e21b4c3c9153610fc42c41118c6e039c128811106d23a12088c1110a7e014c36a463784a2044429e80e700a614dc3458637062e1a6436b468b8d1618de0298251022214fc07385370c6e0c4434c86248c6f18dc128811101ce0a8c29f8053053e287c29b89f1102a0f0c22f8063075e091c10246db86262e32248c4910876110440642cd8db60b344fc46db887610d44fa4369862e14dc52687670b1a1c341d5874506d2065c04e41118aae014c08846d1965614ec599469988be2e32345c0530ece0a7c34d44dd922614ec48742518aae233434c86c70ece1b42087c977087625ca073c0e70aae14dc087868b0b1a0f3c3b383131bb6137434c8251010229a236bc29f0d291a66363853d0d32120424489028d332ac424288e28d17043c34c868b0dae233c0c986d988f2234236bc47d0906064c479468b891611fc242819314d50ee61dc88a1090e227a1dcc4891ccd0a661dc8298886310ec21889ac821f014c087853f0d160f3c36ac6d3114e12144e246d3853e1b3e50f848511791a2e087853f1cfa014c14f89f1091622f2087c10f0aae014c1e781118d160444729468b82222892087c5570d15039e08780e700a62e0c18a80e700a6155c5c18686862b14fc31240e781ce043e08787111bf1039e02986d30a7e039c18a89c481cf014c36a86cf0da614fc29e8315164e039c50346d58da614fc74546d38aae1b4c4e58479137d1b4e2ab8053053e289423c8a18815f18ac05746cf8d9e1b4629f85208d9f155c3634315890a36ec4534111890a033e461829f115902be19b8537015e21941838315004a044406746c78d8e23942428ab48d8f1204244890687fb054c05a815081cf117c1bf8d8f01ae0f8c1b685ed01ce07a4607824307f906866a181a08a1b143474546a18d421b1c29f82998532298a350c3b90a7e1a82365c053140214fc4fd46c186220eaa35dcd43034203cc012830900d5068622f83fb08be06840734665866e2e622edc23f046d0b362188a08847308e421d82cc8b670d2477445578bb60de2190ce4106411246409843f13f10de61bc867f0aae0f4612482dc80bf017c2488de286f31aec33285b30a6e19fc1e883790d721b02332c6bb0eb216cc36587a70d9e0a84332853b1086120443646cf80a61ac2366c5470a4f149c53c46cb9e1a1aee29b86bb07aa10cc6ec46c79cd62382362c69b053e3a12360c0530c4a14ec36086c3853e1a32360c0530c4a14ec60682a312f51afe1d587451dc91af672a89a28b5f2e8c2d746bb8a6e2e040f98063035507ce1028247048a07ca35cc0ef097609f435bc3190612355a1bccca901c6068c1bc81848d6b0a7c359c989005300a44cf46b18d6227bc24389f88d4b03ac0e981c70d491ac6241848113d501ce03180728d5b041c0a046ab8bf6099c57046a7945210ec50240eb95160a040758d568b6714dc1f6c5b303da0fb464f46a59aae13bc13e469b8d36121424589ee8d47) (ReplayFast.packedGroup 6 0x6aa2c7c58f05120a14667458f96fa33f22b4c5691a7d039666b8d0505120392275cc6d1a0233846698b6f0f090a9614482a4861b081412282dc826f04dc16e40af8c0a03d413380bb09d6082c2fe40a782960fe41fd830d01ba029c46e4069815e34fc68d85c51a6d016e034805a8af706ac17144b3841a251a24cc48908f623f202dcae91682126402d406995ba01a402d4043951609f40218d5a893f157418b84b2882f1a5c537847914f51046241847d091623ca1cdc3f90736105c208426180c60f3c1304141893e122c0a045758aea122c23e88968aeb225423f89388adf22c423f89c28abf157c451847b1141157e244847f133914a639d875118023c84511451f8ace157a282c47f08fa234227dc90308fe2bfa130c6e906ce16442a9826089cb22ec23f8a1089c72c6c7584133826624ba26ece5d12e50f7e1ef8487090229f2264c6610cd615ba261cafd08fe240225dc91f0902248a24fc89f08fa228a218c431133610d44cf4477915a11fc4df4419890a1224420441388fe217a1fbc7f708761ff20c9c4bb061e064a1f7c1d10b1e08dc11f855d03fd0fb6495847b12590f7e530848315650f262f786ab0666355a1c5c621116611f445c43698db2233a053c5fb014d0cfe2ae8476867b15741ef432b86c216ca194c5530a510a363098328812b152404a426387ee0cfa10ec5630831072e32484c2817f19ec16e403b851a02fa002c03b00090576059815c837f154c5294193839603aa0a0c47f1319046e3448d07023504c62a58f10805b154c01640ff823e07f2039ca7118023b2474f402d805a073419e83cd151601cc329832b17de020c171402d805a152c209402d80de00b2044c0c5173901be2a683ec805b01bc01680891b0a07841e486c6811300b45c1802d03c201bc36380e1011200660318018811300b40f0806f02621b1a016c1bf00de00041698a37011203fc1b486390eea126c016851f15ce0872016c1410902122424f8ae7005903fe044806f03261b1c07f86a4843b05dc3634141843a2802044c08904c62ebc07780f0811305040a5806f05a628dc00080890c721dd424d84c907de03bc016847f071628621f7c14b04fa0a042fa8267172e0fbc76c44c9893e121435c802d9196245c461889b005a2472044c42d0aea02241fc449f92b62ce45128b41005a291a237c86708f221ca1f7ca1d0b250ebe7158dcc872f358c59e433991fe11e423f890a855f11e424288f484030804244847b117108064fb847f1169059e19c8ed90501029e1328339014e355a037c1bf00dd039668682a51a0901be072806f15ce1a940bb80ff02ce07a603180e10031059e01182210aa6000431983af022311a40668d0c81ff0cd42718110819b0e0c0668b71041a0aba066c0cd041a28e423c8a3a81ab39b42408aa8819b2a9c559406f81ca01bc131851f175e1d7406a816680df03942a980cd00de07a42718335022203fc232867081ff01bc0f4806306d603fc18388cc8223154c3158eea819b03941698553000218cc06684c903260be41d88111040217740e0828114a20184103411193f6122445e40cd81ca0b4c00086710d02064c06682a1072e04441f7842f8c1e18e43bd86930eea1d442ee84d51b9a16643d68c41058614721f7c84709121f6a066c60f000203343f4857b15320a8427d873b0936300401683ef1041064e225855303250ebe2a9842d032601621cbc84d09121f82100c8c1091227fa0f4cd57093d039635c81bf01ca052c0448b9c837f18b40f785aa81e33aa43ae40e5829607840a0855300020b4c17c8407037e0c441ff8d8f01e20374216893f0c721dd439d80e50bde355c19a8eea81cb000454581c1120a2f6c0728ea6837f1a6c15087cf090a20ba0a5c5fb07ca0f8c46e408986320c242a98d57018a13940e381e9011206fa062c31906120ce46a185d88173074410340af885e0eba054c64f0bfa02e406240898486080429740738b220cf2000c537011200042098504800300040a5853d00e6014c05489fd09022882054c053000201cc2378088800302a4044822b09ba0002054c0af00022b9c0a5853d00e6014c05780a9072d155e151880a8153022402980a900e611be3b386b0889f204c1518976815f113c04440a980e6052c29e8053015202bc1cbc69512f502be04480a9062e14dc78880010466072403580db09fa0cd426c8d4305fe0dcc1c040a981520226039814b0a7a14fc0298a2b072e02242378ae7015d0226039814b00a614fc2ab8a1f011211be1cb814b00a601cc29f859b01d20dfc509847d13e10e5e0a580530a7e1894029814b0a7e01cc2ab846f072e1b2c2448ae711790e5e029814b0a7e01cc2378397117a11fc5094193866e18ac432819288df014c0a5853f00e6155c50f80890a7e014c50f848313e20c4425d853f00a61b3a044c4810d9501ce039808908de166e2bb800088df01cc0f0808884a311bc4a440e5854203920d2c59905d5039e571848511dd039643684850fad022603980e7029614fc029862505421ae42cd87d680e701cc073814b0a7e02240728edc8033068c00c40e589022722044c50500e701cc04481a504a2155c02980e4834b01cc073814b0a7e0694330c66b155d069629f84810cd1064e3558a8b04fa074c35640738112064c2328073015d064e57380e70296)) (q (ReplayFast.packedGroup 6 0x21ba008c09d04f207340e386050022158c3d38b811bb2020c009804702da13bc077824100de129c124808b03e617441af8c1700b218c42ea80a7018e0de468d8d0d195a15a403840478a2a0042009c0111bb20b045c088230cfe1e9c2b1809d039a074c0ea81c7038218140838931035613bc06c80ef066602b412481f30ba20d7c57084230c0e1234023801280a310fc43b4047808e0cf435382a100ae120c43b40478cbe1e2439d805114ca011c2a340518cbe1e2439d8a650a4e011e1ef837917b5004e5418a6506f2056a008c011008e046c00980ef01b202740e681c709de05b4078827903aa181413984a3011e305c02c86310206058c18380c3024e09140b582370492002417b85d500a205f405080a79a3234bc6558d3d0e1e342a050c0c705420352028c4a30142014408880a6824f0b74093864d0ba9058e2a080128257139c0a14103982e18c402c84a305ca016c66a8c3505ee0bc469581030baa049c1228d0304920a240b18d3c824f08b416d817d0751040e6928d65025631bc0fd8360811f011c08d801301de02740e681c709de03c40ea81c108d2159433d8475061a0b742f685eb0c0e0d641a682c105fe09241b88a5918be040c04786a909920bbc2e0408f92ae023c5768a4b167a2ae4514895f07b6135428741038946016c3a78a2510e60f2c574810319b5023e177807395fe11ec55840478026011c04e81cd04f2071c27780d9022e062c19980ef00e61294211407382ee139c19981ed02ce185a023c01301de049c60b8015024e004c077809d03aa07340e384ef0666370c07881c1008e0004039863d011e1ce43a185d906e2185c1808660824f004c077812708a20052093c09d039a071c00984ef01de03c40ea8047024e17ac0dc41ed86b20d5c10241b9885a01ce0008bb30eea1cec19981b90c2e0c041838072837300045d987750ea20dc42ec4127813a071c0e98107002613bc1998dc70855011e302809d03a6071c08382790026036429286490bfa279c35c81cd008e09041248bbd14b1011e19982db1046011c0dc8422808f0ccc09381ed06b2011c2be820483db0bfc0b3c37b14b1049e1ab835d0c562962078c0130d722fcc302809d03a609e406c89e70aa60cd4078805908d2046c49f84a302ce00b419d80c7186a346469d81270b8617b469e85230492163c1d64167866a154c2db81ed0a5d049e19a82f11e0614c2078c1ed1731029e0fd8126802719c404e81c7029603740b3830907f2090c053845d0c6210b406e809d038e059c184814b04f207340e9860501e215ec32685fd05fa004c10a40a797e63aec04e80dd038e059c053834f066a052c18481d3127e0bfc0ea802d06f61432053c3350aa60c24053836187ae0d921a7cbf31d7610b406e809d03a60d3c01640118596004416d434f8af6194c1a7840b0482166c2ca8d9b06710d3e160840a867b0e6444842f3965a121448842a58c7a2232047c5af1b4a023a121c09d038e19c406e816706120afa11bc4a30caa335468582a51a0508d61d082fe83f317745bd888082b313845e24129922a11fc58b4111822204a429c8e150c4d04a602f8b19091e2bd2088c1110a720efa088c05f166d03ae0638d40813b02746ec8563048a07fa04ec2d30502027407581ff022212f409485da822318840ff40eb813a18141408a8b0bea17bc2fc826515f203ac1dd82e500c211d42fd836303f20d841ad834f0792046c08886b9097a04a411e823702fa090c02c84a302b20cf411a80c7818e11e4179433d9a56340c3b48cf2846b016c32a841d0542058c67f85c519f505662518cd91a7a10a467441298ca608d2088c3f914a10276492815903fe08fc04e86b9151617bc23a812901d6018419e82670bae09140888247045a166a0acc09d0d722a2c2f7847502522be419e8605050217d42fc826501d60eec2fd89250a6e154c1b0835b069e0bfc0ac80c314b10566251837100b211a452c862b06f60924334817302b23474687822519e904a654585ef15f2181414085f50bf2099407583bb00c217ec19983c906be0d641b182ff03fe08fc1228247045a18ac2bc8380813b2a2c2f78475050203ac030833d0bf602742bd8a510ca61adc1fc835f06c60eac0ff823f0252143475d4129800615d2093ccd701ca049c673411180b211a42de84a302520164088466b88f22c5a334cbb30eea1d442ecc4c9019a2de477143ad940612045134129800205cc1d6879f1a7903ae54585ef08ea2be414081fd048a08fc31082db045a04a411b86b901d617640be866908d2016464d838282b305cc0ac8d3c8cd317bc2fd833308550cee59f8481159d085619d8e8d09c63a244638215082d109677784248cc717bc2fd842b894a10aa2bec23f048e15f2330c4c9019a1aa47718599141518ae16d822d0d5e0eaa310c245081517664118d07022d15a669885691a1916ce23f8b0e88e711cc0a14227992a331c1138cca81c303847504011802235e21d9c85d10b2373442b418f825e319c6308c71031e0eca2d5c91908fe2c720acc15912dd08d611682e30106090411a440b83560b6a09dc09b0276102c0978c5318ae312c62a8c5d188a027c348440b98d2316c6388c6f18d6102c1448e32827731940978c4e813716ac09d812b19a2336404d8c968b5704ec0958cbe8b3714942bc44c7898e) (ReplayFast.packedGroup 6 0x81c57380350006051c0f4c63f150637fc32d41e182aa06343d58b9302ee1574103822d00c207840558c03016a368478341d58aba2fb20c6c1d5031a04c418b88cc831b05540c682d1058207543d5817f03d204ec0e3c42d038d06360f4818d027507a60ea88cc83c3140c1ad84fe81f703ec0a941d5808605520c6c55d040e08b4628409583de0252042c16b010a06320e9c1a717f90736325826905923b9c09b85eb180d04de13482c9176208fc09b41b184d606c2006c23f1b46090400641c794e229dc6ee8416831b069c0c641278bf2049a0cfcbff1812150a0afc1a30ced05561f781cd09c6067c3d581cd000e05fc14f81d3038e05dc14f81df0c1e18e43ba849b1c1e0a7c15087fd02be068c0aa8bfc83a7001c35a81cd95ce067a0b2c31b061605920afc92302be26120e5c943090225620e3cf1504563b0a0cfc1c7033e1a720e3c19f000e0ee20cfc19f000e1b120dcc4af0b91067e2ae831708ae137a0c7ce1d139d062e31984b11301014621d805082ff14dc6c8800082f718340cf41678b0e15543c1416385aa2f6a0afc25f056d05762208df682b310fc412402d805a23f423e88d6805b122c016414b8a6e0aa4000413d855e130a020c16b008104ee18b855d09bd04de2d182ba825f17b45f2412b85de2f3c3e241278c520b5c13d4125896a365c70b412389a6146208dc5c9078214a2088c7eb08fe1f22039c5c100e5040e3a78b0308f62ad207ac83b090e2132022c045007a0282078c4e1177a08fc29640e58aa61992070ce1102fd022e0688481079610dc045839681bb2b2c2598a3e81a303446f48dec81870a143e2407189ce030c03840d195a22b1c56640c585ea050a057c499155611fc47340a1879e160c1d5409d89021f4204dc6490f01016e23d884a800f0b4c0038b8300b5020611f820480b7001c0408d8500b5022e2ce8b308103001c04081e100c603843384089966210ec5604081800e078422981e90ce1016e0f086708027018c2b181f28023176c0fe4007802237642b1800707aa10ca008c0070d0218140098ba7079a360c140827d038e074c2fa85ef002203146ab8ae708ea020402d80890e060c1c1e783a706e21b7c16080dd02e616ac04e874d0f1a187c2a7865c811317e42f783350aa60f44295405b8026001c1408d8304fa2b9c2f78475038e031402d4013800e004c021c68104b100b623f8a748027001c57380070112071c06281d5002607ec3aa868105ba0b040fa81d301ea00840e6815f04f2010c0e0860504820924045802d06b20c941aa834303960e7429780dd01a205cc2d580af00d2026c09780d881370f9c66e85c7044d00b6003868101120b74171808b039a071c06281d503a603d4010815f03821814016809b070a028416e82c1074e03c2050c3cf0b26131a04dc02d000e1a0404482dd038e03140ea82c10382072c078402d800e1a04044801305ba09240e681c7048203140fd875503ea074c07a815f065614bc4d9809b005a0282057cacf0912246a050cbbf074e0eda04dc02102b1019624588388027004c0038089038e03140ea868105ba074c07a80b704f2073412082e3048a08142b285530492057c10580210086181407284c501420c941a0839d039603740b985ab09d6036469680650136063c5dd40a1800e1a0416e808905c6039425484c50026074c0e380c5048a08142a982c103aa028420d80af039607040ea8007038e0314078c5730532133417786a281cb004c003868105ba02240e981c7018a03d405b8279039a0914102815f0042010c07283cf06a60df41a38007038e031434082dd049204ec06c40e580262e940034013800e02240e380c503aa1a0416e81d3048a08142b28553089618c405781cb02f6001c04481c7018a036400381c700260316062814b1739022600386810c0a2a2c2fd85f50bde17e4132808915ce0494030813681bb004c06ccc47091211ec3e9409d94463b1c2b5405b839605ec6b5801385420802008c44b0791001e139809d039a00446c1827d0bde099c23a80070ac61e9c6ec851504821ae408b824903e609142e8835f0692198c02c801306f22992009c0e5024632d2003c01104fa17bc23a8267013a07346c181d31aae17e42fa85fb175e07543028103023603641608241094e049c1228249022203c435c846900b2001c1028013069201a419d805b000234ea009c16b02fe05ac783850b0ede0c1c11a400780b211a40e0853703f6001c00980dd0902212a06cc0111b06040c08d827d0bde11d4133809d039a074c6ab85f9175e071c088816d0d7211a402c812701b20bd409582210b7a129c12581f502d6001c32a8d231a1633540ae8ce2825708b40a140d988d208b406c82210b7a092c0fb81f503e20dac18383d681b304ac1bd80d8824f17e42f783350aa63baa088c01104fa17ec08883fb0ce10446008810304fa17bc23a85fb08d21adc1ff4103813a074c0088d8304fa355c1338333022e198a078c07101b305ac783406f88f221a2008c06f00220b3c06c81eb1b1103760ec86390ee6351c3ba873b00260ecc0fc821110fd017e0ad8dff00bd029e0fb813d05b502861b281fb06cd023e32480838b7a0022037c09d002201bc13c8043059e011a037c0dd0022090c037407186f62bca037c2cf0232011e0f58292802721d443988771bfe)))) (q (q (q (ReplayFast.packedGroup 6 0x4e0288f08802307b427680110a76000402f8f0d0456004a02fc1ed002214fc27681f515ce15dc33c853f053e1962008c1ed15ce004408d401983322f8a008c1ed034600440718449023a35f2008c17f026a017c0f681a31702021416d86530582051c02082371b52061421682cd00c6006400883fd02a2037c0e0836d038a379c061851306661af40ef842109c208a42468df3078216546b9418589ba01042178d9b02b637fc0ef8595030a121c241899e830b263c4c9849309c237cc4c54147826a051a0bfc1ed0cea021209ac05f03da068c17a82da80bf07b4573813504f6017c13c84830fea0a844b84159890e1fd209ac1ed15ce07b402f813500be1acc0a3c29f0d61017e0f68ae700bd04765db843880bf017c08dc27b08f2080414f8ef681c316640ac405f80be3cac0f6405f83da2b9c3d381ed00be068c08d82d3028e0b640c5868705fa066c252811d0806057407084e10b6e37ca0aecbff0ef61a4c3a487750e7618242698b7b184223e46ff859d0a32145c71a825505cd047617e818b17fe1df439a8633023a11a41e38d231a92346466a85c5050e12fc22741478b0635d416a82dc823707b402f81a30d0e0bf415b82d30316034e5ff83af0b321dd43bd86530d26046a02fc96500be0c04069818b05fa2ffc3ba873b09ee051c13a8142828f0c1c0a1c61d1521034e06982cb05b5034e0f6805f028e0bbc00c80d30a4a160c044839f0285051e5c0805f060225940a3818b056e0bf4176414785b607b402f817712ca0c0404483a302ba1aa45ff81470c121dd4583873b03be09d427b415d858218d416680630452022c0ae82451ced057618287890cba1aa20a3c6a917fe18243ba8b07060e077a044c185030201b6069816a80bf2e040f6806d12ca02240c5868700be0b6c17e82c11bfe0384270815c80bf017c16d40e18dae3ad202fc0890d0e07b4036858312ca062c32484ed0582038412081470192188c1718651048a09242bc85f70bd61384252817f03fe10940f0805e828f01c430482fd1b3618e46ff85950eea2f1418384e11d6902260f6801905b607b4177806d03da034c29282d480db2e040f6817712ca02240c2806d0396062c34382b70b32051c0accbff031e37320a3c633028e056414c820d045d072e0f6808900332e8400c408992ca02240c5868705fa18245ff87731a8e0adc3db8599031f0b04170408981920be44b282db058209140e5863500c62f840fe81c10116022439c8d470cba063c14f824281132dec5ed8088860b1cec5ed8ee28397018c5f081fd14622ecc0e087750bba077c09681ca859b0b3414f843085f3018c4b282f90e3610b431c87750ee61cec6a382db058209140fe82050382154c2ee8b7b060a2cc41088b50860f0a7c09683ec816f02dc56f40e19b8e038210cc21917ed0bf6248829f05310bde1ab835d18390bd61208bf685c31dd439d8c0106021dec3498751144617241b883c1074a194c17042f18bd2199a0aec5b702b90bbe06f862285330fdc21f8441133d057610f8bbc80af18cc197805682b305740ac8a3a84cb165402c884504ca211a08bce11022e09c415d418f831626a421d8179031d090e51486a7086a293450741ed800e07b4121829f1d59090e0f6824284033bd44ba41ed8d0208040f682ef05320aba177c1ed0402026e301868101350ba63e5847f0ff50806003820085af1a042c186491aa60b742f182d5849209045de420184020a7c2af410b97fe1dec34987750ea218242ee85990f5a147408542d198360fcc09642b78c76077a14cc31105310abe1e7831108ae2e7420a84cf1c461abc1d342ab8b2a14a214cc6810bca2e72008c0630021090e272848504850a3e147847908fe241a147cb03090a23ea144c28908f211fc44c4289929e121444b424388f222e20eec4570735013e0278bda8027090c4bd80130d19043e2b1820e81872dec39c873f1a8e1dec5ff810f03ba0fdc009804101863712140c1e71af509f62708aac84e7001c3124263854620c210ac29f101106c6131821504e606c424288ce84e7120c131c21504b2098c6ae82151d2a08541394279890609e213dc3931de509e614f855684e7122c72542698ffe11044e24267868a273a08fc20703fe2d9c08f426589c237ca131c0071d0908ae0298001000e07d411582438afe090a12cc215080e07560d88a6b090a0752125c2a3105d090e2a6851a844f07bc11342379cb226a211ac483132108ae319829f0546107a113c0631971085602181ec824f0b44314864703d6049c265420b85562c7c08c41fb88ae110c1478b9f061203cc05a834a83eb0c5434341ed83da001c0a041f1800e1a1a0f6c29f071507863198157053e0ec20eec2a1054610fc4b941d588220da20e9c603013506c623c850483330f8c278418d88aa12820bfc007129905562ae8198826307dc08f400586120012020c041132902a6180806a814b180c5854041890e2692006c485114d000e0aa80070f56063400184d9026215240528dcb0c5a368c0068177008209040d8830b0c02337c0548bf4810b068c17140418ca6193c185862d09b218045ea8aad19be098c0548040801b18b42a481a703b9000e0c68003062e157470c8500800705542ae8003001a064201ac08503a5000e0aa81e105a20ba412082c10aba07540c6817f0c66) (ReplayFast.packedGroup 6 0xe0c3548bff0eea1cec0968c1b07e620fc23c884080531f9c24087ec8013357400480391d5a0a8c0148413016100a623c84850fa5002601c8005001201c402a8039000a00a2038c009007201c47618a4d1cc101c601c82a3038610b4029807110be11f4125819901120f845cf82570192036c1ba8871039a13540c48824811310b403cc04b0622363c07682c50bda007a038c63308f220b4526827e801300e40028009005211c4491402985461fac23c87ec8013002410f8bb0801300e4044808f012e014c5ff87750ea2180c03c840307c2384c0388479130a00a400489ca8053001402980d302ba077c01489c680e30f84709840300a62ffc3ba87510c06260c03889bf001319fc0568dd90982077c5ec800880e3001402980d302ba01c203cc0390112023c04b805317fe1dcc39586090c0600141e38d4902b60b046ec8079139626b4069859d03ca077c4e38e13005101e6029815b05822ffc3b9872b1a8e1824301800508f226ac4df81e501a601e4709807183be26ec014c0710051025e0298bff0ee61cac3ba873b0c120a8c0e18a4d00ee2dec1e385ed0be617dc2fd815b1c5a0b040f781e510a9023e01c8eb3054621ac23c8876811300e473082a3105a092c23e885e80bb07bc72640558fc6110449140498ffa120c3fa4047881e0a8c43b8483107500e60038038807709246584039970600e401d8670807300ec01c80470cae10b420381d5057a079c6c782cf1791011e023804880730014023803b00ba3ab40298bff0eea00e41648e3b1bfa015403b82888073014c5ff877509361cec32b8289118e070c03b812d16f60f642fd8039016213ec0ba82b304a500e60298bff0ee6351c242847911d600e447b405d808e00ec024cbd7067100ee57380890aee13cc0d18005007610b4047862f022601240af814f00ba041c794408f885a068c21e843100c6054c0648053025a1e24047843b0c81023e5c28d8705820b6a01dc03b0112014c5ff87750e76068c5c08577000a0e0c047809705a239ca04bc05317fe1dcc3958d4715422e141f48ab5152637d42ca828d15620c9c04b408f94b2014c5ff87731a8e2e04240874f08f20fa40708079154a1654771862d03de154c24e403983de00e2044c57709e61aa203bc73b025a3a3c60d405f9832273a024c26b0501011e5268449036100e6029821109260b042d8817a805737940ef4005800e0012014c64904f900160218004803329340d840058072006407a8029071e0014111856d03de141c02986330506012402c8469187230dc68d8d0503c600ac370878f0ede339a002cb731e02030c4a8800500bd00e607a809d003203d40148b731e0200e40f780c31a8600840728337088a04540b74021859e012200cc0190052028a00cc0ff02da03d4014822300a618cc27681cf00420e1c03f8bf700320864023824105ba193432885b901f2060c10f816a808f01642348d1b195a027c03b4019839e071400c8041862230741af8e90804303d4014820f1aba03fc02980410042161411682c1039e07140e380de804303fc0298d5d0052083c07a8041039e0714010844501bd00860298029041e03d407f8d5d008202240e781c500420b6c06f842d01c5008601081190c06023c0234089839e07141b68be301b6022207fc0f503560b3c16d408f811e1dba044c42d011235340cf40f5805203660318e908187079c0e281fe815318b40f7853512a20db411340a383d607fa03bc24f0d3e01da044c1c1038a073c05484f680fb0904024c1ef0c5a082a014c00700a6158c2a9804900fa00a43178d5d15ce00ec020807f097a2fdc0e781f71b32090458f80f90a1501060038041033e1dd43b98d470d661cec0444041800e015c14c82a30906388201dc06308a6057a014c07d0092154c2b1800700a618cc01d8d5d15ce076402c819f0eea1cec01484bd038208642ee81df054607e2014c0070c6601640cf87731a8e1dd439d80a3046e0104014848300f2264a051c63300b2022615180f50b4a0a8c32d8c2100f22f1c1ca882e807701f402485530ac63574573895303460b2401d807f011100ee16081e900c610b46a2823902a2237c148803b03fa0704095865a813b028c1518419013a1f5203ec00700fa0124042c0d90546157a03ec1b102f2012433840799e3a0572024c07d00920bdc1888199010a0e42024c07d0092030c06b8079085a0d5c1b1844501fe07f40f3806b023a0b8c16d865302e104760be813081ff07146ae800700a601ac05380e385820f1c0ad8a7680f301f403c862f057e0f8476f835b06820c2406d842706da03fc0fe817d11bd01e603e80d7009201e406f81e7003e04bc0fe407980fa01240e280de809301e40e78061063203b4024401f803e09ac0f38dd681bf16b416240d780c632a422f881906320c241f280df17c501f60d880d70b22154c6ae8a4d03b2030c2b1800700a60f1c071823d00fa046c21686390ee6351c19c828f1bea3ab427d82a30b4d046e6c7838d0095038e1888a4d038a073c03582cf014d035e188806308be0dfc1fc819901ae0ac406fc36d03ce07f2061cae71aba096405bc457000e29341888d8f009601d4130832c810f01fc5c880b7030102160cc83111b1e012c02f80ed0476086c6a1405f838a073c2a8836c8023001c008405180fe1a0428481a7010d)) (q (ReplayFast.packedGroup 6 0x1784004800f00a60224317855d00ba02040828e491e2a00ac242848100be0a8c023402b8c12025c01582990c7235243bd8693037218da04bc6090546120441080d10fce21244238845041a2c041de4089801215740448097090a103c02f8091003622c204bc00f001202242ae82a3090a120402380a10d51025631c877b0d260492023c0470fc20cc44264089801e002402e8053011211e404882b500563bc44d5409186260c5c359405d8c0218b44a88767037e07bc26c881100ba000a044c00f054600242428481011202640508a9711b62a6c30480530b3a2c0403b4089801e0024044846f01421d3a044c43500a6124c6a484790b3a218c05085c08013001400487a70ac6398c06c8057803208d2004c00f1cc600140048105009a0224002805300ae274c13489d10b3a2f1c2578d4880af0a8c2408843149a006624180568013003c00480130031019e4e989d7135e36ac4e84019800a006423c8b108033001423c84850902019c00c8abb0aee2432033c0e70aee2a5200cc053000a10d42498d490b3a2c32004c00f00a6398c002804d04a2182431c87731a8e00244e989af1e3a124c17589d1090616543168553132203c423581de80130014151887b10a63c7424088790012210a007cd5d0bc2398c00c8b4312ba27340028b2d167e003c317809501022cd459d80671c922922033c4d70c22097408487530e8e3c541ee400f8032398c0028b2d001e028455b400f96862bac3098b3f12ba029459d81371492003c59a8767013e2992007c59902121d343c6800e8033178400c403989062a2200ccd5d00ce398c00c800513aa02544ed808113ca04144f0861103be165c49487a30f4a0a0c01c82a713be1bcc776874d0ea21e343b18e83092a125c364824d0121019e00c8e63012e025400c81051cc6006404b806709023c545674067810200e42408f15159628fc4a38067158902461e285cc81030ad43d5861b061613f2033c1090ea61bb403340199aba006202ec05d052a13f40b080c11459006e70c80908033026c7318019003618b4113895103de14d427e401b8142018c2ae80ad003602045d8401b82e6120400d8acf128e2a745628a3f15960bac6d68108815b028415a831314c9028622f81550276364c4a8823309b207241b740198032016423480a5026e02840b985bd0902299406e81951892343a050c55d029a0282052c2b509b6160418984728033157418b82b5013e05cc2de8479090a23f476283730031027e31681bf1c8607bc26c864f1c59026e7318097800a3afa03dc5a103bd003670f82a30019013602689d680e3050c151807080f321bc15189c680ef37fc160895280d718343058ae480cf120c23c80151d7229d45d6831d1c32163406485031d36070409c8a4480c306641c482fb1b15015e1318a88809b21fc1518b4a808b165c0b140399c9218bc09b403380fe2d946d98182804b18b4003801f0622018435d805700d500262a989510c5a007c0f7800700c2350c01281db00ae080c1fd835907fd00160048e63000a025c02240278386058a00dcb4309022b4a004c01b001201e40028ae7005a02dc0134031800e026a013c68115ce0abc01640099aba398c1f5801b0072001405283871d7600240b687a7149a0c443cf8077094616f40b98d27004e01fc1c88caf1a3e0b9404f8030804f0c4452681cd004e17b41f2801f00660fd4047403380d601ec2854027839a0c446938a4d070e0fac00384ed1c260ffc06d84e902d6336c672804d00ce02cc019826b03ce009a019c22103b600946888cf705ca06bc0198682814b0014762401b800a006c0228e63012f2b9c05740459cc6005200dc01b008a01e622c8d80808b01e401c8007000a025c22b804b008a046a04bc02d00f3029434081a71db6074c01a401b800a00e4731801b1d76180c31783e100f2111404b40798c9209ac0f381b703760dda00dcebb1d8a01e40e9801b015a17b400f8d42815b074c00d831107fe036c29280b1004a079c05640b18b0603141bd82fe815b036c2d48027859e0a6a00dc01b003a384c07686230b5217b416c8027052d028625180c71a750276425847b10d1026e57381fa80df01bc43a409990a211e4427409784ae037a047c19917c60c7c0768400811307bc04c832880ef2544316801f00c2350c012805707fe0c4476240618aa607bc316801b00c20c646eb82030bf6179a02bc26d016a017201cc59f0071013e0e1804e80ab278429c89da807300e473180050029004e031801280732e0c2bb80051d7611846c04019894603aa009c5531e0100265a18479164900160038005007202145738008800b00e4004800500262b9c340842d03620c4408d804b007a028415740138012004c151800515ce0064449847f1241006601c80090c06015400982a315ce006402b80531baa1dd43a88681028201dc0ef808908ee0f4c2c482ab0ba50226288810a80ef026c0a0405780260a8c2b74013802600e4004800500ae2b9c088405780a62ffc3ba860315ce006417480770bda17cc2fb85fb03d60a2a009c0390012180c00980558ce6049a009c00900722b9c3f0847f10d500260038d5d001200e402a86350532004c151805300ae01c656d884080af18cc24084b9095a120c02b87a7054a2c042cc8b2904c901560048143001200e400280530546) (ReplayFast.packedGroup 6 0x27944c382c304be00d409081df1bd6135408085950b3216844f080390cfe153402b85cf0b12017a01ac005000e25fc16989e50c2a04841f789d500d600d43408ae70a6e0b7401782c100da01c44f0803f03be144c24581c10f8e00da01fcae705ae161401f4071843a01aa036c68104820b7202ec55300b901ae0038e0a80d3083412f861909ae165c0848e870201019e241805680bf120c01b405d800e006c150829d1bf6015a013c50700360a74150800713c2167402e8dc50f161cf4013806700be2752033c59d0c32101409181c1027d017e003801b05420a744f0878d0d26015c05e80370f121d4402080051e2e065c02f84d1030e077c620806713bd009e00d829d0542001c4f085070b3a01746e287890ea20014013805f03be3bb41048191030e277c003801b0542141c14e802713c2167402e8dc50f121d4402f81df1dda08240c880570082019e0bb8485005d017e00d829d00820244154405d8cae006c1508007053a00141608287050a0b0c4c3805d004e019c708805f0575019e00d82a1000e019c66185bd09b636441548f170392059401b848b005d019e11f82b900bf09c411680aa80bb006c14382c1000a045c25b824719b9015e00d804100ba011c14e82a1000e2732023c00510ea0e4c00387fc80370104002801b008e015c02e8a2680af0014151805680bb0104322805988ba002202bc00712ed01560038051800a00443124047808200242428479008e013422e8644809b11e40028a1a808f006c0028633054600bc0088273000a064c4ba401b800a013440e8011102a01044098047062e120c242880b00361f32026c04708ba0014499881f008e0134407804110261dc43218927103617b440b83f91e3a0c043c4873b0606063440a404d888e06ca023c0090083010401a8ae7008e1d543ef40478eaa00d4020804588fe21a201bc00513e6265a01ac007008a01043aa829d15ce00bc01a8ae7008e115c1e780370235011e3aa8041008a0a745738737005d01160208ae70eaa00bc002804388fe286a020cae7000a07b201ac489134d00be017829d0542001c457402f800a23141518007113900a618b814a80471e9c401401d804600740ed40279df200d200bc0f701e602ec1fc401580a2069c03f859102f200640438074802709740e18bdb041a1ce40468e2905b9002600482230ce229640038143004e160c2c4858d002e3b8c06681030992070c009801517e601cc29c8044804f001c0a1802700260052013c0070286296433880090446051433d87b117e63b8c0bb80cd05e2191c5f880fd0a6e156c04580270991004e14f800501a90026002867114b20e0c0048013002a004426440138026001c25d867b1d3a397c099829d0051004e52c814509ea004c5f9802f010602fa01cc12915ce19ac59a403580aa2752019c6010c8e19d444540318b3a18546a387331b8a0a14091402f8ac2083a015c7970f990096002801080431804445401f88ae012a00cc3cf0d81003600285328013074425e4005800e010c0048019000a07440014005801a041400c80050c66009402b80050c6600940068a4d090200d200cc0090032001400f8e6300722cb200fc009001a007c0028b2d149a177a00fc591017e007c03f8092803f19ec17181bd03550036006810f0011000e0ca8002801b002400f800d00c6157405c401f801a2e0c00f80050d9a003400480d70042007c00680090152018c0028d5d005e06c41038b4b0a6e00ac5a4402f838a073c0d0402b80562cb2010c4670019007e0068b830012003400f80050279007e03f81a312a62e440c082c900d9004e2ff8012801b002400c800d00120014573800b000a2b9c05b851e801b0024006801983a21574051400d801a00240028e631aba00bc00f80250042001400c8483150900ae7128a8915de2d141e1849308d900964e2886d05462cb200cc0390032019a00fcd5d0b2201fc10c8bf7097a024c0da807d0b7a007c047802500560164034402f87e22d22015cbf7047e3a4410b829306aa13a4019402583ee029c14987650305007e23482f70081004e323866f1a950036004800d002607442ae811e80270014745400d8012001400681970a4100360048d5d000a065c731804d004a0bcc02983f104a2067c3b98d47078e00346fa8b26801f116c1918d43061e0fe2004c009001e004c57381790361003e6ae80090d02003c00f81a70055007e00980850012003c24f80050015003e0048681001e15740b4400f801e002457380050acd003e0048ae7001200bc00f802f00121574007402f80260024002803515ce001401780310ae100d62c589a0805f1a042018085079e12a437f401f8aba112c1a840138012007c2268ae70026127c057401f80121a040098409093e157400f81a702d200ae76d8034803f0edc007c767001d004e00480051cc616cc5738910801f0f3c118858d06261afa004c5e10026007c0078009020a3c54038401f8012003c009805d1cc6357400f80a10056022c2de855d00c6014c050802b040a08fc5d880cd1a2500ae15a831314b1007e6ae806b00a6099c03c840d005610b402c802f02760c5c00f81d7058900ae31c87731a8e0f1c6fa40138012003c00289c5054621b40828009000a003c4e282a310da2cac6ae800500262c9c597813d00ee15dc19040099aba))) (q (q (ReplayFast.packedGroup 5 0x14a033c00700721fcc43e86810956010c444803100ae1f7c0658603009e012408682af0b25013e023804e80af1a04255801385be017c02380128073010c4448167111a12ac0e887f300ce017c0028057103a14dc2a580690071019e30084ab021a13e402b4045808a1f7a02cc0c9009a032a021c0431072160c324809d0c06354c037404d8052012a021c47d10d100be0ce80f700fe2c12013c007001b003414e82a1004e00bc60b84ab00b100be006829d0542009c0d6803e801b003409085650035003603382a3005e0134006402f80862b9c0174043800a019c151804280cf048400d85650242006c013855d00a1017e033805f00520022033cc170091017e0d6804880a72f6c00381c30061012641380070062001410a4017802e1002023c53700ad00fe01f89cd00b2305a01fcead000a00944bb89c5054202443fe8ca900110036006802680771574198402988be117422b802900dd00de13b800504b62072014c45f005200dc00281f0806f19fc22f80550aaa1e541af81f2806b001c14f80308053115c22e845f008e117c416845f08ba00a4003800500a200cc6aa402988be10b43048483005218e43b98d47006a00dc01d81a51e3a20d43b3888080770c5c222845f085a20ac42b858d0ece025442a40378f3600d6012845f1c3d00a622f80530a7e00a41394031807600d43ff4023806e00ec3ff8031004500d601b8033006900de01b87ff007700d401d8d8d100900de2ae8041009100d601a803f1006017c402803b0ffe00c401b405f9a6a00d63fb8159007e200c1c38035001209bc1e782ad08c62004246805f0ffe15643aa405f807e200c4038df50f121cec0a48303064e0c042b28364806b201401d80350ffd00fe01f805f035a002202fc03f100a00ec3ff805d82ce002201fc80700be00fc402803b0ffe059c2aa8545062e1dfc76182a91002052c02e403f831a117401f87fe80bf24c4402803b0ffe017c78a87f680bf24c4402803b0ffe059c77d405d80f6352201fc03b182e201201dc4ed00a100de24f8048806b1fd4018c0310ece200430580350c721dec34983130b1a0ad409281de806b00dc5268035053100de761849f02ad00d62ae8040806314f429f88010ece1ffa013c121000e0b4c4f2803113aa157402b805f0aba04843b387a7004e00e2018c0071c1600c4340867c806300d400380311bb22782018c5bf006100d601b8031800e261c0028121006a061c16989e512fe2784018805d007100c6161859d080a14e46e280310f121d8424d85cb044a31ca01bc03f000e15fc01b8e0b07a600ea01bc007006e158c0908066807f0014003897f05a6) (ReplayFast.packedGroup 4 0x17dc3f24019805e001400c8027004a005400f86d2805f0dfc0748019002a3ab2013c01500323aea00fc45f00c1006600f81790031007e32985910b060aba00cc01f003200f422b8015000e046a00ac6b9002a00340264015807603bc1888ca900a20052009cc1708ba118c0044011804e004a005c00b00660042015c00d00550046008800b0c0206c410988b680230014008402987fa03ea008c00b000e00cc2dd84e28017002c003896503460142005c029000a0044005800702f20142014c005002204f200dc00d003500860068028803b15dc004401b803600d40094015801a004e0378a810d0212ac0218889000e00c402280150fe60074009887c803b007434080210be221a45cd805a803b007401780c9150200dc03f8bc0806f001c5408059005f2a0401b80490c9600743408007033a212c1da8681034e00bc5c84037800e00c40e08043111200e443e84d5031214dc020401d803a017c3f9803910fa12ac0218889000e00c402b804f0fbd0076023888d000e00c43f980390086222443e801d00ae1f7c0658ea500c900760038031008e223401c8e51103a096c00e8043070a1fcc43e81c1111200dc4aa86ef06021cfc16388391ade212c0ee85b51429011e00380310fe600e4021888910fa070425585bf00ce00dc377873f008e)) (q (ReplayFast.packedGroup 3 0x27c2001c6330aba006c031800303ae0724000816d001d00060028001002e00ac01288bd000607240eb8063001f00640d48465001e00a200cc1a10011005e00c801700a90066319855d002e006a000c001001a0a7c011801795ce0072000c00d053e008c01288a70002227c19f800b802a0022000c29f004a229c00181d70392003401180190002005c0d08025114e000c0eb800d0046018c450800b085a10ec01481a9007d002e01288a7000a002c458805d019e0ebc2418681007d006614f8025114e0e1c3cd83b8802f001c0ef40159a6a001c00b80210029005e013801900a900562c68019002a0c441fc804b002e) (ReplayFast.packedGroup 2 0x98003000a15dc000400580022b9c00440018002000c0bc8009002a0012000c001005900160008e8c80070044000c007000205b40058005053e00940018e7c8017001414f800d004605e40054005800a000c000816d004a1b3c00280250006015400081790916))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26381 : (runProg 6 (evenMask 217) (s26381,get4 s26381 0) p26381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h87 h94 h96 h100 h109
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u88 := (R u96 (R u87 (R u84 Z1213 84) 87) 96)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s26381 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1019 84) u88 88),Z5470,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R Z2188 u110 110),(R Z6504 u88 88),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4894,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5736,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6890 u88 88),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z499,Z5036,Z499,Z499⟩,⟨Z1712,(R Z5819 u109 109),Z1712,Z1712⟩,⟨Z2610,Z7626,Z2610,Z2610⟩,Z3606⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5326,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z6056,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,(R u126 Z2803 126),Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4816,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u69 69),Z5489,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2236,Z6644,Z2236,Z2236⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z338 7),Z4942,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1404 28),(R Z5761 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z6980,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3380⟩,⟨⟨Z546,(R Z5200 u109 109),Z546,Z546⟩,⟨Z1757,(R Z5835 u109 109),Z1757,Z1757⟩,⟨Z2651,(R Z7732 u88 88),Z2651,Z2651⟩,Z3666⟩,⟨⟨(R Z783 u32 32),Z5376,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1960,Z6208,Z1960,Z1960⟩,Z2836,Z4295⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5559 u109 109),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2261,Z6712,Z2261,Z2261⟩,(R Z3120 u92 92)⟩,⟨⟨(R u65 Z428 65),Z4962,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,Z5779,Z1553,Z1553⟩,⟨Z2485,Z7225,Z2485,Z2485⟩,Z3469⟩,⟨⟨Z579,Z5270,Z579,Z579⟩,⟨(R u100 Z1847 100),Z5851,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7852,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3783⟩,⟨⟨Z864,(R Z5395 u109 109),Z864,Z864⟩,⟨Z2030,Z6292,Z2030,Z2030⟩,Z2884,Z4699⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4877 u109 109),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u121 Z1265 121),Z5713,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2284,Z6775,Z2284,Z2284⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z478,Z5015,Z478,Z478⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R Z5795 u109 109),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R u121 Z2544 121),Z7391,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3547⟩,⟨⟨Z624,Z5301,Z624,Z624⟩,⟨(R u100 Z1863 100),Z5956,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u84 Z2710 84),Z3826⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5415,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u121 Z2112 121),Z6424,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2950 121),Z4750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4799,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1023,Z5474,Z1023,Z1023⟩,⟨Z2198,(R Z6520 u88 88),Z2198,Z2198⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z298 u69 69),Z4899,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1349 28),Z5741,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6895,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3320⟩,⟨⟨Z517,Z5040,Z517,Z517⟩,⟨(R u100 Z1740 100),(R Z5823 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2619,(R Z7641 u88 88),Z2619,Z2619⟩,Z3613⟩,⟨⟨(R u7 Z710 7),Z5363,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1925,Z6084,Z1925,Z1925⟩,(R u126 Z2812 126),Z3882⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4849,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z5493,Z1082,Z1082⟩,⟨Z2240,Z6664,Z2240,Z2240⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z342 7),Z4947,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z5765 u109 109),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),Z7015,(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,Z3386⟩,⟨⟨Z553,Z5206,Z553,Z553⟩,⟨(R Z1787 u36 36),Z5839,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2658,Z7823,Z2658,Z2658⟩,Z3696⟩,⟨⟨(R u96 Z803 96),Z5381,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1975 u110 110),Z6228,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z2849 u23 23),Z4359⟩⟩,⟨⟨⟨Z87,Z4865,Z87,Z87⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5570,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2272,Z6744,Z2272,Z2272⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z440,Z4972,Z440,Z440⟩,⟨(R u96 Z1580 96),Z5783,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2501 u110 110),(R Z7242 u88 88),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3498⟩,⟨⟨Z590,(R Z5277 u109 109),Z590,Z590⟩,⟨(R u100 Z1851 100),Z5860,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u100 Z2695 100),Z3789⟩,⟨⟨(R u84 Z894 84),Z5399,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z2053 u36 36),Z6344,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z2899 u54 54) u64 64),Z4734⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4881 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1274 121),Z5718,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2291,Z6865,Z2291,Z2291⟩,Z3259⟩,⟨⟨Z482,Z5020,Z482,Z482⟩,⟨(R u1 Z1666 1),Z5799,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z7485,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3563⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5306,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1867 100),Z5984,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2735,Z3830⟩,⟨⟨(R u84 Z947 84),Z5430,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2125 121),Z6440,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2954 121),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4805 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1046 u23 23),(R Z5481 u109 109),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2220,Z6612,Z2220,Z2220⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z306 7),Z4903,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1386,(R Z5753 u109 109),Z1386,Z1386⟩,⟨Z2404,Z6899,Z2404,Z2404⟩,Z3328⟩,⟨⟨Z523,Z5045,Z523,Z523⟩,⟨(R u100 Z1749 100),(R Z5827 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2626,Z7686,Z2626,Z2626⟩,Z3642⟩,⟨⟨(R u7 Z719 7),Z5367,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,Z6148,Z1931,Z1931⟩,(R u126 Z2818 126),Z4021⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4853,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z5502,Z1108,Z1108⟩,⟨Z2245,Z6680,Z2245,Z2245⟩,Z3069⟩,⟨⟨(R u1 Z392 1),Z4951,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5769,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),Z7049,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3424⟩,⟨⟨(R u28 Z560 28),Z5217,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1791,Z5843,Z1791,Z1791⟩,⟨Z2663,Z7838,Z2663,Z2663⟩,Z3738⟩,⟨⟨(R u1 Z823 1),Z5387,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),Z6244,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2856,Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4869,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u32 32),Z5580,(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R (R Z1204 u20 20) u23 23) u32 32)⟩,⟨(R u100 Z2276 100),Z6752,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3200 126)⟩,⟨⟨Z459,Z5005,Z459,Z459⟩,⟨(R u96 Z1586 96),Z5787,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2507,Z7274,Z2507,Z2507⟩,Z3505⟩,⟨⟨(R Z597 u92 92),(R Z5287 u109 109),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1855 100),Z5865,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u84 Z2701 84),Z3803⟩,⟨⟨(R u84 Z903 84),Z5403,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z2068 100),(R Z6360 u88 88),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R Z2927 u88 88),Z4741⟩⟩,⟨⟨⟨Z268,Z4885,Z268,Z268⟩,⟨(R u121 Z1280 121),(R Z5728 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2304 46),Z6880,(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R u126 Z3292 126)⟩,⟨⟨Z486,Z5025,Z486,Z486⟩,⟨(R u65 Z1694 65),Z5806,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7520 u88 88),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3570⟩,⟨⟨Z654,Z5316,Z654,Z654⟩,⟨Z1871,Z6020,Z1871,Z1871⟩,(R (R Z2744 u54 54) u61 61),Z3854⟩,⟨⟨Z958,Z5458,Z958,Z958⟩,⟨(R u46 Z2149 46),Z6464,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u121 Z2958 121),Z4780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4809,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1053 87),(R Z5485 u109 109),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2230,Z6628,Z2230,Z2230⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4930,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1391 u92 92),Z5757,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2413,Z6920,Z2413,Z2413⟩,Z3355⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5052,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u100 Z1753 100),(R Z5831 u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2635,(R Z7727 u88 88),Z2635,Z2635⟩,Z3649⟩,⟨⟨(R u7 Z725 7),Z5372,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1951,Z6180,Z1951,Z1951⟩,Z2827,Z4095⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4857,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5543 u109 109),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2252,Z6696,Z2252,Z2252⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4958 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u94 94),Z5773,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u46 Z2465 46),Z7172,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3430⟩,⟨⟨(R u28 Z565 28),(R Z5260 u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1805,Z5847,Z1805,Z1805⟩,⟨Z2667,Z7845,Z2667,Z2667⟩,Z3775⟩,⟨⟨(R u65 Z847 65),(R Z5391 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),Z6272,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u87 Z2866 87),Z4667⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4873,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1235,(R Z5709 u109 109),Z1235,Z1235⟩,⟨Z2280,Z6758,Z2280,Z2280⟩,Z3231⟩,⟨⟨Z472,Z5011,Z472,Z472⟩,⟨(R u96 Z1642 96),(R Z5791 u109 109),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u121 Z2535 121),Z7289,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3528⟩,⟨⟨Z603,Z5294,Z603,Z603⟩,⟨(R u100 Z1859 100),Z5869,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u100 Z2706 100),Z3818⟩,⟨⟨Z910,Z5409,Z910,Z910⟩,⟨Z2083,Z6400,Z2083,Z2083⟩,(R u57 Z2945 57),Z4746⟩⟩,⟨⟨⟨Z290,Z4889,Z290,Z290⟩,⟨Z1322,Z5732,Z1322,Z1322⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6886,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,(R u126 Z3302 126)⟩,⟨⟨Z490,(R Z5032 u109 109),Z490,Z490⟩,⟨(R u65 Z1701 65),Z5813,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2599,Z7566,Z2599,Z2599⟩,Z3589⟩,⟨⟨Z680,Z5321,Z680,Z680⟩,⟨Z1895,Z6036,Z1895,Z1895⟩,Z2767,Z3861⟩,⟨⟨(R u84 Z1006 84),Z5466,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2183 u110 110),Z6480,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u121 Z2962 121),Z4790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4796,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5471,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2189,(R Z6508 u88 88),Z2189,Z2189⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4895,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1341,Z5737,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6892,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3317⟩,⟨⟨Z503,Z5037,Z503,Z503⟩,⟨Z1729,(R Z5820 u109 109),Z1729,Z1729⟩,⟨Z2611,Z7627,Z2611,Z2611⟩,Z3609⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5332 u109 109),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z6060 u88 88),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R u126 Z2806 126),Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4818 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5490,Z1076,Z1076⟩,⟨Z2237,Z6648,Z2237,Z2237⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z339 7),(R Z4944 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1410 28),(R Z5762 u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6987 u88 88),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3382⟩,⟨⟨(R u28 Z549 28),Z5201,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1758,(R Z5836 u109 109),Z1758,Z1758⟩,⟨Z2652,Z7791,Z2652,Z2652⟩,Z3689⟩,⟨⟨(R u96 Z796 96),Z5377,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1963,Z6212,Z1963,Z1963⟩,Z2837,Z4305⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5563 u109 109),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2269,Z6713,Z2269,Z2269⟩,(R Z3121 u92 92)⟩,⟨⟨(R u65 Z430 65),Z4963,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1566,Z5780,Z1566,Z1566⟩,⟨Z2487,Z7226,Z2487,Z2487⟩,Z3471⟩,⟨⟨Z581,Z5273,Z581,Z581⟩,⟨(R u100 Z1848 100),Z5852,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2691 u20 20) u36 36),Z3784⟩,⟨⟨Z882,(R Z5396 u109 109),Z882,Z882⟩,⟨Z2044,Z6304,Z2044,Z2044⟩,Z2885,Z4703⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4878 u109 109),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u121 Z1268 121),Z5714,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2285 100),Z6789,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3254⟩,⟨⟨Z479,Z5016,Z479,Z479⟩,⟨(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),Z5796,(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96)⟩,⟨(R u121 Z2547 121),Z7392,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3548⟩,⟨⟨Z625,Z5303,Z625,Z625⟩,⟨(R u100 Z1864 100),Z5968,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u100 (R u84 Z2711 84) 100),Z3827⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z5416,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u121 Z2117 121),Z6428,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2951 121),Z4768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4802,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1028,Z5477,Z1028,Z1028⟩,⟨Z2207,(R Z6524 u88 88),Z2207,Z2207⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z302 7),Z4900,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1358,Z5744,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6896,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3322⟩,⟨⟨Z518,Z5041,Z518,Z518⟩,⟨(R u100 Z1741 100),(R Z5824 u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2620,Z7682,Z2620,Z2620⟩,Z3620⟩,⟨⟨(R u7 Z713 7),Z5364,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u46 Z1926 46),Z6092,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u126 Z2813 126),Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4850,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,Z5494,Z1088,Z1088⟩,⟨Z2241,Z6668,Z2241,Z2241⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z343 7),Z4948,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1447,(R Z5766 u109 109),Z1447,Z1447⟩,⟨Z2454,Z7031,Z2454,Z2454⟩,Z3388⟩,⟨⟨(R u28 Z554 28),Z5212,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1788 u36 36),Z5840,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2660,Z7827,Z2660,Z2660⟩,Z3716⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5382 u109 109),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R Z1976 u110 110),Z6232,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z2850 u23 23),Z4403⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u87 Z1177 87) u88 88),Z5571,(R (R u87 Z1177 87) u88 88),(R (R u87 Z1177 87) u88 88)⟩,⟨(R u100 Z2273 100),Z6748,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z452,Z4976,Z452,Z452⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5784,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R Z2502 u110 110),(R Z7243 u88 88),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3500⟩,⟨⟨(R Z593 u92 92),Z5278,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1852 100),Z5862,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u84 Z2696 84),Z3793⟩,⟨⟨Z899,Z5400,Z899,Z899⟩,⟨(R Z2055 u36 36),Z6348,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z2900 u54 54) u64 64),Z4735⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4882 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5725 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2296 46),Z6870,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3260⟩,⟨⟨Z483,(R Z5021 u109 109),Z483,Z483⟩,⟨(R u1 Z1672 1),Z5800,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,Z7508,Z2556,Z2556⟩,Z3564⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5309,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1868 100),(R Z5988 u88 88),(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R (R Z2740 u54 54) u61 61),Z3833⟩,⟨⟨(R u87 (R u84 Z948 84) 87),Z5454,(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨Z2136,Z6444,Z2136,Z2136⟩,(R u121 Z2955 121),(R Z4776 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1047 u23 23),(R Z5482 u109 109),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2222,Z6616,Z2222,Z2222⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z308 7),Z4921,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1388 u92 92),Z5754,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2407,Z6900,Z2407,Z2407⟩,Z3335⟩,⟨⟨Z529,Z5048,Z529,Z529⟩,⟨(R u100 Z1750 100),(R Z5828 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2631,Z7687,Z2631,Z2631⟩,Z3644⟩,⟨⟨(R u7 Z720 7),Z5368,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u46 Z1933 46),Z6160,(R u46 Z1933 46),(R u46 Z1933 46)⟩,Z2821,Z4023⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,Z5503,Z1121,Z1121⟩,⟨Z2246,Z6688,Z2246,Z2246⟩,Z3071⟩,⟨⟨(R u1 Z398 1),Z4955,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5770,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2459,Z7158,Z2459,Z2459⟩,Z3425⟩,⟨⟨(R u28 Z562 28),Z5218,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1793 100),Z5844,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2664,Z7839,Z2664,Z2664⟩,Z3756⟩,⟨⟨(R u65 Z840 65),Z5388,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1987 7),Z6248,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u87 Z2858 87),(R Z4631 u109 109)⟩⟩,⟨⟨⟨Z141,Z4870,Z141,Z141⟩,⟨(R (R Z1205 u20 20) u23 23),Z5581,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u100 Z2277 100),(R Z6753 u88 88),(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u126 Z3201 126)⟩,⟨⟨Z467,Z5006,Z467,Z467⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5788,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R u57 Z2509 57),Z7286,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3506⟩,⟨⟨(R Z598 u92 92),(R Z5288 u109 109),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u100 Z1856 100),Z5866,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u100 (R u84 Z2702 84) 100),Z3805⟩,⟨⟨(R u84 Z904 84),Z5405,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2070,Z6376,Z2070,Z2070⟩,(R Z2928 u88 88),(R Z4743 u109 109)⟩⟩,⟨⟨⟨Z269,Z4886,Z269,Z269⟩,⟨Z1288,(R Z5729 u109 109),Z1288,Z1288⟩,⟨Z2310,Z6883,Z2310,Z2310⟩,(R u126 Z3293 126)⟩,⟨⟨Z487,(R Z5029 u109 109),Z487,Z487⟩,⟨(R u65 Z1695 65),Z5809,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7561,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3581⟩,⟨⟨Z657,Z5317,Z657,Z657⟩,⟨Z1879,Z6028,Z1879,Z1879⟩,Z2757,Z3858⟩,⟨⟨(R u87 Z961 87),Z5462,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u46 Z2154 46),Z6468,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u121 Z2959 121),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1056,(R Z5486 u109 109),Z1056,Z1056⟩,⟨Z2232,Z6632,Z2232,Z2232⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z335 7),Z4934,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1392 u92 92),Z5758,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2417,Z6955,Z2417,Z2417⟩,Z3357⟩,⟨⟨(R Z543 u67 67),Z5054,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u100 Z1754 100),(R Z5832 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2642,(R Z7728 u88 88),Z2642,Z2642⟩,Z3651⟩,⟨⟨Z758,Z5373,Z758,Z758⟩,⟨Z1954,Z6184,Z1954,Z1954⟩,Z2828,Z4103⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),Z5544,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2254,Z6700,Z2254,Z2254⟩,Z3114⟩,⟨⟨(R u65 Z422 65),Z4959,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u94 94),Z5774,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u46 Z2469 46),Z7198,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3443⟩,⟨⟨(R u28 Z566 28),Z5264,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5848,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2668,Z7849,Z2668,Z2668⟩,Z3776⟩,⟨⟨(R u65 Z854 65),(R Z5392 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),Z6276,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u87 Z2869 87),Z4675⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4874,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u57 Z1239 57),Z5710,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2281,Z6760,Z2281,Z2281⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z473,Z5012,Z473,Z473⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R Z5792 u109 109),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96)⟩,⟨(R u121 Z2538 121),Z7291,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3534⟩,⟨⟨Z615,Z5295,Z615,Z615⟩,⟨(R u100 Z1860 100),Z5870,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u84 Z2707 84),Z3821⟩,⟨⟨Z915,Z5410,Z915,Z915⟩,⟨(R u57 Z2086 57),Z6404,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2946 57),Z4747⟩⟩,⟨⟨⟨Z291,Z4891,Z291,Z291⟩,⟨(R (R Z1336 u92 92) u94 94),Z5733,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6887,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z491,(R Z5033 u109 109),Z491,Z491⟩,⟨(R u65 Z1703 65),Z5815,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,(R Z7584 u88 88),Z2605,Z2605⟩,Z3591⟩,⟨⟨Z683,Z5322,Z683,Z683⟩,⟨Z1903,Z6040,Z1903,Z1903⟩,Z2770,Z3862⟩,⟨⟨(R u84 Z1012 84),Z5467,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2185 u110 110),Z6484,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u121 Z2963 121),(R Z4791 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4797,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z5472,(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨Z2194,(R Z6512 u88 88),Z2194,Z2194⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4897,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 Z1346 28),Z5738,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6893,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3318⟩,⟨⟨Z514,Z5038,Z514,Z514⟩,⟨(R Z1734 u36 36),(R Z5821 u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2612,Z7628,Z2612,Z2612⟩,Z3610⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5333,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z6076,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,(R u126 Z2807 126),Z3880⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4819,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1077,Z5491,Z1077,Z1077⟩,⟨Z2238,Z6652,Z2238,Z2238⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z340 7),Z4945,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z5763 u109 109),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u109 109),(R Z6988 u88 88),(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109)⟩,Z3384⟩,⟨⟨Z551,Z5203,Z551,Z551⟩,⟨Z1763,(R Z5837 u109 109),Z1763,Z1763⟩,⟨Z2656,Z7812,Z2656,Z2656⟩,Z3691⟩,⟨⟨Z797,Z5379,Z797,Z797⟩,⟨(R Z1971 u110 110),Z6216,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2839,Z4307⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5564 u109 109),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u100 Z2270 100),Z6714,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R Z3123 u92 92)⟩,⟨⟨(R u65 Z431 65),Z4964,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1574 u23 23) u32 32),Z5781,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2489,(R Z7227 u88 88),Z2489,Z2489⟩,Z3472⟩,⟨⟨Z583,Z5274,Z583,Z583⟩,⟨(R u100 Z1849 100),Z5855,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2693,Z3786⟩,⟨⟨(R u84 Z891 84),Z5397,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2050,(R Z6308 u88 88),Z2050,Z2050⟩,Z2888,Z4707⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4879 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1270 121),Z5715,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2286 100),Z6814,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3257⟩,⟨⟨Z480,Z5018,Z480,Z480⟩,⟨Z1659,Z5797,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z7396,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3550⟩,⟨⟨Z631,Z5304,Z631,Z631⟩,⟨(R u100 Z1865 100),Z5972,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u100 (R u84 Z2712 84) 100),Z3828⟩,⟨⟨(R Z943 u23 23),Z5417,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u121 Z2119 121),Z6432,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2952 121),Z4769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1032,Z5479,Z1032,Z1032⟩,⟨Z2210,(R Z6528 u88 88),Z2210,Z2210⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z303 7),Z4901,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1379,Z5745,Z1379,Z1379⟩,⟨Z2401,Z6897,Z2401,Z2401⟩,Z3324⟩,⟨⟨Z519,Z5042,Z519,Z519⟩,⟨Z1743,(R Z5825 u109 109),Z1743,Z1743⟩,⟨Z2623,Z7683,Z2623,Z2623⟩,Z3632⟩,⟨⟨(R u7 Z714 7),(R Z5365 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1928,Z6100,Z1928,Z1928⟩,(R u126 Z2815 126),Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4851 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5499,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2242,Z6672,Z2242,Z2242⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z344 7),Z4949,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,(R Z5767 u109 109),Z1461,Z1461⟩,⟨(R u46 Z2455 46),Z7032,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3390⟩,⟨⟨Z555,(R Z5214 u109 109),Z555,Z555⟩,⟨(R Z1789 u36 36),Z5841,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2661,Z7832,Z2661,Z2661⟩,Z3722⟩,⟨⟨(R u1 Z814 1),Z5383,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1981 7),Z6236,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2851 u23 23),Z4535⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4867,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1198,Z5577,Z1198,Z1198⟩,⟨Z2274,Z6749,Z2274,Z2274⟩,(R u126 Z3195 126)⟩,⟨⟨Z453,Z5002,Z453,Z453⟩,⟨(R u96 Z1583 96),Z5785,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2504 u110 110),(R Z7247 u88 88),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3501⟩,⟨⟨Z594,Z5283,Z594,Z594⟩,⟨(R u100 Z1853 100),Z5863,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u84 Z2699 84),Z3799⟩,⟨⟨(R u84 Z901 84),Z5401,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z2056 u36 36),Z6352,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R (R Z2902 u54 54) u64 64),Z4736⟩⟩,⟨⟨⟨Z247,Z4883,Z247,Z247⟩,⟨(R u121 Z1277 121),(R Z5726 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2297 46),Z6877,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3261⟩,⟨⟨Z484,Z5022,Z484,Z484⟩,⟨(R u65 Z1689 65),Z5801,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z7510,Z2560,Z2560⟩,Z3566⟩,⟨⟨Z652,Z5310,Z652,Z652⟩,⟨(R u100 Z1869 100),Z6008,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R (R Z2741 u54 54) u61 61),Z3835⟩,⟨⟨(R u87 (R u84 Z950 84) 87),(R Z5456 u109 109),(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨Z2138,Z6448,Z2138,Z2138⟩,(R u121 Z2956 121),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4807,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1049 u23 23),(R Z5483 u109 109),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2224,Z6620,Z2224,Z2224⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z310 7),Z4926,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1389 u92 92),Z5755,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2409,Z6912,Z2409,Z2409⟩,Z3351⟩,⟨⟨Z535,Z5049,Z535,Z535⟩,⟨(R u100 Z1751 100),(R Z5829 u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2632,(R Z7714 u88 88),Z2632,Z2632⟩,Z3645⟩,⟨⟨(R u7 Z722 7),Z5370,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u46 Z1935 46),Z6168,(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z2825,Z4031⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4855,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5505,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2248,Z6692,Z2248,Z2248⟩,(R u28 Z3081 28)⟩,⟨⟨(R u65 Z415 65),Z4956,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5771,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2461,Z7168,Z2461,Z2461⟩,Z3427⟩,⟨⟨(R u28 Z563 28),Z5220,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u100 Z1794 100),Z5845,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2665,Z7841,Z2665,Z2665⟩,Z3762⟩,⟨⟨(R u65 Z843 65),Z5389,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),(R Z6252 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u87 Z2860 87),(R Z4633 u109 109)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4871,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1206 u23 23) u32 32),Z5583,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2278,Z6756,Z2278,Z2278⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z469,Z5009,Z469,Z469⟩,⟨Z1592,(R Z5789 u109 109),Z1592,Z1592⟩,⟨(R u57 Z2512 57),Z7287,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3517⟩,⟨⟨Z599,(R Z5290 u109 109),Z599,Z599⟩,⟨(R u100 Z1857 100),Z5867,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u100 Z2704 100),Z3806⟩,⟨⟨(R u84 Z905 84),Z5406,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z2073 100),Z6380,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R Z2929 u88 88),Z4744⟩⟩,⟨⟨⟨Z270,Z4887,Z270,Z270⟩,⟨(R u28 Z1302 28),(R Z5730 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2313,Z6884,Z2313,Z2313⟩,(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨Z488,(R Z5030 u109 109),Z488,Z488⟩,⟨(R u65 Z1698 65),Z5810,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7563,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3583⟩,⟨⟨(R u46 Z659 46),(R Z5319 u109 109),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1893,Z6030,Z1893,Z1893⟩,Z2764,Z3859⟩,⟨⟨(R u84 Z999 84),Z5464,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2166,Z6472,Z2166,Z2166⟩,(R u121 Z2960 121),Z4788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1060 87),(R Z5487 u109 109),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z2233,Z6636,Z2233,Z2233⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z336 7),Z4937,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1397 28),Z5759,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2418,Z6957,Z2418,Z2418⟩,Z3359⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5055,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1755,(R Z5833 u109 109),Z1755,Z1755⟩,⟨Z2645,(R Z7729 u88 88),Z2645,Z2645⟩,Z3661⟩,⟨⟨(R Z779 u32 32),(R Z5374 u109 109),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1956,Z6188,Z1956,Z1956⟩,Z2830,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5548,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2255,Z6704,Z2255,Z2255⟩,Z3118⟩,⟨⟨(R u65 Z424 65),Z4960,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u94 94),Z5776,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2472,Z7199,Z2472,Z2472⟩,Z3445⟩,⟨⟨Z573,Z5268,Z573,Z573⟩,⟨(R u100 Z1845 100),Z5849,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2671,Z7850,Z2671,Z2671⟩,Z3778⟩,⟨⟨(R u65 Z856 65),(R Z5393 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),Z6284,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2872 u103 103),Z4693⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4875,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u57 Z1242 57),Z5711,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2282 100),Z6761,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z476,(R Z5013 u109 109),Z476,Z476⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R Z5793 u109 109),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96)⟩,⟨(R u121 Z2541 121),Z7292,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3545⟩,⟨⟨Z620,Z5296,Z620,Z620⟩,⟨(R u100 Z1861 100),Z5871,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u100 (R u84 Z2708 84) 100),Z3823⟩,⟨⟨Z917,Z5411,Z917,Z917⟩,⟨(R u57 Z2089 57),(R Z6408 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4748⟩⟩,⟨⟨⟨Z292,Z4892,Z292,Z292⟩,⟨(R (R Z1337 u92 92) u94 94),Z5734,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6888,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,(R u126 Z3304 126)⟩,⟨⟨Z492,(R Z5034 u109 109),Z492,Z492⟩,⟨(R u65 Z1704 65),(R Z5817 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2607,Z7601,Z2607,Z2607⟩,Z3594⟩,⟨⟨Z689,Z5324,Z689,Z689⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6044,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,Z2771,Z3863⟩,⟨⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z5468,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z2186,Z6488,Z2186,Z2186⟩,(R u121 Z2964 121),Z4792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4798,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),(R Z5473 u109 109),(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨Z2196,(R Z6516 u88 88),Z2196,Z2196⟩,Z3018⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4898,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u28 Z1347 28),Z5740,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6894,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3319⟩,⟨⟨Z515,Z5039,Z515,Z515⟩,⟨(R u100 Z1739 100),(R Z5822 u109 109),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2613,(R Z7639 u88 88),Z2613,Z2613⟩,Z3611⟩,⟨⟨(R u7 Z707 7),Z5338,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,(R u126 Z2809 126),Z3881⟩⟩,⟨⟨⟨Z35,Z4824,Z35,Z35⟩,⟨Z1079,Z5492,Z1079,Z1079⟩,⟨Z2239,Z6656,Z2239,Z2239⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z341 7),Z4946,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),(R Z5764 u109 109),(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6990 u88 88),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3385⟩,⟨⟨(R u28 Z552 28),Z5204,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1765,Z5838,Z1765,Z1765⟩,⟨Z2657,Z7816,Z2657,Z2657⟩,Z3694⟩,⟨⟨(R u96 Z800 96),Z5380,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1972 u110 110),Z6224,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z2848 u23 23),Z4351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5569,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2271,Z6731,Z2271,Z2271⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨Z436,(R Z4971 u109 109),Z436,Z436⟩,⟨(R (R Z1578 u23 23) u32 32),Z5782,(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2500,Z7233,Z2500,Z2500⟩,Z3473⟩,⟨⟨Z585,Z5275,Z585,Z585⟩,⟨(R u100 Z1850 100),Z5859,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2694,Z3787⟩,⟨⟨(R u84 Z892 84),Z5398,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z2052 u36 36),Z6328,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2897,Z4709⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4880 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1271 121),Z5716,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2288 100),(R Z6835 u88 88),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3258⟩,⟨⟨Z481,Z5019,Z481,Z481⟩,⟨(R u1 Z1663 1),Z5798,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z7484,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3551⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5305,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1866 100),Z5980,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2719,Z3829⟩,⟨⟨(R u84 Z945 84),Z5426,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2123 121),Z6436,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2953 121),Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4804,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1044 u23 23),Z5480,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2212,(R Z6532 u88 88),Z2212,Z2212⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z304 7),Z4902,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1384,Z5750,Z1384,Z1384⟩,⟨Z2402,Z6898,Z2402,Z2402⟩,Z3326⟩,⟨⟨Z522,Z5044,Z522,Z522⟩,⟨Z1746,(R Z5826 u109 109),Z1746,Z1746⟩,⟨Z2625,Z7684,Z2625,Z2625⟩,Z3641⟩,⟨⟨(R u7 Z716 7),Z5366,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u46 Z1929 46),Z6120,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u126 Z2816 126),Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4852,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5500,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2243,Z6676,Z2243,Z2243⟩,(R u121 Z3060 121)⟩,⟨⟨Z387,Z4950,Z387,Z387⟩,⟨Z1464,Z5768,Z1464,Z1464⟩,⟨(R u46 Z2456 46),Z7035,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3422⟩,⟨⟨(R u28 Z556 28),Z5215,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1790 u36 36),Z5842,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2662,Z7837,Z2662,Z2662⟩,Z3735⟩,⟨⟨(R u1 Z817 1),Z5384,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1984 7),Z6240,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2852,Z4571⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4868 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),Z5578,(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨Z2275,Z6751,Z2275,Z2275⟩,(R u126 Z3197 126)⟩,⟨⟨Z456,(R Z5004 u109 109),Z456,Z456⟩,⟨(R u96 (R u87 Z1584 87) 96),Z5786,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R Z2506 u110 110),Z7261,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3503⟩,⟨⟨(R Z595 u92 92),(R Z5285 u109 109),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u100 Z1854 100),Z5864,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u100 Z2700 100),Z3801⟩,⟨⟨(R u84 Z902 84),Z5402,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z2067 100),Z6356,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z2926 u88 88),Z4740⟩⟩,⟨⟨⟨Z267,Z4884,Z267,Z267⟩,⟨(R u121 Z1279 121),(R Z5727 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2299 46),Z6878,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u126 Z3291 126)⟩,⟨⟨Z485,Z5023,Z485,Z485⟩,⟨(R u65 Z1692 65),Z5805,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z7518 u88 88),Z2576,Z2576⟩,Z3568⟩,⟨⟨Z653,Z5312,Z653,Z653⟩,⟨(R u100 Z1870 100),Z6012,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R (R Z2743 u54 54) u61 61),Z3837⟩,⟨⟨(R u84 Z952 84),Z5457,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u46 Z2147 46),(R Z6452 u88 88),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u121 Z2957 121),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4808,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z1051 87),(R Z5484 u109 109),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2226,Z6624,Z2226,Z2226⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z315 7),(R Z4929 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1390 u92 92),Z5756,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2411,Z6913,Z2411,Z2411⟩,Z3353⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5051,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u100 Z1752 100),(R Z5830 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2634,(R Z7723 u88 88),Z2634,Z2634⟩,Z3647⟩,⟨⟨(R u7 Z723 7),Z5371,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1937,Z6172,Z1937,Z1937⟩,Z2826,Z4093⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4856,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5507,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2249,Z6694,Z2249,Z2249⟩,(R u28 Z3091 28)⟩,⟨⟨(R u65 Z418 65),Z4957,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5772,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,Z7169,Z2463,Z2463⟩,Z3428⟩,⟨⟨Z564,Z5234,Z564,Z564⟩,⟨(R u100 Z1799 100),Z5846,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2666,Z7844,Z2666,Z2666⟩,Z3763⟩,⟨⟨(R u65 Z845 65),(R Z5390 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),Z6268,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u87 Z2864 87),Z4655⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4872,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),Z5585,(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,⟨(R u100 Z2279 100),Z6757,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3211⟩,⟨⟨Z470,Z5010,Z470,Z470⟩,⟨(R u87 Z1597 87),(R Z5790 u109 109),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u57 Z2518 57),Z7288,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3519⟩,⟨⟨Z602,(R Z5291 u109 109),Z602,Z602⟩,⟨(R u100 Z1858 100),Z5868,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u84 Z2705 84),Z3809⟩,⟨⟨(R u84 Z906 84),Z5407,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6392,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R Z2930 u88 88),Z4745⟩⟩,⟨⟨⟨Z271,Z4888,Z271,Z271⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5731 u109 109),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z6885,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u126 Z3301 126)⟩,⟨⟨Z489,(R Z5031 u109 109),Z489,Z489⟩,⟨(R u65 Z1700 65),Z5811,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7565,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3585⟩,⟨⟨Z679,Z5320,Z679,Z679⟩,⟨Z1894,Z6032,Z1894,Z1894⟩,Z2766,Z3860⟩,⟨⟨(R u84 Z1000 84),(R Z5465 u109 109),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2171,Z6476,Z2171,Z2171⟩,(R u121 Z2961 121),Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4812,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1064 87),Z5488,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2235,Z6640,Z2235,Z2235⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z337 7),Z4941,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1398 28),Z5760,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2433,Z6978,Z2433,Z2433⟩,Z3373⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5198,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1756,(R Z5834 u109 109),Z1756,Z1756⟩,⟨Z2647,(R Z7731 u88 88),Z2647,Z2647⟩,Z3663⟩,⟨⟨(R Z782 u32 32),Z5375,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1957,(R Z6192 u88 88),Z1957,Z1957⟩,Z2833,Z4235⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4860 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5549,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2258,Z6708,Z2258,Z2258⟩,(R Z3119 u92 92)⟩,⟨⟨(R u65 Z427 65),Z4961,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1498 u94 94),Z5777,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2479 u64 64),Z7223,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3446⟩,⟨⟨Z577,(R Z5269 u109 109),Z577,Z577⟩,⟨(R u100 Z1846 100),Z5850,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2677,Z7851,Z2677,Z2677⟩,Z3780⟩,⟨⟨Z859,(R Z5394 u109 109),Z859,Z859⟩,⟨(R u7 Z1997 7),Z6288,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2878,Z4695⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4876 u109 109),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u57 Z1248 57),Z5712,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2283 100),Z6763,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z477,Z5014,Z477,Z477⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z5794 u109 109),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u121 Z2542 121),Z7387,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3546⟩,⟨⟨Z621,Z5297,Z621,Z621⟩,⟨(R u100 Z1862 100),Z5872,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u100 Z2709 100),Z3825⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z5413,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u57 Z2095 57),Z6420,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2949 121),Z4749⟩⟩,⟨⟨⟨Z293,Z4893,Z293,Z293⟩,⟨(R Z1339 u94 94),Z5735,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6889,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z493,(R Z5035 u109 109),Z493,Z493⟩,⟨Z1706,(R Z5818 u109 109),Z1706,Z1706⟩,⟨Z2608,Z7623,Z2608,Z2608⟩,Z3596⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5325,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6052,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u126 Z2800 126),Z3866⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z5469,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨(R Z2187 u110 110),Z6492,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u126 (R u121 Z2992 121) 126),Z4793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26381 ok26381)
