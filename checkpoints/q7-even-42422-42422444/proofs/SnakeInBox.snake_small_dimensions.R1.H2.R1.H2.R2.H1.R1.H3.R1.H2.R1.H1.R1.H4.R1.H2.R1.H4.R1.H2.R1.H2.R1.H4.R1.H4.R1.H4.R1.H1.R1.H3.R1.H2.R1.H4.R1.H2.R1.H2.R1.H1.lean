import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s36885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 7010591500505180471332) (lf 57349)) (node (lf 4362346527) (lf 9371783744745506291740) (lf 4362346527) (lf 4362346527)) (node (lf 35738356162593) (lf 900819985864589366) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510288929) (lf 6789149491433807593480) (lf 6510288929) (lf 6510288929))) (node (node (lf 79174032212100) (lf 3252619) (lf 7969903268128231079992) (lf 79174032212100)) (node (lf 31339370061833) (lf 139646432870440) (lf 31339370061833) (lf 31339370061833)) (node (lf 48933166964745) (lf 9372062984415078187066) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040009) (lf 8781343810401557757964) (lf 2040009) (lf 2040009))) (node (node (lf 9731940489) (lf 116553870114827) (lf 9731940489) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 918828887084269612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040714443) (lf 8634085142770878251080) (lf 16040714443) (lf 16040714443)) (node (lf 17114783927) (lf 7969741118750436147220) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573028833030750216) (lf 1117004865827602439) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 4362543157) (lf 1116992771199516724) (lf 4362543157) (lf 4362543157)) (node (lf 66526963769417) (lf 9371999957110039068772) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490073) (lf 8191246163922941165590) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335429) (lf 3178833) (lf 6789167522324991524902) (lf 1335429)) (node (lf 2617548835) (lf 9371846795140289593372) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 9150503894947532996662) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 7231952413996934955016) (lf 15369789603) (lf 15369789603))) (node (node (lf 42334217805837) (lf 774704900767711243) (lf 972886377069412422) (lf 42334217805837)) (node (lf 1417261) (lf 109955995140136) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 1144026463994478656) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1071985919098699946) (lf 6789149493632830849036) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013723795) (lf 1116992772475125814) (lf 12013723795) (lf 12013723795)) (node (lf 837769598262853778) (lf 8412553061706957799468) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794259) (lf 9150593979034708475980) (lf 1794259) (lf 1794259)) (node (lf 140204310388959) (lf 7453367392674450538516) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8043492070650799079562) (lf 1117018059967332363) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 32439015923739) (lf 136347495432244) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 5903624711100845686792) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195173) (lf 7969786158045244817434) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 972868784883367974) (lf 4630585349)) (node (lf 55528894308389) (lf 8486511165991677591580) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 954865381221597242) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909249589412) (lf 8191246156226359771144) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 253969) (lf 9060220968) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 1053952271081603112) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 1053965465221333056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718383) (lf 5903633724897170210836) (lf 17114718383) (lf 17114718383))) (node (node (lf 116558232961156) (lf 123151745286151) (lf 116558232961156) (lf 116558232961156)) (node (lf 93696104730989123407855654) (lf 7822338316140471222316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 972894631594852500) (lf 8634085149367948017748) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195139) (lf 7969687076654419230742) (lf 3195139) (lf 3195139))) (node (node (lf 10805813403) (lf 981870486713860124) (lf 10805813403) (lf 10805813403)) (node (lf 1532077) (lf 981901273039798324) (lf 1532077) (lf 1532077)) (node (lf 1826911) (lf 6493929528659879837704) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 6789167519026456641568) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221798021) (lf 3359083) (lf 7305766438277950718008) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 954857684640038952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151028807) (lf 9371846811632964010042) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 8191020978444014092300) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695879) (lf 139647037456424) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 1117012562409111592) (lf 11879702695) (lf 11879702695)) (node (lf 13758972044) (lf 9150503904843137646664) (lf 13758972044) (lf 13758972044)) (node (lf 2023603) (lf 6493974571253223391252) (lf 2023603) (lf 2023603))) (node (node (lf 3825475607) (lf 136348770959424) (lf 3825475607) (lf 3825475607)) (node (lf 9076653869361651925158) (lf 8486511174787770613804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14966907031) (lf 9150612001129799385178) (lf 14966907031) (lf 14966907031)) (node (lf 3293453) (lf 7305658333195195957270) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 1008892084880834588) (lf 6375596059) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 1117015860944044084) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14967070927) (lf 6789122469836043321352) (lf 14967070927) (lf 14967070927)) (node (lf 3522869) (lf 6272640672762163413028) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 828752496758816804) (lf 548869)) (node (lf 4362346513) (lf 981870486714056732) (lf 4362346513) (lf 4362346513)) (node (lf 4362543137) (lf 1008906378532094006) (lf 4362543137) (lf 4362543137)) (node (lf 123709958062240) (lf 6494019600652427411464) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 109960827576454) (lf 3473785) (lf 8781623057767711047736) (lf 109960827576454)) (node (lf 1400875) (lf 981884780365135912) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 1008916274136809536) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098570) (lf 7305631306099873546252) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456905) (lf 126450682724363) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 1053936877918650412) (lf 97318457409680) (lf 97318457409680)) (node (lf 53331750395977) (lf 8634103157169387765832) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 7305703368091958116372) (lf 2039929) (lf 2039929))) (node (node (lf 50029859659795) (lf 1117009264881107028) (lf 50029859659795) (lf 50029859659795)) (node (lf 8120639541) (lf 1008908577555300404) (lf 8120639541) (lf 8120639541)) (node (lf 15101272277) (lf 9372063010803357253738) (lf 15101272277) (lf 15101272277)) (node (lf 3277083) (lf 6272613645666841002010) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3293521) (lf 7969786164642314584102) (lf 1597575)) (node (lf 11476967587) (lf 9371864809538799108124) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 8412697182392592056374) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 7969822176946659196936) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017453136398098442) (lf 900805696441352220) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 123151745286184) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 1035944469373550656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291535) (lf 7969759128750899150860) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7748434236364146507923) (lf 954865381221548043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 954857684640202796) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 9150611993433217990732) (lf 14698569875) (lf 14698569875)) (node (lf 140204243271902) (lf 7453376399873705295892) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1286173) (lf 1117019160754192486) (lf 1286173) (lf 1286173)) (node (lf 1414162721943142426) (lf 981894675969933364) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 6789068426640514777096) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 828746999200677914) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 7305739408983605051434) (lf 2483200005)) (node (lf 94569074278532) (lf 8634103132980131954716) (lf 94569074278532) (lf 94569074278532)) (node (lf 125908377215173) (lf 1035930175722225722) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 5903624713299868942348) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647199) (lf 109955994943499) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 1026932871938015272) (lf 1433647) (lf 1433647)) (node (lf 8634058124478159274122) (lf 1053967664244621376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372022478413690945710) (lf 7010438369321756573716) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3691175955) (lf 125353386082368) (lf 3691175955) (lf 3691175955)) (node (lf 105015777091751) (lf 9371864818334892130348) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564352199) (lf 9150611997831264501844) (lf 14564352199) (lf 14564352199)) (node (lf 3350935) (lf 7010483406417541988374) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 1144000075715117084) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 1053958868151468084) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 675614716265152520) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506477) (lf 7231952427191074488352) (lf 3506477) (lf 3506477)))) (node (node (node (lf 319495) (lf 3539307) (lf 7305793459875714990136) (lf 319495)) (node (lf 1035927981061849222) (lf 1053936877918584872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736546106338197510) (lf 8412670162993851039802) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941351) (lf 6272568601973985820684) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7600842271574581133446) (lf 900814492534374444) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 1117015860944044072) (lf 12819226795) (lf 12819226795)) (node (lf 5436465227) (lf 8412670170690432434248) (lf 5436465227) (lf 5436465227)) (node (lf 135255098540210) (lf 720657309608706068) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5973155863) (lf 918844284475113544) (lf 5973155863) (lf 5973155863)) (node (lf 9076653868811560468630) (lf 9150611975841031946284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917878626533526) (lf 9372063002007264231514) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3244303) (lf 7969786155846221561878) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 1144000075715215388) (lf 10805829787) (lf 10805829787)) (node (lf 140200551866543) (lf 1144039658134208564) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612319) (lf 720650712538939400) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440955) (lf 7305658340891777351716) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3490121) (lf 7305793448880598712356) (lf 548875)) (node (lf 123705863938193) (lf 1053928081825726492) (lf 123705863938193) (lf 123705863938193)) (node (lf 4765294659) (lf 1116992771199598646) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 7010555456314998652936) (lf 1859683) (lf 1859683))) (node (node (lf 221195) (lf 3219847) (lf 7969885257028256448574) (lf 221195)) (node (lf 90068884532267569981440010) (lf 1116992771199516712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 110514274869385) (lf 1117002666804314176) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962059) (lf 6272631652368769122316) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1543675923) (lf 136348770959412) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 7527091331768779194412) (lf 3557187619) (lf 3557187619)) (node (lf 12396644407632502259728) (lf 9150620998433449492552) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16711884985) (lf 7231952420594004721684) (lf 16711884985) (lf 16711884985))) (node (node (lf 85232590957989897410068490) (lf 1144034161448697946) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639529) (lf 109955995140148) (lf 8120639529) (lf 8120639529)) (node (lf 16711950553) (lf 6051162634893771505672) (lf 16711950553) (lf 16711950553)) (node (lf 3391773) (lf 7969714100451206758426) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3424597) (lf 7453313359374526644262) (lf 1335443)) (node (lf 12013854883) (lf 8486457122796149047324) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 9371954895824997842998) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848542276) (lf 7305766411889671651336) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 112711552868493) (lf 1116978477548142603) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 136347495432232) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410416455883) (lf 1008926169741606976) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503584176538181550126) (lf 7231952416195958210572) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5704491029) (lf 1116994971498381370) (lf 5704491029) (lf 5704491029)) (node (lf 34638441930775) (lf 1035922479140831276) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531270608053633044) (lf 9371999943915899535436) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1148553160883421374) (lf 8781541973183208931348) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143888187405) (lf 1144050653854679160) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550824107) (lf 1117002666804314164) (lf 12550824107) (lf 12550824107)) (node (lf 122610245066907) (lf 7453151213295266594824) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408169) (lf 6493992592248802672672) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000343173) (lf 3424613) (lf 7305739412282139934768) (lf 10000343173)) (node (lf 1026915284114751620) (lf 9150620974244193681436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 7527172404258653405242) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007367) (lf 6493920523659648335884) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187975) (lf 123154362794024) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 1008922871206674472) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 1117019159478976576) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 7969669061156398088212) (lf 974931) (lf 974931))) (node (node (lf 12282159251) (lf 126450682822667) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 8634031084182186917932) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967054487) (lf 9371981933915436531796) (lf 14967054487) (lf 14967054487)) (node (lf 3211529) (lf 6272631657866327261206) (lf 3211529) (lf 3211529))) (node (node (lf 720662262378037388) (lf 8412490002516081475612) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823350956091) (lf 1026940568519524404) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321435) (lf 6125012661583527231496) (lf 15101321435) (lf 15101321435)) (node (lf 3244337) (lf 7969822190140798730272) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3309935) (lf 8191237175415384080440) (lf 1368199)) (node (lf 31338833174565) (lf 4295393320) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503843527) (lf 8412724206189379584058) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 6051225687487578062860) (lf 1892581) (lf 1892581))) (node (node (lf 3288473613) (lf 1035922479140667403) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 1144039658134208552) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 9371900862525073948744) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 7010501419716539875348) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825377289) (lf 1008916276754251848) (lf 3825377289) (lf 3825377289)) (node (lf 3825655861) (lf 9371999926323713490988) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568218308758) (lf 9150621011627589025888) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162391) (lf 828744800177422358) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 8633895967397272535068) (lf 10671579287) (lf 10671579287)) (node (lf 860289795624386718) (lf 1117021358502264884) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 6493992579054663139336) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 7231889378995314442276) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 8191237164420267802660) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 7822320292945868685340) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6644359235) (lf 9371846809433940754486) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 792708306576998408) (lf 7181492323) (lf 7181492323))) (node (node (lf 1269899) (lf 9060024331) (lf 8191246189211708604484) (lf 1269899)) (node (lf 8633859947400709554314) (lf 981886979388424232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270277) (lf 1026932871938015296) (lf 14564270277) (lf 14564270277)) (node (lf 130857656139978) (lf 7453223273088327909388) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10403094675) (lf 100064618348598) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 9150404810258172526636) (lf 12282388643) (lf 12282388643)) (node (lf 1745107) (lf 9372062992111659581512) (lf 1745107) (lf 1745107)) (node (lf 8523735103) (lf 8191183112428646236180) (lf 8523735103) (lf 8523735103))) (node (node (lf 120409073885339) (lf 1117015860944044043) (lf 120409073885339) (lf 120409073885339)) (node (lf 16644513974) (lf 123151745286196) (lf 16644513974) (lf 16644513974)) (node (lf 136903762026697) (lf 6789032397843495747592) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522845) (lf 6789167515727921758234) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3359067) (lf 8781478932684030279718) (lf 1089541)) (node (lf 8338730055520019054755) (lf 8412697168098940895260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 9371981917422762115126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195719848296484) (lf 882780299124572168) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7526974222789667537028) (lf 3489988619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611234469) (lf 981894675969933352) (lf 11611234469) (lf 11611234469)) (node (lf 129207314784459) (lf 1117012562409111616) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943823) (lf 7969822179145682452492) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525670533) (lf 112159514787904) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 7822320301741961707564) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 9150566961834990714964) (lf 117112149942421) (lf 117112149942421)) (node (lf 991329) (lf 999880487445594132) (lf 991329) (lf 991329))) (node (node (lf 1279038238836817932) (lf 85765396955164) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 1035940071326974004) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489244826) (lf 8781316786604770230280) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195179) (lf 8191093047033168429088) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3359079) (lf 882802289357127728) (lf 11074117765)) (node (lf 56628540137507) (lf 819749693805658152) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412670170696942895236) (lf 8412616119798322495546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 7305577262904345001996) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302667) (lf 128652189450280) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 1008926169741606952) (lf 4228243495) (lf 4228243495)) (node (lf 1495239061920055308) (lf 1144050653250650176) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 679987) (lf 7305604288900155785236) (lf 679987) (lf 679987))) (node (node (lf 1543675913) (lf 128652189450304) (lf 1543675913) (lf 1543675913)) (node (lf 135802505322663) (lf 8486484153190006341676) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967005383) (lf 8412724223781565628506) (lf 14967005383) (lf 14967005383)) (node (lf 3178765) (lf 7305649325995941199894) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 819740897712701468) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 1144034160575987764) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603743) (lf 7969687068957837836296) (lf 17114603743) (lf 17114603743)) (node (lf 3391797) (lf 882793493264105504) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4899020805) (lf 3424627) (lf 7969885253729721565240) (lf 4899020805)) (node (lf 31338833174537) (lf 123151745187880) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964805) (lf 9150611983537613340730) (lf 48933166964805) (lf 48933166964805)) (node (lf 16711999689) (lf 7305604284502109274124) (lf 16711999689) (lf 16711999689))) (node (node (lf 5435957257) (lf 4295393291) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622121) (lf 1144050653250650152) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731143) (lf 9150566955237920948296) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 8191093040436098662420) (lf 2040055) (lf 2040055))) (node (node (lf 5972959241) (lf 1053952273028038728) (lf 5972959241) (lf 5972959241)) (node (lf 3825655849) (lf 954863182198259764) (lf 3825655849) (lf 3825655849)) (node (lf 6510288981) (lf 9372063005305799114848) (lf 6510288981) (lf 6510288981)) (node (lf 3293463) (lf 7305793441184017317910) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 7822257242551085383708) (lf 14966579351) (lf 14966579351)) (node (lf 1144019320927797406) (lf 7379535399074901999670) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332689952801) (lf 7453223270889304653832) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522881) (lf 7305703376888051138596) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 7231952429390097743908) (lf 90117)) (node (lf 4362346525) (lf 900805692213428252) (lf 4362346525) (lf 4362346525)) (node (lf 4362592305) (lf 918834384642506806) (lf 4362592305) (lf 4362592305)) (node (lf 6510223393) (lf 7305658325498614562824) (lf 6510223393) (lf 6510223393))) (node (node (lf 900799099506311300) (lf 3375481) (lf 972878680488017976) (lf 900799099506311300)) (node (lf 10920724719606218145828) (lf 837769590141796392) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 48933703852101) (lf 918844280247222336) (lf 48933703852101) (lf 48933703852101)) (node (lf 136354878750920) (lf 6051252709085342334988) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 10805715085) (lf 119852807651339) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681310224) (lf 954857684640104492) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14966972615) (lf 9150593976835685220424) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 6789167512429386874900) (lf 2023655) (lf 2023655))) (node (node (lf 10330573028833030733832) (lf 1008922873824018516) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 66524816023605) (lf 102258876825652) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288969) (lf 9372063007504822370404) (lf 6510288969) (lf 6510288969)) (node (lf 3522841) (lf 7969903249436533407766) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597573) (lf 3211601) (lf 6789194543922755797030) (lf 1597573)) (node (lf 2885984291) (lf 7822338307344378200092) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 8265096208204882935862) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 7305739390291907379208) (lf 15772475619) (lf 15772475619))) (node (node (lf 80999653353768227677749252) (lf 85765396856843) (lf 999907975236288582) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 112155286831144) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 981901273039798336) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7453232280287582666764) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 102258876825611) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869924) (lf 8486340038001930223660) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1728707) (lf 9371954907919625748556) (lf 1728707) (lf 1728707)) (node (lf 140204310388927) (lf 882786896194338836) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8043618172539944263818) (lf 1117018061242564708) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414164371814629418) (lf 139646432968756) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 6051198663690790535176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 7010591495007622332442) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3162463) (lf 6789194546121779052586) (lf 1409392645)) (node (lf 55528894341157) (lf 8634085118581622439964) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 981886979388473402) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 972852292208951304) (lf 1892455) (lf 1892455))) (node (node (lf 385035) (lf 4295294987) (lf 385035) (lf 385035)) (node (lf 11879686285) (lf 1117002666804314152) (lf 11879686285) (lf 11879686285)) (node (lf 8634004080183119200394) (lf 1117015860944044096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485287) (lf 6051207677487115059220) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 954848892909928580) (lf 123154362794048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091763) (lf 8412634126500250615852) (lf 105015777091763) (lf 105015777091763)) (node (lf 117112082825364) (lf 9150593983432754987092) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227907) (lf 6051252714582900473878) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 1008892084880736284) (lf 86322065875085) (lf 86322065875085)) (node (lf 1532061) (lf 1008922871206674484) (lf 1532061) (lf 1532061)) (node (lf 69825498701915) (lf 6789077433839769534472) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375405) (lf 6789194540624220913696) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3391851) (lf 855785089639366712) (lf 1105927)) (node (lf 127005875298467) (lf 981879282806915112) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027628456416746422278) (lf 8265060181606887161914) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526567) (lf 8781316788803793485836) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433759) (lf 94561490010123) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1144034160575987752) (lf 12819243183) (lf 12819243183)) (node (lf 112713499443340) (lf 9371864833728054919240) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859795) (lf 6789122476433113088020) (lf 1859795) (lf 1859795))) (node (node (lf 5972959255) (lf 139647037456448) (lf 5972959255) (lf 5972959255)) (node (lf 9076653869361651925142) (lf 9150593961442522431532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716375) (lf 9371972930014716657754) (lf 16577716375) (lf 16577716375)) (node (lf 3326221) (lf 7969741119849947774998) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 1026906483658752028) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 1144037459110920244) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114587355) (lf 7010483398720960593928) (lf 17114587355) (lf 17114587355)) (node (lf 3359031) (lf 6494001601647080685604) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 7969822192339821985828) (lf 548871)) (node (lf 6510092321) (lf 1008892084880932892) (lf 6510092321) (lf 6510092321)) (node (lf 4362477601) (lf 1026920777310011446) (lf 4362477601) (lf 4362477601)) (node (lf 15101313184) (lf 6789167505832317108232) (lf 15101313184) (lf 15101313184))) (node (node (lf 109960827576452) (lf 3506553) (lf 7305793463174249873470) (lf 109960827576452)) (node (lf 58827831877675) (lf 1008906378532012072) (lf 58827831877675) (lf 58827831877675)) (node (lf 12101460473106039078920) (lf 1026930672914726976) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1630363545429098538) (lf 720652911562194956) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879587985) (lf 128651921014836) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1116987273641361452) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 9150611991234194735176) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264353848) (lf 792714903646765076) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 50031738740763) (lf 1117009263874179083) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543145) (lf 1026922976333217844) (lf 4362543145) (lf 4362543145)) (node (lf 14564368585) (lf 5460866824533992112136) (lf 14564368585) (lf 14564368585)) (node (lf 3293467) (lf 6789122479731647971354) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204363) (lf 3342673) (lf 7010591501604692099110) (lf 1204363)) (node (lf 12013838499) (lf 8043735265026314502172) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 9371927874227233570870) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 8191183105831576469512) (lf 15772442787) (lf 15772442787))) (node (node (lf 112709673787525) (lf 1008892084880637963) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068262641749675245580) (lf 125351036977192) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99740291233317385855918090) (lf 1053958868151468096) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291503) (lf 6789194529629104635916) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 981886979388424203) (lf 1220629) (lf 1220629)) (node (lf 1387139475112755220) (lf 981879282807078956) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1744981) (lf 8634112166567665778764) (lf 1744981) (lf 1744981)) (node (lf 140204243271870) (lf 891794095449096212) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 18143888236565) (lf 1144040757645852683) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325107) (lf 1008916274136809524) (lf 12819325107) (lf 12819325107)) (node (lf 1558297154224209946) (lf 7010429355525432049672) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260711) (lf 7969849208440028119066) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 828755795293700138) (lf 4630683653)) (node (lf 125355869642914) (lf 9150611967044938924060) (lf 125355869642914) (lf 125355869642914)) (node (lf 125908377247941) (lf 1053944574500143162) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219142) (lf 6051198665889813790732) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647215) (lf 109960491499560) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 1035940071326973992) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 1117018059967332416) (lf 1679437) (lf 1679437)) (node (lf 1958065) (lf 7305586274501646270484) (lf 1958065) (lf 1958065))) (node (node (lf 3691241495) (lf 125351036977163) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091735) (lf 8043735273822407524396) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564352151) (lf 9371972926716181774420) (lf 14564352151) (lf 14564352151)) (node (lf 3514795) (lf 7305631311597431685142) (lf 3514795) (lf 3514795))) (node (node (lf 10805813397) (lf 774704901304713244) (lf 10805813397) (lf 10805813397)) (node (lf 35738356244535) (lf 1117009263874179124) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424664121374) (lf 7969669054559328321544) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522861) (lf 7305739403486046912544) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3244399) (lf 7453367412465659838520) (lf 581639)) (node (lf 1035927981531652230) (lf 1116987273641295912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893181639) (lf 9150539925943575281722) (lf 13893181639) (lf 13893181639)) (node (lf 131407143297191) (lf 6493929530858903093260) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 954857684640038923) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 1144037459110920232) (lf 16040452267) (lf 16040452267)) (node (lf 5436465223) (lf 8486457146985404858440) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 7969714097152671875092) (lf 2023543) (lf 2023543))) (node (node (lf 2214764553) (lf 954873081225707592) (lf 2214764553) (lf 2214764553)) (node (lf 1515577) (lf 9371972904725949218860) (lf 1515577) (lf 1515577)) (node (lf 1108007568621060246) (lf 8486529217773582450784) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3260687) (lf 7010591492808599076886) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 819740898383806492) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866527) (lf 1053968763756265524) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114587343) (lf 7969714090555602108424) (lf 17114587343) (lf 17114587343)) (node (lf 3473723) (lf 747687703466000420) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 7453367401470543560740) (lf 286739)) (node (lf 88521290514576) (lf 1116978477548437532) (lf 88521290514576) (lf 88521290514576)) (node (lf 5033730115) (lf 1144014369366474806) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 7231916385199915925512) (lf 6913040483) (lf 6913040483))) (node (node (lf 352267) (lf 3416479) (lf 972881979022901310) (lf 352267)) (node (lf 129205167038635) (lf 1144014369366392872) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564270279) (lf 1144024264971190336) (lf 14564270279) (lf 14564270279)) (node (lf 131407411962027) (lf 6789140486433576091660) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812111379) (lf 139647037456436) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 8264961094718503436332) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 9371981927318366765128) (lf 1728595) (lf 1728595)) (node (lf 136905708208312) (lf 7305739396888977145876) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 120407194837147) (lf 1035951068658057312) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515702) (lf 112155286831156) (lf 1515702) (lf 1515702)) (node (lf 16711885001) (lf 6124949611188743929864) (lf 16711885001) (lf 16711885001)) (node (lf 3440925) (lf 6789140494130157486106) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3473749) (lf 828753596270444582) (lf 1597587)) (node (lf 15235080355) (lf 9150539909450900865052) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 8634103147273783115830) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848542244) (lf 855758701360300040) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 112710479093893) (lf 1144000076588236828) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510409228) (lf 139646432968744) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129206509478091) (lf 1026940568519524416) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361574202983892762670) (lf 7305739392490930634764) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5704687637) (lf 1144016568389681163) (lf 5704687637) (lf 5704687637)) (node (lf 31339772698647) (lf 1053936877918748716) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531272257522401300) (lf 9372062994310682837068) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1040505) (lf 909808493958610964) (lf 1040505) (lf 1040505))) (node (node (lf 10477894764999764770828) (lf 1144050653250650123) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12550824091) (lf 1144024264971190324) (lf 12550824091) (lf 12550824091)) (node (lf 122610245001371) (lf 666607517010395144) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 6789140497428692369440) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3457381) (lf 828759093828583472) (lf 11074084997)) (node (lf 125355869642884) (lf 9150638988642703196188) (lf 125355869642884) (lf 125355869642884)) (node (lf 8412670172896167502018) (lf 7822320309438543102010) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007335) (lf 6789068428839538032652) (lf 15504007335) (lf 15504007335))) (node (node (lf 1302673) (lf 123151745089547) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 1026937269984591912) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 1144040757645852736) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 6051225691885624573972) (lf 974899) (lf 974899))) (node (node (lf 12282224791) (lf 126453166161984) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 9150539918246993887276) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577667271) (lf 9150639019429028773972) (lf 16577667271) (lf 16577667271)) (node (lf 3227913) (lf 6493992586751244533782) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 8633850931400998748188) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 1035947767908483124) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 6272586614173472079880) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309873) (lf 8191183119025716002848) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3342703) (lf 8781532985775163473976) (lf 1630343)) (node (lf 22542605918217) (lf 109955995041832) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 8486511182484352008250) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999717) (lf 6125012663782550487052) (lf 16711999717) (lf 16711999717))) (node (node (lf 5435957261) (lf 1116987273641295883) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1117019159478976552) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 8265123239698251857992) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 7305649324896429572116) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972860937) (lf 1026930675263766600) (lf 5972860937) (lf 5972860937)) (node (lf 66524279136309) (lf 9372062976718496792620) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 9371981940512506298464) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 7969822184643240591382) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 9150404801462079504412) (lf 12819095707) (lf 12819095707)) (node (lf 1144019321196298414) (lf 1144042956669141044) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690018385) (lf 6789140484234552836104) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309887) (lf 7305676355290286866468) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3440973) (lf 891802891542118436) (lf 1106053)) (node (lf 123156108132496) (lf 8265042150715703230492) (lf 123156108132496) (lf 123156108132496)) (node (lf 13356277955) (lf 8265060179407863906358) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 7969786148149640167432) (lf 15504023779) (lf 15504023779))) (node (node (lf 1400971) (lf 112159246352395) (lf 972885277557784644) (lf 1400971)) (node (lf 8633913991695816810634) (lf 1008908577555300392) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119310502109321) (lf 1035940071326974016) (lf 119310502109321) (lf 119310502109321)) (node (lf 130857656139946) (lf 7969732107153134878732) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12013707411) (lf 100059853537291) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 9371765739143089799212) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 9150539935839179931724) (lf 14698586323) (lf 14698586323)) (node (lf 8523604031) (lf 7231979442191768993812) (lf 8523604031) (lf 8523604031))) (node (node (lf 120409073901723) (lf 1117015862219309152) (lf 120409073901723) (lf 120409073901723)) (node (lf 2031801) (lf 125351036977204) (lf 2031801) (lf 2031801)) (node (lf 136904298930377) (lf 7969624018563054534664) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178785) (lf 7453250302382673575962) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3440987) (lf 7969876236634862157862) (lf 872488965)) (node (lf 1351717) (lf 9150566931048665137180) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9150639002936354357302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789637) (lf 7969876220142187741192) (lf 15369789637) (lf 15369789637))) (node (node (lf 7527046280383705464964) (lf 9328558120) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1008916274136809512) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416439491) (lf 1144034160575987776) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040943791) (lf 7969849200743446724620) (lf 16040943791) (lf 16040943791))) (node (node (lf 85771907383428) (lf 116553870213131) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638307581975) (lf 8265042159511796252716) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 9371927890719907987540) (lf 119311307415701) (lf 119311307415701)) (node (lf 991297) (lf 1071938082557263892) (lf 991297) (lf 991297))) (node (node (lf 1279039888305586188) (lf 819740897712603164) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911211163) (lf 1053954470104891444) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489179290) (lf 5903633718300100444168) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244331) (lf 6494001599448057430048) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3408231) (lf 891809488611885104) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 837764092583575592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 8486403096093294919738) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 7453151215494289850380) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433739) (lf 136348502523944) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 1026940568519524392) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 7822338331533634011208) (lf 112713566560397) (lf 112713566560397)) (node (lf 1666396739890462770) (lf 693635711844433940) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3825393685) (lf 136347495432199) (lf 3825393685) (lf 3825393685)) (node (lf 135802505322647) (lf 9150566939844758159404) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005335) (lf 9150593986731289870426) (lf 14967005335) (lf 14967005335)) (node (lf 3195149) (lf 7969732112650693017622) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 85766202359836) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 1026943867054456884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321375) (lf 6051252706886319079432) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 891800692518862880) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4899086345) (lf 3473779) (lf 8191246182614638837816) (lf 4899086345)) (node (lf 31339370061861) (lf 125351036878888) (lf 31339370061861) (lf 31339370061861)) (node (lf 40136939708425) (lf 9150620990736868098106) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040037) (lf 7453178237092054122508) (lf 2040037) (lf 2040037))) (node (node (lf 3288604689) (lf 9328656436) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 819749693805723692) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449862223) (lf 9371927884122838220872) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 6789149498030877360148) (lf 16712130743) (lf 16712130743))) (node (node (lf 5973155873) (lf 1053952273296474184) (lf 5973155873) (lf 5973155873)) (node (lf 66524279136297) (lf 981884780365135924) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426865737) (lf 9150621013826612281444) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 882787995705966614) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 8043618171436002656284) (lf 14966841503) (lf 14966841503)) (node (lf 9371806279240076607646) (lf 8264979114614571089974) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6510338081) (lf 738665111048454152) (lf 6510338081) (lf 6510338081)) (node (lf 3547567) (lf 7453277329477995986980) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7305739405685070168100) (lf 155653)) (node (lf 6509830173) (lf 918820090991345692) (lf 6509830173) (lf 6509830173)) (node (lf 4362592289) (lf 954863182198341686) (lf 4362592289) (lf 4362592289)) (node (lf 123710025179297) (lf 747672310303211528) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 900799099506311300) (lf 3408249) (lf 999900278654894136) (lf 900799099506311300)) (node (lf 10920724715757726105608) (lf 100059853537320) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120437257) (lf 954873077803057216) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 6272613637970259607564) (lf 1925227) (lf 1925227))) (node (node (lf 11879456909) (lf 123154362794036) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 981879282806980652) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 9371954905720602493000) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 7453250299084138692628) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1008922874092453972) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 900822184887795764) (lf 3825639465) (lf 3825639465)) (node (lf 8120967257) (lf 9150639029324633423974) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 972859988790345750) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204359) (lf 3244369) (lf 7305703377987562766374) (lf 1204359)) (node (lf 2886000675) (lf 8633995046589074866204) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 8634031089679745056822) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 7453313342881852227592) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 837755296490422279) (lf 1071975465952673872) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 116553870213160) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 1008922871206674496) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 6789167508031340363788) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013756563) (lf 102263910039610) (lf 12013756563) (lf 12013756563)) (node (lf 1387139475112869908) (lf 900814488306450476) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1728659) (lf 8486529206778466173004) (lf 1728659) (lf 1728659)) (node (lf 140204310257855) (lf 7969876226739257507860) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8043618171440365453450) (lf 1053968763756265483) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414164371814629402) (lf 918844280247222324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 50033349713947) (lf 6124985639985762959368) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 7231952423892539605018) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 7969786166841337839658) (lf 2483134469)) (node (lf 55528894275589) (lf 9150593952646429409308) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747322053) (lf 1008908577555349562) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808365639) (lf 5534689831825006821388) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 385031) (lf 9328656424) (lf 385031) (lf 385031)) (node (lf 11611185293) (lf 1144024264971190312) (lf 11611185293) (lf 11611185293)) (node (lf 8634058124478226456714) (lf 1144037459110920256) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773485263) (lf 6124994653782087483412) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116558702747780) (lf 123151745286155) (lf 116558702747780) (lf 116558702747780)) (node (lf 101717107957927) (lf 8486421102795223040044) (lf 101717107957927) (lf 101717107957927)) (node (lf 118761551593620) (lf 9371954912317672259668) (lf 118761551593620) (lf 118761551593620)) (node (lf 3293443) (lf 6493974572352735019030) (lf 3293443) (lf 3293443))) (node (node (lf 10537361557) (lf 1026906483658653724) (lf 10537361557) (lf 10537361557)) (node (lf 1417373) (lf 1026937269984591924) (lf 1417373) (lf 1417373)) (node (lf 69825498701855) (lf 7010438362724686807048) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440941) (lf 7969786161343779700768) (lf 3440941) (lf 3440941)))) (node (node (node (lf 73735) (lf 3441003) (lf 7969849224932702535736) (lf 73735)) (node (lf 819750800901554310) (lf 1008900880973791272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 8043735281518988918842) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 6051207673089068548108) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695903) (lf 94562295316491) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 1026943867054456872) (lf 16040468655) (lf 16040468655)) (node (lf 13758922892) (lf 8043735289215570313288) (lf 13758922892) (lf 13758922892)) (node (lf 1859763) (lf 7231844334202947633172) (lf 1859763) (lf 1859763))) (node (node (lf 3825393673) (lf 139646432968715) (lf 3825393673) (lf 3825393673)) (node (lf 9076626847213796245654) (lf 9371954890327439704108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577519767) (lf 9150621008329054142554) (lf 16577519767) (lf 16577519767)) (node (lf 3162383) (lf 6494019608349008805910) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 1035913683047710748) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 1053967664244621364) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070879) (lf 7231844327605877866504) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 6789149506826970382372) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 8191183121224739258404) (lf 155659)) (node (lf 87046201075363972919820304) (lf 1026906483658850332) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11806208975238511067168) (lf 1035927976698970166) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 123709958062240) (lf 7969759126551875895304) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1138699) (lf 3539321) (lf 882809985938522174) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 1026920777309929512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 1035937872303685696) (lf 119310502125765) (lf 119310502125765)) (node (lf 1630363545428901930) (lf 7969714092754625363980) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 792721505079361672) (lf 136348502523956) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3691421747) (lf 1144008871808237612) (lf 3691421747) (lf 3691421747)) (node (lf 12396576851988690042896) (lf 9371972920119112007752) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130777) (lf 7969786154746709934100) (lf 16712130777) (lf 16712130777))) (node (node (lf 85231410240267290920763402) (lf 1035947767908483083) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524816023593) (lf 1116994970222805044) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 5682227753418909384712) (lf 16711885013) (lf 16711885013)) (node (lf 3326235) (lf 7305631313796454940698) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335435) (lf 3375445) (lf 7231952430489609371686) (lf 1335435)) (node (lf 15235063971) (lf 8265096193911231774748) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 8412724203990356328502) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 8781478916191355863048) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293082253) (lf 1026906483658555403) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 126450682822696) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385788735498) (lf 1117009263874179136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 7969786150348663422988) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 29139004465171) (lf 1035930175722176523) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 1008900880973955116) (lf 1499191) (lf 1499191)) (node (lf 1531272257522516036) (lf 9150621000632472748108) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140204243140798) (lf 7969885233938512265236) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 18143888236557) (lf 1117021359509012586) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325099) (lf 1035937872303685684) (lf 12819325099) (lf 12819325099)) (node (lf 1558295504352788506) (lf 7231790284410349322248) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 972862187813601306) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3375461) (lf 7010591507102250238000) (lf 4630814725)) (node (lf 1026915284114751620) (lf 9371972895929856196636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 1116994970222854202) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012121219110) (lf 6124985642184786214924) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81605370723245044590002182) (lf 116557292929064) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 1117004865827602472) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 1144039658134208576) (lf 44535388921925) (lf 44535388921925)) (node (lf 1949872) (lf 7453160227091591118868) (lf 1949872) (lf 1949872))) (node (node (lf 10256632915856606773254) (lf 125353654517824) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 8265096202707324796972) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967054535) (lf 8634112170965712289876) (lf 14967054535) (lf 14967054535)) (node (lf 3383707) (lf 7969714098252183502870) (lf 3383707) (lf 3383707))) (node (node (lf 10805813389) (lf 774704902110019612) (lf 10805813389) (lf 10805813389)) (node (lf 35738356244527) (lf 1144030862041055284) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913288357932668928030) (lf 5903651732698609958920) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178801) (lf 7453313356075991760928) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3260783) (lf 882806687403638840) (lf 1122439)) (node (lf 8486322024707295297670) (lf 1144008871808172072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 9371900854828492554298) (lf 15503794375) (lf 15503794375)) (node (lf 135805189808295) (lf 6789077436038792790028) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140957193) (lf 1008900880973791243) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1035953265466703912) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 8634031099575349706824) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 6493992585651732906004) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475605) (lf 954873081494143048) (lf 3825475605) (lf 3825475605)) (node (lf 35737953558581) (lf 9150620983040286703660) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108004269683425430) (lf 9150612004428334268512) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3293455) (lf 7231952421693516349462) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 7822239228152575868956) (lf 12819112095) (lf 12819112095)) (node (lf 140200551833775) (lf 1117019159478976564) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587295) (lf 6125057697579801018376) (lf 17114587295) (lf 17114587295)) (node (lf 3506491) (lf 7969741127546529169444) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 882795692287361060) (lf 548883)) (node (lf 1008894837821505680) (lf 1144000075715313692) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033746499) (lf 8265042165009354391606) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 7305703361494888349704) (lf 7181475939) (lf 7181475939))) (node (node (lf 614411) (lf 3359103) (lf 891820483728162884) (lf 614411)) (node (lf 129205167022243) (lf 102258876825640) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502125705) (lf 954875276826345536) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411765419) (lf 7010501415318493364236) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812127763) (lf 139646432870411) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 8412535047308448284716) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 9150639012831959007304) (lf 6107603027) (lf 6107603027)) (node (lf 2089087) (lf 828743700665794580) (lf 2089087) (lf 2089087))) (node (node (lf 102814874558611) (lf 1035951066443415563) (lf 102814874558611) (lf 102814874558611)) (node (lf 16644513974) (lf 116553870213172) (lf 16644513974) (lf 16644513974)) (node (lf 123709622493385) (lf 6272523563778688778248) (lf 123709622493385) (lf 123709622493385)) (node (lf 3473693) (lf 7453223280784909303834) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597603) (lf 3490133) (lf 7969822193439333613606) (lf 1597603)) (node (lf 12013887651) (lf 9371900838335818137628) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 9150611981338590085174) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 7969849198544423469064) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552835717) (lf 94560953106443) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 918844280247222312) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 1035947767908483136) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943847) (lf 7453313345080875483148) (lf 16040943847) (lf 16040943847))) (node (node (lf 46732801187861) (lf 109960223064128) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307680295) (lf 1116987273641459756) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530437) (lf 8265123246295321624660) (lf 119311307530437) (lf 119311307530437)) (node (lf 1040481) (lf 7969903248337021779988) (lf 1040481) (lf 1040481))) (node (node (lf 1279039888305635348) (lf 1144050654123114616) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12550758555) (lf 954875276826345524) (lf 12550758555) (lf 12550758555)) (node (lf 120410684874907) (lf 7969660047360073564168) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522857) (lf 7453223284083444187168) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221568645) (lf 3506533) (lf 7969822198936891752496) (lf 13221568645)) (node (lf 1368103) (lf 9371999917527620468764) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 8043681238323460374586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 7010429357724455305228) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433745) (lf 125351036780555) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 1117009263874179112) (lf 4228243499) (lf 4228243499)) (node (lf 1495239061920104516) (lf 1117021358502264896) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 6272586620770541846548) (lf 811091) (lf 811091))) (node (node (lf 819742003734659206) (lf 128651921014848) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 9371900847131911159852) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564253847) (lf 9371999948313946046548) (lf 14564253847) (lf 14564253847)) (node (lf 3293449) (lf 6789140491931134230550) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 9150359765465805717532) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956079) (lf 1053962166686400564) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025195679) (lf 6493947543058389352456) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326257) (lf 7969849211738563002400) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122313) (lf 3482023) (lf 7453376419664914595896) (lf 1122313)) (node (lf 31339370061863) (lf 116553870114856) (lf 31339370061863) (lf 31339370061863)) (node (lf 1646665) (lf 9150593969139103825978) (lf 1646665) (lf 1646665)) (node (lf 2040039) (lf 6272586616372495335436) (lf 2040039) (lf 2040039))) (node (node (lf 2214731785) (lf 1116987274916986924) (lf 2214731785) (lf 2214731785)) (node (lf 26941189365801) (lf 1144040757645852712) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731147) (lf 8412697192288196706376) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 738671708118220820) (lf 7986798647) (lf 7986798647))) (node (node (lf 5973155861) (lf 1026930675532202056) (lf 5973155861) (lf 5973155861)) (node (lf 35737953558569) (lf 100059853537332) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 9150639026026098540640) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 8191183113528157863958) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 837755296893321244) (lf 14966579355) (lf 14966579355)) (node (lf 1144019321196298398) (lf 1144050653250650164) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 53332690018337) (lf 7231862342004387381256) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 7969759141945038684196) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 7969885242734605287460) (lf 1138821)) (node (lf 123156108116112) (lf 8412616103305648078876) (lf 123156108116112) (lf 123156108116112)) (node (lf 13624713411) (lf 8412634131997808754742) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 8781442887394336833544) (lf 15772459235) (lf 15772459235))) (node (node (lf 1663115) (lf 123154362793995) (lf 999906875724660804) (lf 1663115)) (node (lf 8633913990596238000266) (lf 1116994970222805032) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490495625) (lf 1053954470104891456) (lf 13490495625) (lf 13490495625)) (node (lf 130857655943338) (lf 8191093036038052151308) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14161191059) (lf 900819990092513334) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 837764092986343468) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 9371900864724097204300) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 7969849205141493235732) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120409073868947) (lf 1144037459715145824) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 126450682822708) (lf 1531963) (lf 1531963)) (node (lf 1117015867454554312) (lf 5534689829625983565832) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277089) (lf 7969759136447480545306) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 891803991053746214) (lf 1409359877)) (node (lf 29140078370853) (lf 9371927859933582409756) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853827) (lf 9372062982216054931510) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789605) (lf 891787498379329544) (lf 15369789605) (lf 15369789605))) (node (node (lf 7527046286980976582794) (lf 100064618266664) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11611234445) (lf 1026930672914726952) (lf 11611234445) (lf 11611234445)) (node (lf 129207314800843) (lf 1026943867054456896) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114718439) (lf 891789697402585100) (lf 17114718439) (lf 17114718439))) (node (node (lf 954848892909928580) (lf 116557561364544) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65425170161703) (lf 9150485875051465343020) (lf 65425170161703) (lf 65425170161703)) (node (lf 118761551708356) (lf 8412724220483030745172) (lf 118761551708356) (lf 118761551708356)) (node (lf 794689) (lf 8781623037976501747732) (lf 794689) (lf 794689))) (node (node (lf 88521223397525) (lf 85766202261532) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 1117004865827602484) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410617757850) (lf 6051207670890045292552) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260715) (lf 6789149504627947126816) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074183301) (lf 3424615) (lf 972874282441506864) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 94562295316520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167501956) (lf 8633977048683239768122) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16577781927) (lf 666609716033650700) (lf 16577781927) (lf 16577781927))) (node (node (lf 1302663) (lf 136347495235595) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 1035947767908483112) (lf 7449600047) (lf 7449600047)) (node (lf 13758972100) (lf 8043699260418551283784) (lf 13758972100) (lf 13758972100)) (node (lf 2023651) (lf 7969687075554907602964) (lf 2023651) (lf 2023651))) (node (node (lf 5972877333) (lf 136348502523968) (lf 5972877333) (lf 5972877333)) (node (lf 135801968320663) (lf 9371927868729675431980) (lf 135801968320663) (lf 135801968320663)) (node (lf 14161600663) (lf 9371954915616207143002) (lf 14161600663) (lf 14161600663)) (node (lf 3244301) (lf 6494001593950499291158) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 900805692213329948) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608856825886) (lf 1035951066443415604) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202833862863) (lf 6125039683181291503624) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473717) (lf 7969885240535582031904) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4899282953) (lf 3506547) (lf 8781541992974418231352) (lf 4899282953)) (node (lf 26940786647049) (lf 126450682724392) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852103) (lf 9371981919621785370682) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876169) (lf 693631313797922828) (lf 1876169) (lf 1876169))) (node (node (lf 5436088337) (lf 109960223064116) (lf 5436088337) (lf 5436088337)) (node (lf 35737416572945) (lf 837764092583641132) (lf 35737416572945) (lf 35737416572945)) (node (lf 13893198023) (lf 8412724213885960978504) (lf 13893198023) (lf 13893198023)) (node (lf 17114783975) (lf 7305658332095684329492) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155849) (lf 1117002667811340360) (lf 5973155849) (lf 5973155849)) (node (lf 8120639543) (lf 1008906378532012084) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 9371981942711529554020) (lf 5973385289) (lf 5973385289)) (node (lf 3408153) (lf 891795194960723990) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 8264979100320919928860) (lf 1318945) (lf 1318945)) (node (lf 35738356228145) (lf 8486340043499488362550) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510288977) (lf 7969732104954111623176) (lf 6510288977) (lf 6510288977)) (node (lf 3178821) (lf 792723699739787300) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 7453313358275015016484) (lf 286725)) (node (lf 53330676293661) (lf 954848888547180572) (lf 53330676293661) (lf 53330676293661)) (node (lf 35737953509409) (lf 981884780365217846) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101313240) (lf 7969741112153366380552) (lf 15101313240) (lf 15101313240))) (node (node (lf 109960357789828) (lf 3449251) (lf 1071957873766563896) (lf 109960357789828)) (node (lf 10920724719606218129416) (lf 918834384642424872) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 48933166948361) (lf 981894675969933376) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 6789122472035066576908) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715081) (lf 125351036878859) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 1008900880973856812) (lf 11879686289) (lf 11879686289)) (node (lf 16040845519) (lf 8486529204579442917448) (lf 16040845519) (lf 16040845519)) (node (lf 2023607) (lf 6789194534027151147028) (lf 2023607) (lf 2023607))) (node (node (lf 50031738724379) (lf 1035944469373550603) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279119913) (lf 954865381221548084) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901705) (lf 9372063008604333998182) (lf 8120901705) (lf 8120901705)) (node (lf 3244315) (lf 6051252716781923729434) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3260753) (lf 792724799251415078) (lf 1335431)) (node (lf 11208532131) (lf 9150503880653881835548) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 9150539923744552026166) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 828737103596027912) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 85766202163211) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 119852807749672) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 1026937269984591936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833839) (lf 7453250294686092181516) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161240211) (lf 900822184887795723) (lf 14161240211) (lf 14161240211)) (node (lf 11363446580124630417428) (lf 918828887084367916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698569923) (lf 8634103159368411021388) (lf 14698569923) (lf 14698569923)) (node (lf 140203773386943) (lf 8191237155624174780436) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8043618172539877081226) (lf 1117019159478976523) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814563866) (lf 954873077803057204) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275530) (lf 6493920521460625080328) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 7305739400187512029210) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 7010591503803715354666) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 9371954881531346681884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112713432342661) (lf 1026922976333267002) (lf 112713432342661) (lf 112713432342661)) (node (lf 65428391780423) (lf 5682263784414951669772) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 385055) (lf 109960223064104) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 954875276826345512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634058123378647646346) (lf 1035953265466703936) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773485231) (lf 6789077440436839301140) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 123154631229504) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 9150503889449974857772) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967054547) (lf 8634103163766457532500) (lf 14967054547) (lf 14967054547)) (node (lf 3318163) (lf 6789122477532624715798) (lf 3318163) (lf 3318163))) (node (node (lf 10537361549) (lf 1116978477548240924) (lf 10537361549) (lf 10537361549)) (node (lf 12483657884) (lf 1035944469373550644) (lf 12483657884) (lf 12483657884)) (node (lf 69825364451359) (lf 7305586267904576503816) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457325) (lf 7010591498306157215776) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3457387) (lf 8781505964177399201848) (lf 188423)) (node (lf 1035923583015338118) (lf 1035922479140667432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736546106405347334) (lf 8265096210403906191418) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941383) (lf 6124994649384040972300) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695919) (lf 94567328645164) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 1035951066443415592) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 8265096218100487585864) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7305631310497920057364) (lf 1728691) (lf 1728691))) (node (node (lf 5972877321) (lf 139647305891904) (lf 5972877321) (lf 5972877321)) (node (lf 9076653869361651826838) (lf 8486529189186280128556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568621060294) (lf 9371981937213971415130) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3211535) (lf 7305703369191469744150) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 1116978477548339228) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866551) (lf 1117018059967332404) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612367) (lf 7305631303900850290696) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359035) (lf 7010510435711887654948) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 8781478931584518651940) (lf 286731)) (node (lf 123705863954589) (lf 1035913683047809052) (lf 123705863954589) (lf 123705863954589)) (node (lf 1597507) (lf 1053942375476887606) (lf 1597507) (lf 1597507)) (node (lf 15101264032) (lf 6789194527430081380360) (lf 15101264032) (lf 15101264032))) (node (node (lf 106507) (lf 3187075) (lf 891817185193279550) (lf 106507)) (node (lf 90068884478223274941366282) (lf 1035927976698888232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512069) (lf 1053952271081603136) (lf 13490512069) (lf 13490512069)) (node (lf 1630361895557480490) (lf 6125057699778824273932) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1204243) (lf 136347495333899) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 819749694476828716) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632502292496) (lf 8634112164368642523208) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130745) (lf 7010591491709087449108) (lf 16712130745) (lf 16712130745))) (node (node (lf 85232590831888008332066826) (lf 1117012562409111563) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 1144016568389681204) (lf 8120705081) (lf 8120705081)) (node (lf 15101272265) (lf 5903588682303826657288) (lf 15101272265) (lf 15101272265)) (node (lf 3375389) (lf 720660608143589402) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3391829) (lf 7305739406784581795878) (lf 1597579)) (node (lf 11476983971) (lf 8412670146501176623132) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715075) (lf 9150593966940080570422) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876069) (lf 7231979435594699227144) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 1035913683047514123) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510458380) (lf 128649974513704) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 113813212455107) (lf 1144030862041055296) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503584176538449985582) (lf 7010591487311040937996) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3557007381) (lf 1116994970222805003) (lf 3557007381) (lf 3557007381)) (node (lf 34638441930791) (lf 1026915279751872556) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531272257522515988) (lf 9150639015030982262860) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203706269886) (lf 8191246162823429537812) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 15944730714125) (lf 1117021359777448042) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325083) (lf 1053952271081603124) (lf 12819325083) (lf 12819325083)) (node (lf 122610245066955) (lf 7305577260705321746440) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 6125057710773940551712) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3391845) (lf 7231952435987167510576) (lf 9463472261)) (node (lf 125355399856260) (lf 8634112140179386712092) (lf 125355399856260) (lf 125355399856260)) (node (lf 125907840311429) (lf 1144016568389730362) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911075) (lf 6272559594774731063308) (lf 16040911075) (lf 16040911075))) (node (node (lf 1187979) (lf 116553870016523) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 981901273039798312) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 1053968763756265536) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 675621313334919188) (lf 974947) (lf 974947))) (node (node (lf 10671546515) (lf 126452897726528) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669479) (lf 8412670155297269645356) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716441) (lf 9150621005030519259220) (lf 16577716441) (lf 16577716441)) (node (lf 3178761) (lf 6125057705276382412822) (lf 3178761) (lf 3178761))) (node (node (lf 10537312397) (lf 7822194192156302082076) (lf 10537312397) (lf 10537312397)) (node (lf 35738356244511) (lf 1008926169741606964) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913288357382577569822) (lf 6051225685288554807304) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211569) (lf 828750297735561248) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3285391) (lf 7969876246530466807864) (lf 1237127)) (node (lf 26940786663461) (lf 100059182432296) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503777987) (lf 9150566947541339553850) (lf 15503777987) (lf 15503777987)) (node (lf 9076870067985174806694) (lf 7305586270103599759372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731789) (lf 1026915279751708683) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1117018059967332392) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 9150539933640156676168) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 6789140490831622602772) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959253) (lf 1008916274136809479) (lf 5972959253) (lf 5972959253)) (node (lf 31339772813353) (lf 9150638997438796218412) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568620961942) (lf 9371972933313251541088) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3326223) (lf 7305739397988488773654) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 8264961085922410414108) (lf 14966595743) (lf 14966595743)) (node (lf 140200551833759) (lf 1144040757645852724) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161129118) (lf 6272631650169745866760) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162431) (lf 6789167521225479897124) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 7969876235535350530084) (lf 548899)) (node (lf 123156108132508) (lf 7527172387765978988572) (lf 123156108132508) (lf 123156108132508)) (node (lf 5570617411) (lf 9150485880549023481910) (lf 5570617411) (lf 5570617411)) (node (lf 6778806339) (lf 7453277314084833198088) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155211) (lf 3383707) (lf 7969885260326791331908) (lf 1155211)) (node (lf 6862972516324592599178) (lf 900822184887795752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512009) (lf 1008918473160097856) (lf 13490512009) (lf 13490512009)) (node (lf 129207851638955) (lf 7305649320498383061004) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10134659219) (lf 139647305891892) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 8633895976193365557292) (lf 12550856883) (lf 12550856883)) (node (lf 6107586579) (lf 9371999941716876279880) (lf 6107586579) (lf 6107586579)) (node (lf 8523735135) (lf 7969822183543728963604) (lf 8523735135) (lf 8523735135))) (node (node (lf 120407060603027) (lf 1117015861950873696) (lf 120407060603027) (lf 120407060603027)) (node (lf 16644513974) (lf 119852807749684) (lf 16644513974) (lf 16644513974)) (node (lf 136904298930389) (lf 6493884492663606050824) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490077) (lf 6789149501329412243482) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 8191183122324250886182) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 8265123215508996046876) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 9150620988537844842550) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 7305793433487435923464) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 6346382602072256233604) (lf 9060122664) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686315) (lf 954873077803057192) (lf 11879686315) (lf 11879686315)) (node (lf 129206375243971) (lf 1053962166686400576) (lf 129206375243971) (lf 129206375243971)) (node (lf 17114718443) (lf 828739302619283468) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108525670547) (lf 109955995140107) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307680279) (lf 1144008871808335916) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307530389) (lf 8412697198885266473044) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040449) (lf 972858889278717972) (lf 1040449) (lf 1040449))) (node (node (lf 1279039888305635340) (lf 774704900767809564) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911276715) (lf 1026932871938015284) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489244874) (lf 8191020976244990836744) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162411) (lf 7969732118148251156512) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3539301) (lf 7305793455477668479024) (lf 10000375941)) (node (lf 56628540153895) (lf 9372062967922403770396) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412634141899923931268) (lf 8265042167208377647162) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 7231790286609372577804) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695889) (lf 126453166161960) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 1144030862041055272) (lf 7449468971) (lf 7449468971)) (node (lf 1495237412451287052) (lf 1144042956669141056) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 6789095454835348815892) (lf 811059) (lf 811059))) (node (node (lf 2214780949) (lf 128649974513675) (lf 2214780949) (lf 2214780949)) (node (lf 105015642742935) (lf 8265123224305089069100) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577667223) (lf 9372062998708729348180) (lf 16577667223) (lf 16577667223)) (node (lf 3326217) (lf 7010501420816051503126) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 9371720694350722990108) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956063) (lf 1117012562409111604) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321423) (lf 6789095448238279049224) (lf 15101321423) (lf 15101321423)) (node (lf 3375413) (lf 7305793446681575456800) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2751537157) (lf 3359091) (lf 891813886658396216) (lf 2751537157)) (node (lf 26940786663433) (lf 119852807651368) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453701) (lf 9371954898024021098554) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892553) (lf 6789095450437302304780) (lf 1892553) (lf 1892553))) (node (node (lf 3288473609) (lf 9060220980) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 1117021358502264872) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989319) (lf 8634058121173113978952) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 7969732111551181389844) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825475593) (lf 1035937874518523976) (lf 3825475593) (lf 3825475593)) (node (lf 4362543159) (lf 918834384642424884) (lf 4362543159) (lf 4362543159)) (node (lf 66526963769429) (lf 9371999954911015813216) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 7305766419586253045782) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 7379535384781250838556) (lf 12819095703) (lf 12819095703)) (node (lf 1144019321196232862) (lf 837769590544482358) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510338129) (lf 7305649318299359805448) (lf 6510338129) (lf 6510338129)) (node (lf 3408193) (lf 6789194542823244169252) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 972867685371740196) (lf 1204357)) (node (lf 1335331) (lf 9150485866255372320796) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8633995060882726027318) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 7010591485112017682440) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 126452897726475) (lf 8781560015069509140550) (lf 1155085)) (node (lf 8633913991695749628042) (lf 1144016568389681192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14564270217) (lf 1117004865827602496) (lf 14564270217) (lf 14564270217)) (node (lf 129207784521898) (lf 8781388846397831544844) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10403111059) (lf 1008906381149601846) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 8264979109117012951084) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 8486511192379956658252) (lf 14295916691) (lf 14295916691)) (node (lf 14093884494345342271550) (lf 7305793440084505690132) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6862900449933387776138) (lf 1144037459110920203) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 128649974513716) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 5682263782215928414216) (lf 1794139) (lf 1794139)) (node (lf 3326241) (lf 7453277323980437848090) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 7969885243834116915238) (lf 2483101701)) (node (lf 55528357437477) (lf 8412724189696705167388) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289283) (lf 900822184887844922) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 7969885227341442498568) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980775231620) (lf 100059182333963) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686309) (lf 1035937872303685672) (lf 11879686309) (lf 11879686309)) (node (lf 129207314768067) (lf 1035951066443415616) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114718415) (lf 5682272796012252938260) (lf 17114718415) (lf 17114718415))) (node (node (lf 116558702747794) (lf 119856096297024) (lf 116558702747794) (lf 116558702747794)) (node (lf 65424633159703) (lf 9371846803936382615596) (lf 65424633159703) (lf 65424633159703)) (node (lf 118761551708308) (lf 8486511196778003169364) (lf 118761551708308) (lf 118761551708308)) (node (lf 3187075) (lf 6272586621870053474326) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 954848888546983964) (lf 88521223397517) (lf 88521223397517)) (node (lf 855786745484361882) (lf 1144026463994478644) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 6124994647185017716744) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 7969741125347505913888) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 7231979461982978293816) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 900814488306286632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630279) (lf 9150485882748046737466) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 7969660049559096819724) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433735) (lf 136348770959400) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 1053962166686400552) (lf 11879702699) (lf 11879702699)) (node (lf 112713499443340) (lf 8265060189303468556360) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 6051252713483388846100) (lf 2023635) (lf 2023635))) (node (node (lf 2214780937) (lf 136347495432203) (lf 2214780937) (lf 2214780937)) (node (lf 7010591510958326464662) (lf 8412724198492798189612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716423) (lf 8486529214475047567450) (lf 16577716423) (lf 16577716423)) (node (lf 3260685) (lf 6789149499130388987926) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 981870486713958428) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608588390430) (lf 1053965465221333044) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862815) (lf 6493974564656153624584) (lf 140202833862815) (lf 140202833862815)) (node (lf 3506485) (lf 972865486348484640) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760605864921497911300) (lf 3539315) (lf 909828285167910968) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 136347495333928) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 9150639005135377612858) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711983305) (lf 7969687071156861091852) (lf 16711983305) (lf 16711983305))) (node (node (lf 5436219409) (lf 109955995041803) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 94562295382060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966972619) (lf 8486511190180933402696) (lf 14966972619) (lf 14966972619)) (node (lf 2089207) (lf 747678907372978196) (lf 2089207) (lf 2089207))) (node (node (lf 10330573028833030750228) (lf 1144024265575612488) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 35737953542185) (lf 1026920777309929524) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901717) (lf 9150639028225121796196) (lf 8120901717) (lf 8120901717)) (node (lf 3424537) (lf 7969885235038023893014) (lf 3424537) (lf 3424537))) (node (node (lf 35736342749213) (lf 9150422815860589019164) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356228129) (lf 9150422830154240180278) (lf 35738356228129) (lf 35738356228129)) (node (lf 53332287299617) (lf 6494001586253917896712) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195205) (lf 7969786163542802956324) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p36885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ce039847282ab01bc0aa408980da022205cc097017102de04b80b6817b025c05e408580da0212857c099215d068604c81a0833f02640cf41a581320692860c0532181210e02a8842a15301c485451ff83d61eae03787aaa3fb18a401b51fb8fba1f1e43a87c6a3f307340818097058a02da8fbc06f03d60552893c06f03d6449a8fac8210a1d1e260488788a3e707bc10ac60504291e260c88789052147c629085bc8f7b1adc39747898f7a1e223f9c8470fe520663fa88188f5b023c07882a9008a028a3a2c0190e8a1eb28f7c22723db0bbc8edc07123b547ae0f580e89abb357439b8cb08f731ee414850b7813642da8f4c2eb0d91479e036805301091dae39a8a14819b1dac0665143809e01b48a151e580a6432a8f1c05321e102060138021010147868b480a6a3bf125c042512782aa007c893408b80aa022a8eec47f0a19476e32c8266a3b3024c8ad514d900a1d3a3b2c0cd229a1d923a4c065012a1d248dd51d78352084a8eac8210bee14428e9c4152369097e12f80cca2730b4c89c51d1900e20564488814a39f026c16f80e8898b027426251cd80ca03343b2888f0e9e01fc003913ca3970c1c07451c98bee172a264c09d0991471e03882e101d14716242850aa387077c04881150676456a8dcd1b90991470601d80a68edb03343b6884710e21ac28dfc10b0d9946ee2748065082a46ea8dec065237711fc23247698ed203328dcc02901d11da63b4875300fd1dbe3b780cca36f14ec2ce51b58d0e12b28d9c765019946c61508300a27b44f412e4a8387a22a0a8d7c401060545662fc851084bf456412f47f190de1fc28d6c2a1061146ae3ba8786a28f006406691470e811efe42387bea17717e485d4801910220028d4c49908a9203e3fa880ea22b44548c35169a2d203328d3c22904911d9e3b380cca34b0e7c8a4c0cd2292063285dc4ed019a144485d8764a2ab089c8aa512d822e01bc89651a38ea61d72146c39f05194686049828c8f7b21bc3de519f85da0fda8cec06d00a2449a8cdc7110735466641587f50ec5465e3df88470ec11d1e3a3882a8e8b211c3a2519585c209928c9c7dd0f6721d43d9519181a603748af518f8e7a35da8c6c76d019920be449882ea3170c3c1925189861e0e928c3c30f064546160f983faa3071cec6c45133820644ca3d2c1010f4946060c39176a27f01bc0fb913ea2ff041c1095177861e45da3dcc0cd228e1ee23dbc88f0f6d45f639d8b36a2f7014c8775179844a192413047a991021ea23a9c8810ea543b6036805121d9456e03380cd22b605328bbc32322220e923f3c8970fcd1f3e66a873319ad1d6e3e7875aa2eb1ee43e7c7cf060145ce448875aa2e344d4180516f91221ee28acd1590f51458e0349162a2db07540d6916b819a02948b4c765111e1d628abc0f105520c023d2c097009e02da3a4c80f0e8f03343a4876e8e7f1e943d6873f0e8e1d3c4069156a2cf1da40665157a2ae01fa404c881101145963d688471019458e112825ca2c31d6c3e7c8910f9d457e0288080a2bb0144041477591021dd28adc77522b322043b447d38e8e1f4a8abc00908c944ce04b81c922651dc64478770a2ab0bb4038834904c9454e4378788a2a30bb41b2514f911e1e923c2c8910f09453639f88210a1920164478804a29703348a4c785228f22443b341a38132068a8a2c0d30611450e08080808f57045c0aa47778eee21bc3d542538136094a86bc09d21ad45063a387ac90c7224c431513f8696055289ec7ad019a1d1c3b6425385d20a6a125c24b0042094a89dc49b010d069e04c81a6a273089412d41a7823e069a89bc2ff226b03343e6888f0ec944ce02b80b6a26329ac3998a6ca25f034c06a83faa25b07dc0aa408780da021a895c023225300d41245127820e0202892c099034d0fd6281860687e70fd407183f2a24703941fb51218d7a1caa88fc4450a79444688887e6a23b1634389511b846208cc3745119815e139288bc1870369445644287d991261f62889c22d006d1f8e44b87e2a223225c3eb510f8a2a14ba1a0c30d04ae0d0243cc8790db520e63c98831910e20c23c0c6f70e551d2e3a587808e9b1d3441c85a6a21b16a41d2883f10961fb2885c82d2213225c41c510782160c22882d1010dd1440e3c987db910e1f6a880c031006618b287fc23705d60a6287ec2e9052d43ee1738298a1f312e426e50f7803e00cc22a50f584520ae414b50f38ac2156409450f180da042404050ef80da43b624f8086a1d7046c09d50b9884642e2874c09d09fa108c26450e7822e04ea872c7a5111e1f323f7c88f0fdd438e06b80e504294386039870308e5020e03681070105437e40590dd90de1dda86dc47321b3194432d86e8845b08ac11686e88ad31c0c2b4807309fa11ca86bc4ff09914356388859ca1a7041c868c1eb0425433e28380e8a19b1b74371856aa197041c864c06d0101210e083806d0936020a10ec88f1085085e10e80d3042d431e59b83c1189d431659a83c11899430e37b87128433038c10c50c180da042404250bf80da127404250bd900a42ee4478820a173027427e84c08adf15bc36f8568a16f0bac14d50b5845e0a5a859c4a50d19213e449884ea16312942d64895912e2252857c127034142b628e851f006d42ae18a83cb074542a611782e704d9429e12b83750505) (ReplayFast.packedGroup 6 0x4b763ed918aa5b718c422ec84b10c9114e229802308b94b6602d84db083a115296bc30d13571f8419143a7874e26aa96ac51b0a7d4b4e25c9284a5a320bc42786310daa14b2967c51b0a854b362258542a5971c1c2b852c98e0e0d8a963c5190a814b1628c853ea58721843e152c18896190295fd1112315472e30e8698934b06642dc4995812202549548515131b20ec418852e92a30ba41fb48af8272150a44fc6210c3e00da346c51b0b6d16b618291ca874f0e9c346883c874f024404a83a70a26227c2d6898c913f14841d3c3a7115e26944ca85d9113e023495e89510e514af636086bf130f269c305492d8d8203a21d3c9a5132a176430581fd074e254439643a7879226944ca85d9130e26342dc8091011e024c0db83af0f1e24b43f383a6934f084410780e892a31bdc4d3873b12a14aee3cb92b9826a06e295bc7cb0561261e4d289950122025495485ab130e4ad62e092b38b12181a958c7e70f1d4abe149869a87530c3c1d452ad84520a62484c09501264aaa478c091011e081c0db468d8d1a242447852ab8c2a1a3a346c093011e1f1c15782f310ce1a324d2c73d12a11a3604a80930d9a1a8c34689a50d6e26ae4d5873712a12426048808f01260f141e088af125a242418783a90fda1e5c09781b8a55314542d6518585d20eec8c247318dfe1cc2953c069101a20248a09167001e0972952c09509ea204a951c097020603a2950c01f04914a7e02d80b887c30e7c1f0529d898a132420e84e4a53701741275299a2e6201a8a6c465229a01fa1edc2cf08020f6a94bc6230d314a5602780b8a527047c8fb45e18bc24a4629085b6a51f07c408f819ea51b16c4857528b8dfe1caa944c109217f015485f528783e20552942c5210ba216da941c11903d206f40cf528181e6011c26980a6a2f3067c0d181270b6d1de68bc8778a2eb0a8c8ba51fd83d6086a7c1c62b23f93b36766815902e63e0a766cecd02ce3cd291ed23d042549fe3808728a4fb17643034425884e1094374527b81260b543dc876f002e49e64078462a34b024c16a91a48f73024c16a839f0f7149de8b78290a4eb146429e52738d7e1ca2938c2e3061149be1719106a4db14542d3526b82164342934d1fb0559499e2478472a4cb13b4409526380de07dc0745261806204ea92fc6ff0bb21cb292ec67b0735496e0fc8154a4b30f041f852578d8a1ca292ac1cb0425494e1e18212a4a344fc927c01f219149360fb82e306960fc2925c6b70d3949261e183f6a3bb0b4c112809300d2459c8c687a90f7e4772923c2e5061147ae03791eaa48b038c10952438c2618da920c59f032148fe0fd83f0a47b0f1418450cf83f6433a91dc58b0a32447a91cc5ff0a1548de2088462a46b1ae407452338fea1ab2918c41f08b148be1ad83530dd1433e17890cea45b187434f522b8c7a1ba2914c30f0745489e26980a4a44b0cb41f85197854a465a911c7110731488601a824ea43f19ec125521d865a0e5290dc03508ad4866409876f0e9e203c03f92178012118a90ac8470d5d481690283f0a3bb096c8ee8290a4270e740c65211845a0942907c75300fd4836282920b883611ca904c7430fad481e1f983f10dfe48161788728a3eb204c8fa5203882211928fcc6ff0e514786410850aa3bf1c9c17883f8a3bb0cb48e9c39d07e1465e0519197051d47168bc8754a2eb0b2c1119175051d107e210841f0dd1470e0f08812a383073410951bd8dfe46d62ec8728a367014486451af892e479a8bcc7d3060145b602c91f8a2cb1c1c1b04367839a02da1afc35f0dc20d9a8afd16508c9456604791e0a27b01a489e425f80d2097a86dc0ef22d9225e03990da912703fc8ee474989e21d2239fc06b0e7d15a62b4856a851b024c146489181f24712447c4ed22b1221e16791ae910302548da487f812a474a43ec2d9238521e6035917890eb01cc8ef487389d646f2438c08f238101fe032807e831b02440c6425b80d2096a053c08f014d0a3e049828e831f02440c7419181220642232c06b08c9028e04780a289530254254446380d6118a234c06b08d1119e035846684c301a4130425d80d209720a6c0670299129e04a84a68957025425540a5811e0292054c08f01510a460498290895b0254256486f80de457a42ec88710f12146443885c8eff221c3bf484b910e21423c8c8930f21006644080188f4722043d14813911e46ca3fdc88f10251fe63fd87f88fc31fec3f047cb8ff61f2a3dac7fb0f691e663fd87988f071fec3c1483f909620fa41ac84b10692076425881c9023212c408479790961e5a433c87510cd217e43a885e90a721d44294743912e1d0a430c89710c1216644b88588feb1fd443948498fea2122415c7f51055200e3fa8802908f211c438484590de21123cec86f0f391d0644887408fff22443ff47a191221e8236dc87f0db521ee43e86da90ef21ec36d474390ee1b6a00cc74300311d063a08018a4030e7c0ef82d507b544e60349138a32b01c48ca511d8df2447287fc09b21fd43ee04d90faa1fb026c87e50eb80ba43aa87ac09b21e9130604e84c0817f025c05f40bb812e02ea132c07104c9130e04e84c2898f0274263426d80e209b2134c07104d1099e038826684d701c4135429f81360a7a14bc09b052d0a6604d82988537026c14d50b5813642d214ec09b0539)) (q (ReplayFast.packedGroup 6 0x247e45b891f0df61a044b5491fa882390433c94090bfa247a720d4412812037c06e80d100e601b400d80270cf6093ca21847d0912388c7208df70e1e50541378e1506121b2c92c8780a88350243409441288717f44b8494991ee09044a4502580e601c40368e031fd33fa413e9024a88301cc038806d08fa1224701502780e201b47028feb04fa409aa1ec241286550de13782731c3550ce4d592e492d7260c4b5541581c20374039806f286617baa04c67b01ba034410d86f9282a01b400d8027049e50dca1e8f5b1c8609cca044f5b80de01b47ad8dfd02be3edaa1fcda302ba36f2466c983119950f6a1c868112d550ee6e0815d1b4d50e637c8982a86f006c0128fbf1d8a260c0a04fbf80e201bc0368e071ec6057c7df4ec580e201bc03694371b7e05cc762543780e201b40b3815d1b4950d6038806f00da37b40b38f4e930701cc03785190ad925ae4b5857d0af225c24b5c9830b0625aa48fc91f04ae264a466c8d10af22332a19c5210ad950be6dd81691bc150aea13942b285e36a4a18c1611b3950be037806d02da50b60ab8dc2a85701bca13806d1b7636840ad8de0a853009400d8140a84f509c0bb815f02d63b1aa13d4271dc60594760542782b205c47a3542584c21ddc0a6542382e205647b84fd382be3f4aa10c971041624d2a0fc15f02d63b3aa0ac7112829507615a8308a8374d7c8c554158d025052a0cc0dd01a2086aa0ad11d2829505e039806f00da3dbc711815f1f95505645b807300e201b4014801b004e19ec22c824f20ee40cc713906d201211ec13988c6a82701c40368e01204609f47f2541184ee09cc7fb48b7a82223041c088b6a8230e2c1c288f6a81f01c4a07828104fe3f8aa07c07100da37fc13d8deca81b006c013824ea81725c439e8934a813234439e88c0a80f19ec1275405893e0222a01d0c9004209921edc1d907b55006166913c8e7f1cfc12e53ff8dc61b9c11c53fd853e0f0414c53fb882211e423153f984424fde16d825ca7eb14f40a053f38a16483e9078824a79f013c9e7513b80aa44ea9f8c50508e54fbe32f9336a7db039406b821aa7d7035c06a87270d914fa626d93e7883a13029f2c7010e554f8e16880f122cd16c62d89124a7c3446c13253df8b4606429eec1dd022a05329edc06703ca46329ecc52308561ba29ebc2d304c14f560e18144a7a7078c0a653d1896217829e7c101010948ce14792330f814dd69ba86aca79b0e2c1c08a7ea7971404348842b09854f262ec92b2a78f219c344483d90ce20f29e2d29d09c14f0e43087d6a7831f84446870aa77f4efc0978133145d4efe4f1813117894ef60388267005a03a29ddc6150c3234929dcc6bd276f1bf439453b58a324ece38386e8a7630144043511f8b32447a193c4350a6620cc41b88530fc218dc36b8326a75f10d49d6c6150c614eae36886d326c54ea629085b725be15c29d3c4330c614e9625c84e289ab184c31884d5103b207442a53a38e0e159a9d0c61525b74b6c344539f8c2a4e7642688610d114e6e11f82fb05654e6602d80bea72f3804816847b205d4e5681090310d0e40e29c9c615272318cc4d5c9ab10ad3f9e1988fe6a2431bf4890538f847e18e29c6c2d310254e2e20a9146a71316449a4487b90f64e1e41a852ca70b090c8c34ed79dc63b5c0d68e52a7071a8c39553818b2a14f29bfc63326fb214c3ee537b861a04bc1925379861a0c929bbc58925894dd6423918ca6e73b7c0d68e4aa6e3027404b84e0a6df08fc9a9536d813a02642e985baa6d71854145868aa6d31634962535d813a02649ae53678c2a0a2c252868ea6cb14542bc813326c714bc9b0c32526bf1f8441b535d8a3616f29adc5c10e594d6632786e88fd7219c3f5535790a618c29aac23f25c94d4e30a8632a6a314842f185bea69f027404d924a9d773c740d78ebaa69b176430449478e72251a9a5c09d013247c24cdc9610e7a266a9a4c6f90e2539f60d881ab1cf94d1e35b86cc9d1b06bc74653458dfe1cb29a1c2e7045e099a9a0c2e1266d4cfe02d80ba958f2b4c5638433156d4cf63f383a2a67708d411b86e8a673024c165918ca66f089c1335335838e0af405f52678836499a999c64908cd4cc697184c8a65f02542798812a65b0b640f39166a65709cc1108246a6530d4c0aa53278be61732992c1f30776067a991c10b264307b4074531f82164c760f780e8a6370b7c15a931984520a5a98bc11503ba456a987c06f261d269629089a4a62b185431b5313899e133472b51b587321be48da81ed24a54c4672f81671c894c3e039856ea61b1414394530b82063972984c54d084e1ca43308472a60f0cb41c953058076133c05253038b46129a980c05d02814bfe3ac80a2a5fb19ac13651b583da0fc48da80d504354a968a9875f014906360ee811503191d6e022875a8f6f0b8c1f8400b89ea1a1c16b80f3099e02943ac87b70ff612a4255800b002e4a940c58290a5f7026c17480e8a5f31a6c87452f78222045472352f580c200da8dac3f107e60bc48da52f38c4a1c1437452f18596088c151828e8eb7133c154875b014d4bbe07380d704ce008404252df89fa4b7a976c1f307760ba41f852eb8b12163c22a52e9820a02ea973c25706ea40aa972c6130c654b8e29085b8828b04640cf413f828a007c09f52e1907206e296fc42308e5) (q (ReplayFast.packedGroup 6 0x15c220bc2a9014d0ce619f8149067201cc78f84170832505c7eb441983fa1704305441780e601bc7bc941902be36da19fc41708fe11ec0a4833f1e45105e23f847b0292227419c85c108ea106420b8f22883301bc7b694192891105e039806f0e22167429b85710e0e0e5a19fd0991139052619c85c100e601bc44e84750052006c0a484550a6a15c4383922328a9052644e8dad029109660af8e488293105c19c833f09ee01c403784191d9e3bfc0f284611cba136c79984151b5e3c2c04a82cd04ee03dc031916700f220240a48469002609648ad4daf81be0344161c2c306111186265803b01da118478580711dfe037c068806306121b2c1508f3b05b64562230c0ed007601c477f80630036009c13b82cd08c2456477a82a10c7e093220cc06d1b65105e19c833f09ee515444e847508fe106422584170be2435220bc06d1b5e105c0378d9d03ca132c06f80dd01a2018c8fa80fd01fe368491e8da69b5f023c04a8d8b09b636c220cc33f08fe227419c84cb09ee11d4014801b08b21064036841700de36740f280e100c636bc6d080fd0a1e208410e932f102617246d8808f0b3e4fa46c54daf8b12506220cc33f00da11fc19c80dd01a217c42fc8418867f515444e833900e6516c795833f0be217e4a0c8ee6867f01cc0368daf1e121c440378ecb03ca13b407c80711dfa11d4031802900360cfca2e91670ede1ea4415921d08ae132c287521d8c7e3bcc13982211e53487412d433f80e601b46d7806f1d960cfc2cf807300da36bc784806f1d96079427680f900c63ca4a31c76f28c321242e4545f8382084a798c22104b53ca606880730036023c04a80911cb23ca476c81bf09b602e2784c07100e63bf416682db1e121b2c798545d81c201cc04780951cb24fa4794545b9b5a2272a2cc8370fc20caaa2ac89d00e601b4a2a853b28af36a4789847f1e29515644e94551b5a3c52a2ad45500da11fca148da8a8ab22740398dad1e25507e3708570913b227419c499d891241da44ec5c1261d0ce619c889d133a507aa29c225227951461219447865651069be8638a2c70b4c8b1542185e609dc812541f8c1e505e012801b039604eaa05c2a922e1118616682210552456405384610eba1ea412e509d84de50027ecc02500360f1409d499d867226747ec909d08ee01b48cd8dad1c41428e06f80d1061142764ce806d2336389a84cc58928513f66036899d1ef701cc8cd8e22933b2274039806f133a121423d90a31efa18140af8fda933b0ce44ce889c9e733f3c23f8fca9b6f3f5c23f8fd89b5b14eca14499d804a006c4ce853b02812676039806f133a11fc84c8f790c0a511a4ced09d1ef618140af8fd8913b2274466833908ea46dca05899d1b5a01b46db8f2f9c4211dc7134db7919a0e6a44ec89d28520ce24cecdb7133936e639d8996933b2334039806d0736388a44ed40b119a265ca0b873313390ce644e833900e601b46d78db7a81636b244ec33900e601b46d78f2b09123cb4797806f1d96181419fc15f1dcd0ce619c940b067e11ec23f889d1e4536b603e88d0913b227477a89938c7e503244ec0711dfe09cc468433f8672120423f833e91070f0c0d0433f9e7201bc79b8605283e3ba219cc06d067223342c89452867301b46db940b00da514403680711b4a01bc6ce8db50a8e153c19c85d90ba251546d08db303ae03f427584172882367c048811510fa456c6d5832d28410ce603680711b4a01bc6ce847500c622744cb8db31b5a13ac4419457067236e419f86430d96369c03680711b4a2344341826f0c7e368a19fc89d067e264aa2bc0dd01a201b407e8418910701bc0368d9d01ba03440eb84198436368219fc06d082e01c46d2806f1b3a018c19c833f1b720c2c9ac441780da01c46d282db059a36e43658da6867f459c4048469002a106420b915b067e220a19cc64905b6459c4048469002a106420b915b067e0ce4441c70b0e86220aa2ac60528a736d4a28c47d1b65502e2f8940aa89f1b8c36e856c82930b34031918d2282052412d50db8122436a7b4c15f1ed1513680f82732081512e3ec832aa893057c7e44f8d88f641b2744d4491f1a06bc7445449836206ac73c544782be3f5a7a5c07300de3d2c0ac8ee6a59b1464966544589721a62a21c415094d510606e8025034250ae1e19124a843037c06e83f8a82f1bfc4c1540b919a373639c873d12b9363e12091869b1b36346d08d8b035a367a6c6cd8d1b1e06bc6e64d8d836206ac6c65409848618e24b5c0dd01a2086c720489b80da023c04a889b1b32136c71248cd81ba03440369409119a1c44a0588b712d6086ca0b847f08ee388429d8e40a82f1c44a0b496b88ea01cc036802900365084711896b1eb5508623a806d0052006c23f847712d63882a0acf5b1c4522f61c588bca8171a04a05514d802e001c8a654078c2618c292cc4851ef13d6e23f848520d136b60398dad08fe121478f4dad80e601b46d784771b593906037806d285505260a58149228d25ae33d8458923f4a6405248cd9c8225ac466891f01ba034410d801b004e3efc13994071eb539064b588cd01ba0344036821b1bd61a04a10496b919a502406e80d1043625ac06e80d1043601b46f5806f1b96009400d81571b6a50e40a0496b80e601bc23f8f7f02be3f7248fc681118d233648f86f91199) (ReplayFast.packedGroup 6 0x14baa60d3d9099152fe3888de0a97b1854a2454bb8702335aa5cc37f06da2a4aa5bc42900661be42b893d9062e0552a5ac037063e52ce29286e8a2171454954910b0a5952c63998a14a95f14940a892caa95b03fc3b24af786fe0e0c57b54ab8caa47a2a54c5010d99529e071821aa94b529439b873d1add529666687351979528e39b873b19014446627873518890ea61d49111230d5286a508d458e6e1cf46a254a1994a527e39a8caea93b1cdc5ca547b845219025f1d47b17c61cdc5cc5493a926463e39b918ea927524c660549b8b36181aa4cc73d0e7635d25efcb9f0e7a2f7aa4bc36d26f1525622384e4a9271cd466b549186e64de2a47c6d706494b761b592dca91b1f6c192548b83d203a2a44cd430e763292a43c73b1981117622e8632a90b0dcc6075459a8b214caa41c2070369520639e8739195951fe3998caca8fb1ccc666547b8e7a1cd45d15479845e0b9c14f54778dee1cb2a3ac6710d9151ce366867723d151c63998ba2a7e703e49f953098aa64c228cbc0f1232d46960ef91a48f73077c3dc4ecb81f63b2aa37c10701114f8e04793e289ab10cc26a541381fe0c0a996c06926594c9e276932687c30b541f0489389de224a3a4c0f90e914c5e3729316882f011420b540fa81e504aa08c27928214f7e0f093dea79b0e3c9e6533389f24cca913c0f3244d4c8e1719322851b0b54146488f81fa223a443c0fb110d220627a888090ff13c443f487985ae21e2975c23125d540960309024894f13a425349e383ea278aa36c1f51c19371e0218dc6a5fb0bbc97e51df83f6477a943c11f250d49460849250a8d7042443a487181da21c2a34c649074d16c60fa85b09e97194c7a54db985d236e2a1cc58d28714a360fa928ca1ff1a4c87f50b585ce42d2a33c41d0a855196324873e9ff73fec05d80bf01ae066426252cf8122024c1d44ffb8046015c96784c69c2f035406b8299006a130a6fcce171bf209dc7fd4e1784de09cc70b545d84860ac2a2dc5950c0d06660cc8f84a56f089c13249099212090c95b88688f8b508c3e25455862e0d82a24c2410c6522d612088b4a847212c3195421a74647faa0cc58b0a79505e1e493e4a7ef0b8413553d7847e0a14972938d909e1ec2995c031077e446c1e1852103414c5e1df83c121fd0b0e08282c286cf040c1b352eb868a09a294ac22704d149fe40992598022118a91ec0f70e7d453637383648e7f453439f52258a0e07ec39385eea43b08949eb51c18dfe14842f18566a28f178c97150fb80ba050a75dc43726293a3675d8faa86730ce47468f9082eb05d46ce50f5871e0e245c850d5886e10d455a45b1824e16c284ec22105b2096a84cc1012529409615a8fe98c7e08a41264fd780fa2be27c2c51b0b7105160fa81449f0303cc27791589eff1ba420f8f7d8c4e00da253c413099a129a7bdc65727e13de611790fa9dff3fa413b8efe9eef041ca024f6787ee49fc1f849e389fe16cc2f749d1823e44fa4e2c629096e1a624dbc9b7138a272c12089d0938b08f411f89e2936f26dc4e2824313713d86085923c9eb3045c1a381549e971b74371911b1e770b841334f2f80b602da795cdb502ca3b42794c48309a6011c07984eb08224fec40388090ffe209421c85790a153c26048811503ba451a0a4c1092809012632493f6807b01bc01e814900923c24240847f1f093c7e0b58f4c9e1301bc0368dcb08fa3722765c1b11e753a8e2ec93b89cff14542964e6f844242720a4c1490093466c0244e0d8b6606826dcc3ad21e936be12486409b5b0cb49764d9b811e02547514339836206ac73f4149829205640a4815d0671264e1e08308867300f4036814902ae37ac72180dd01a2084c0d484eb00e201b4703811101be03740318027039a07041e283c31b36376414b808f01e6077470682d3234a4c5c9128e34809305240368049067205640ae8e288673012401e806f00da370c2408f7280930524036803d00de01246e1847f284501260a4815900920ce244dc60504350126024806d029205640958e41007a03740688e2709d625ac10986051c5607944c984cb113606a4038806d1c02037c0318027039a0f141e18d99052e03cc0528dad1c15264e014801b25d50126036814902b204ac7208043009236648b68df2807b0524039806f1b5e00f43d1c1591edd00f601e81491b5e0564039806f02e63dfa01ecf2b029236bc6dc8f1f007a01cc037871113263c240ac807b1efa3d9c7ac8ecb1eee39bc037807300e205647b0803d01a2018c04782a91e5206a409791f326563e043d184ed26593ca611082cd1e761d743d48f289d9701bc03980711ec2264c7ac8221059a03740688f2f04260cb40d4825b0f4e45cc79d8e6f9d9639ba79dc2a901453cbe06f80dd01a2494c1f84f2b9b5e05240ac807300de49647be4f1f81be0374068923c9d97037406891c09b730524765812b1e9636ba4a1cdb912853c26a108073204a3bfe1398ff89dfb006c01382489d9736bc0b581489b8f06c407780a49b5f0524036807300de371c6d7815d1c7d379606e802503820ebc0cf4daf80da3dea6d6d38d0eb122762ce85378a32150a19fcde51bd211dc6f3433980e601b429b414986720524039806d067e14de7978e22867f466c44e43398672121419f80731e5601bc0398f7d02be505c7ed44618e06)))) (q (q (ReplayFast.packedGroup 6 0x1b6c3a1881b144a274c52789f11492284421b82430c260c341b689ab0c6d206e1e195110946206c5148a0d1426273450286150dee090c3948ebb0d464e72514d5110786206c514813316cd28a61e18ef11495206e39d8a0d139a281469389ea8e870f0c4ed873b1de2279a36dc71727720f042518a290e861b6c64e8b331992333c21b82430142184c26bc4d7103a18da36dc4a3161204d478d86db086e206c7788b6e8db754449dc8c1f1a5634bc18694970dea184ca3b87e10db6144c74e4f1b9de235fa584cb090e76327459984371037028440d4b098e7633223a1c3c10e2e28a409a95112a1a128c584874316ce3c6c30a8c9f18062c9c37b830d04861ca419486a320334f1c3ee4b67aa1a2d9c78dc4371a6220cc2998e958ae64702698c85327592d9e30a951109462d9c1218d312a721bdc2618729085210ac35186e90d120c2c4328d818fb60ca2698cc212a3a0c341b683230fba219c3448bbb8d4646f25b3cef1168d1d0e2518717277254441e08a29026a2c245dd8b6701420eac09a95471af630d430c86f5061a1d0c9bc4b6796d22d9c69886f70c3236025ddd3bb1a522eec37b8d819b021f72698cb15292e2cba5ddcc1d292e3262584c13527721cec5848615177610dc40d80a1161e52449be93ac9777300c593949104864dfa584c13518162cbc64c8cc7061a1bc4a4880a10c321d0e3eb87df0e861e5caa64a29a772128c5148bbb16122f945f584370142184ca8b4a29894634c474a8f1b086e40640508a28a0333bc45854f1b977a3bc6a9c9477098610a474ec3af0b713a565f383abaa721bdca3b84c3085210ac1d586e89b03219c39486a30d1134c639d8b9317362bfc05084371453135c40e93ac8e2f0f0c38b8a29177f28d439b8a0694531c5c68e8717145235545df8bc894531c5c5148d1d8cf651fa514c717169228a45dfc73707860f045949539192a329c26180a1048600d40118429017e09442dc8e9d075e1c6c74a4a298e2e128c1e08a29169234746ab8b551a960284121868119e210cca919314969352745e64a298e1251fa40fc243061a0dcc9c8471787862d2438b8a550e6e284238bc3c12a8a0f041e18b49177e34c44eb84a31452207c39b8a0d0c2a090c21b95391d76130c426803500461074430825120321c5c344481faa1a295c50a95390e7a130c40f8a46945328a439b8a0493af275c39b89cc9a630f0ca584d2784860c341b989ab1d752efe4f48b9f8e6e276a5a4cbbf169219ec3e74b4987822efc5cf81350352128c5a48bf3014234c439b8d27199134c66c08d27886e206a5f9cb710e6e2cca5a4c3c11692349c7788d30973f2fcc39b8b9e977f0f04aa283c1177e553c39b8f1b0946552c09a81a92aa20284a92881b08625294665949b1915554639b8c991de3090ca8a83c12a72130c01a80230852050c12885b91df20ebc38d8ef0aa9f3c6c25183c1177e552caa780a12a4a206c6c184311a1a526ca52554faa1a34cc65095390e7a130c40f8d229e4f09045324f1b87822efc251954b169204d40d4954f0e6e2cbc21b9515078254e42618023085210740a185b91e4e0ebc38d8f1aaa9f0f04a868b73166e1cf45b295390986207e21494d2903704d426b881b103e20c43cc85312a9b4ae428981850b712d265a48737164d552e39d873322fa32840508ccd2a4b090c21b9524a577061495d87deaa93214c319517d8e6645f2aa3cc3506da332a5dfc3c1177e55166d79539098536be01a80231b5d54e607380d72a71550e30c86a50d112efe1e084a32a8218545df84372a860284a8b5543961a1cdc57f4bbf977e1cdc5c9554197361cdc5f4551789ae545c40d553f848602841584a438e6a290aa9eca4d0e6a28faa9dc7e1065154e618494a89b5f10ac20e8daeaa6f190433e8454915300f44545535aa3e54ce39c873b141554c6a8d94b18e7652c2a97c241156154b642a88570fc220d4a948328aa570904559548587065212a94c6d90a61549e41a8532aa4b3aeca91c81d09ad548639b9497186153b61b78ab0a90f53b439c9486aa3f291439e8a12aa3b327c39e8d20aa37295c39b8a12aa33327c39b8d32aa2f212c31855158a5206742dc551384824b9226ac50909a954461f3950f8e021cb2a86c42309fa130aa85c67b29e55426109860a921b1cec486550785e21b32a82c73d0e6a2592a81c4010e3a2592a10d4210add540637f86e8a9ff1c0c3375467813a00dc09d9466a9fb081450654fb81ca0fe24d6c023083a26b2457c44d115d26b62a18119027525e6941860892ab1114a7d81190a85242e4858955135a25e41c1803ca9f7111409d8542a9f35204a44c7370e6632e2a40ccbb0e7635a2a3fd4810e6e51faa40ccaf0e76355a8c1d48129111f3e3e78737230553cea7994f78e721ceca7ac733198953cea7987370e7a35e2a79ccd90e6a330aa78c67b294953be3408d04a9db335439e8d74a9d353a4a75c73b28e153a65fa873717415396a7294e78e721cec5cc54e597c21cf45d054e397e2538639d8b9ea9bf0ba40f983f6a9bb00cc0118140a9b7008c12754d980624492070c02901c1535e36c832281c3038426454d58b5a1b32a69c59129a31be42b354cf906a2152a65c50105d6532aa66c6fd0cdd532e14f8035099153260f8811f0341531e44294c58fb220bc19294c38db2) (ReplayFast.packedGroup 6 0x295430581fd042604bc1c0810b036a1b343c987950d461f6c433948f0d11549e2518be72a4e53948dfc615237e182aa9ec7030dd14b6e3a19314a37f084c08581030d9a1394351842d25b5307e1e083ab033254f460f8d4d2961307e28d81990b72066c251873b183e1ccc6a694f3166e182c22e82130d4646fa60fc733199a4ee4a888bbf0d4604bc60f553d87561cec39c92b31731255622289550a86015c2725527a9ca00a6a8484c3006a00a40119466aa13035ca84549d885a04ac2a14d79a6fe0caa6bbcd792a8635c26aac7051efd289628d806100ba150a1d5ca251aaa0eac1e08cab293a35daa91c73b195552de9c682829aab0f046aa8a2507565274a9c84c921d25284a3b83eb296d52ee69e8b4d26aa2b42a3dc3170df61ba2a3ad47b0531508e11e8ad29aab28941d594232a46355465694bb144a54449dc83c128e935561d594bb2846548ca888a250782355439d8d4916a64f1e12193c726a5549639d873d1a85548e512947eaa430bcc366551b862e0efaa11ca2528454ebe39d8bcaa70f10d49d7938710a9545e12b8efaa7770f04aa24b658486090452e4a2587562894a8890e90dfe1cb493983eb099200cc21493ba94ab35b439e8cca94871ce439d8cbc944b0eac9688a2516ca29541e18a4294ab0f0c52a550d826614baa3dc62128f528961d58a2525a30f04a4e4a25a5a22d941d584a307860f0433d8a24aa170dbc1914a25aa7a185434089b70c66215441a950b0e6a2892a85ca47147a288428a94ef8aea10d429654bb878234aa968cb65078654c277ccd830e6e332a77ac06108b13bc621b92d09a6334c4419852c96cb0f045b283ab293a524a75dc68119e52d961e083ab16ca34ae6d7953909912d961e094bb026a0eac5b287370e6a5274a5294f3165a18541218ebb06523bc418686fb18112d961e094bb075606a4a9c84c9006a00cc01182510286527409a94a516ca090c77c8ef50bee34ac6624b65966e1cf45b254c381ae039c184549b8992526c94e54bb87560f045f1949daa725272a5cc3c12a715276264929d0c16526e0118366a8eb1cec5948ca719523014121830d06e650caa11cbcb0e762e529e3d37d13e14eee0aa8570a73b15f41935361a6c214ca95dc1352a5a4c52904c1332a4e21528cac4372759431e1208a6ca03300848ca4e9d886e18c26bbc73d1a81117630a824308b9355639d8c2687570eac6a6c6ff228e34761d7872c993b1f7442992e4984b1bd41869209292d307e6658cc7181618645f9d01929212efe39787290dbe3a725a4c45f0c950eae1d58b4907862efa5a4c3ab1a3a0eac1e084a328fe2d245f98caf1652329c60f8caa97e71cdc5f94c1f84864d4c426867510c2550c6544bf39aaa2d546a58243025e0e043a1935296a30c341914743a6fa0caa1d5c74307560f0ca58867b2a350eae1d58743096206a45a8860b17e64b8c0cd821297e7035408594750d992d46a85874293af14849d1474387821d0c1e18bf3141a52c44eb8b5113b52fce3a183c30ed6181c39d87370b22295a3b5cb710ed6282a5b8c7370e7a291a5a8c2431422128c9a9884d10c2284c50a86752a86283a58dc10b248a0c22512c6150cea18cc520884d10c2550a3a1c3ab0782289409a87431636307c5f9824316a2335455794932936181c6128c8e96a3463c39b87cf2936181c68b857329760c9a58dc73b0e661ce46668b711aee090c303860b0ae607f41c48d46949f530c194474387820eac512813516a2307c3a18b1b193a090c6a686070c1615cc0fe8a4f0a6614bc21685130db213942dc8329013e4aea6a6c1351d760ca41868c130e6a302264ecc9d0c0e164459a4c9d873a431c39a8b2c96371cdc39e8b1b04863274303860b0ae607f4a5c8d46993b1cf439b813529e654843ee8853262a10d4a774b1b826a2c6c5b98b65292e526c3ef8607167e20d42b984350a651d0e30a81350e8632741218d4d0df64dfc7784f1b8cee3222778c32b06520dac36c87130ae614bca6786329d7718549bf4d4da9e6181c305857303fa293c29984350b1e3242527c833106e214c3cc8a4f2629351e09a832b28b21f7c216879709ca027c0dd4c9d826a0e7459a90c714ba1cd41208b2d2936181c5928c258ae60e1419347438e6e1cf46128243193a1d0c695c24315d60dfc19587dd10a64c549aa84351ae619dc6824c9d8e6e53cc3038c9d1a4f0dfc57c4c9d8ae60c9c2c78d18984b2dcc5b2949b14da181c59f837f048215cc1934c1f983e333439a8ccb0e8632f260fc737294a1d0c6c14b6796d61cdc5974b51826a1cec3998ccd16a22cdc1218b6688bb11743444b678c2a04d49bf949106560e1c5494b518c2a1ccc39d870909622cdc1219423062e185404e84a30f262194955868905121a8ca7989630c161b340fe9323036a06141df4b09906e1e0c0c14a4f837610b404f84e4945320dc3c1817e944b53a45f187438b22181a38bc2430c32206a36dc6f70e510eae1e087172a8a1b6ca8893b90e860eac5a88d4d184a351c65589ab8486184c40dd37f13e10eaea8883ab194e2ca46028243061a26ac3ee832306de2a921d5d5110e760eac40d824313561f744f88ef1184d27c6186836d064526ae30a954890373bc45a943ab875635223a1c3c10e2e551436d8b950e760eac5e546db87821c5c1e195112772)) (q (ReplayFast.packedGroup 6 0x30445d08ab1195a04cca8b5581ab024f341c28ab0abb32b541bf8bcaabaf0f4c1e88bfeabab32e42e18cc2aba7274c537837714e1574608d811d0dd1573e0f683f6ab9b0c3c1868bfaab97086c0e855c987360d7aa48d49119860e1c55455c797c229e41c68b988f7308943dc55c595d2095c6b855c380de03741fb835eab07560ca84c3892a114a7629384c2895f138494e84af21ad5706a208322ab7f15b492d8566ab7b56a459b48e9807a23a2addd19d094156e639b8bf4ab6f035406983f8ab6b2db41218becab67090c1208a6aab633fbc8078687200d56be30a8688ab5b37cc7aa815f1f6525f601e897cab574b4438555a9861a5592ad3c8850e15565e21b959694c30904530432782660c9aad2d35f1cfd143e8cc850eab472cd439b8b72ab433464acfc7371921533ea678e7eab3b0e4c9c4559baace0acaaccd3552ace4e6aacbc43519c15656219938eab271c447b6559187d21b0439550b1a57a1ca249ac03d126920f641e90b0aae755cc191558f8d1220f42d54f7d8e061ba4312c6251ef9563621f8542ab17018422b80350499562636c85a89a4f349c66c55438b82550aac3ccb906fe2b82ac2c07d1be5560e4d69581a79a2e82abfc58b258955f68cc850aaaf71fec3ac55798e7a2cd2abbc0ff05a245c29b1c51526c555d69af8530a18f090c8635363826615f49b149f1848610cc4f85573a6fa4c524f8c9f10fba214ca0453918dee1c4c1b59390aae3215c3da90a6a99f533c98a474d8e9a2132809c4a5202555be03e8286a73b04cc9ce51b9813a46e26c0c2411b01122e03e848b271d431e8638b0caadb090c17d82aca5b716341d792c5085a04ac96d49d38702274aab5c6150d1555a612182b123f60caaab3c7cb10ad55961219392a7af095c9eb5547886a551aab1c7d90ef9558612b864caabf1404a60555d907a1a22aadc30d06e24d92aa3d5472a4d20461218b5089172154408848aaab3325c39b8d22aaaf1cec64b555580ae0502aa9c58319dd554635185c10db5553e35183c90f0155362919500aa9713fc26255498a461ba2aa3c83b106239faa85c30d047a542aaa2c4ff0985550e3518728aa4f14542d4551f8a2a42c2a8ac021006a11524d2c5e3134954261be8a6f071a2dd2a76c5790afa340aa68cca50b02321287ad0f517620e0464854b987060e1c552549187060dfc5745485807a23f24d6c389070226b2968c6ed0de21bbc61c4d2b898a347627f85010db530ce5d1838d15012c5e28c950094930c7418f803693a70dc41c28a84935b53b460849ab85be0a624aac3930e25242e2258869883a130a22ec31d0c421ba2204c23d06450ebe28c858d0a790eae11682488333146422e4029805226b41d5402987560ebc01485970c0d00a61d583af0782146c2dc819b2a2a0664204809d10d200a44aa860b0c0e242c1d9857304260354081810b09ca1b34216844b089a34ac36495111a3a1baca7189ab290a1c2c442884f0fb22c5c524940913a52c5e619940925a22c5a619cc3325a304bca484d2b8caa3dfa1d7cd2b0756146c2dc8409075e51dca494d2b8812521a5b7c3c11b5d26ae6bf8cd516de36144d58c3a88130eac20489ad81c20f0ca5c8d2b099110261d5851b0b7210240cc89ad223f52e42614409881219d41d584090a36447c96f845c9e4f090c793445d8b1a5342204c40925a21172a4ecab128cf1cf45744d2b8852008c019803528cd207e30c8d7a88bb5394204881f29e60f0469584a32a2229541ce949d0e7a431422e86a323f152766618b63278e30baa4dcd5b0e7a32e2a47c033004604eaa41c7050c4e1ba29ddc057020a02da8dfc07d0305207e40f840925a253925f9c6e30dbe2fca6c0c24314c5207e20492d1103e0f0ca994c1f862e4ed25f9c2630cdd207e0d48409103e0f045f9481f983e1854a79951107821cec39c8b2d103e30226bbc0e50341307e20483c103522fcc6958a4297e7182ca4d886981ca542226bc2410fb6212c194949d0c6d102626b93bb17e6135c1d5851b0b7206140cc84a30896150c338812b08122e844f38bed078218648df8be129061e5443395430d12307c5fa440987562fcc26b83c10896146c2a18199094646fc4348409177f1cf452248698896146c2a191bf025619c42dc8cd10c3253cc5df8d1d2a221a8c36e8c110d124b04186886504763602204c44b0a36150c8df812b0b720614251873d0ce22d8ca478d7710ca21a43ed8799065610240da4d779ae218643448c1f1aed523e11e8ae8983f1a8c5df4bf389ae0eac28d84a3183e112c2a1812b0ce21ceca4783c1237e1ce4a799511197e2efc60486190d462fcaa47c44b0a36150c1e094e5237f182c7fdd13309c934861c6803c983f4eec26bc3ab03320f0428d95150b72066c60f9527291e135c25181990a3616e40cd91bf1ff6348459a4ffb8946066428d85b9033646fc39e8b631a43128ca798bbf0d46117226bc3ab0332146ca8a85b90336307c014951f0756146c0cc95150b72066c014948f0c2a0f0460f95270946348464f8cc3166a028412184d7085a3fec2a1821702760814aa24d218756146c0cc95150b72066c014948f0c2a0f0460f952709461cf45b18d210486028426b842d1ff6150c10b813b040655165128e82a91f0eac0cc851b2a2a16e40cd8c1f2a4e06142518a4b1996) (q (ReplayFast.packedGroup 6 0xf0c30e96072636026c3209621208a58648e595fb0d76009c4d396138b12183ab08c61d1216584c32084e5047658443998737195a32442188c9eac2353a4b08947eac2710b4a74947f0e661cdc59a90432c2304cca2c54d98d6a1a6a98dd60726365872822d6212c21410e5d0823d15613fd68218fef05523a92756d4d9052d3aa604e96129d373a6c8228ead054e3ffa74dce9b05460aa47544e9b9d360a947fa5627abda4eca0c9c1930382589ab18c0cf01b60c227bacba315662cdc11e8f74a76714849d9562f9b5e1322b16cdaf09854e8e2ce93a2ac2f0b7c172869aac1b18741e196172c1a36bc36595370d360084b15c2df052d5816b0e9604ac5301540435605ac325814b065627821a03a2b12c2fb050d45160719144a25301848948454ac4757c49385247a66a491ab10c61d0c821b2c8e5869b083a0b7c26080d70611489e0239226ac3f08a414e561daa2e5864b02561b8e6630cab0cc6b92952472a795cf2b02e2056c6e55617a6361874b0ac6cb0d354a8601892a0ac27107401b5611883a52a42604c33871230cab07c4c70c3e1074320560dac1a472a9b1c30f26c5583630e91312c17008401a95369e3f3c7c7758db502be3b42b04cad104ae34fab03c61d0d361a7c35c96059b5e1302af1d5e31a653c7eb028f1f1b9558160ab81591bd5580e08295f4ac031a1c1475013ab4a461a7f8c4290981242e0e794f326ee0f0ca79890b0ae60734307490ba9e60f1448586712c021904308861f0c42187414e81c7039a580c7f890130e661cdc64f8cb919222e846268cd1195a10c418786f30a2a21ea809c4dd21ae182a7f8c60b21ae13748098b7315f22fd46ab8d191a66362411e84311fe1404e3e794f929d21cec59b8ab31942578411e9012ac071b8c2e885b8ac0353cc1e28059049245b430594b30c1d57fe2e8860aabfb0bb413355eb87120e4453855df85e21b22aebc50308e536266c48b72ab0b32041e58c3caa2f18748e5869f045244c2a76c4b509b9416e17d90a6a0b3386482c847b20b53ce679c8de0a67f064c2dc52d1807a3484463490b8786242a8cfc64915e5411e5618ae90a122b32485c67112153f0e38295ed0dd13f06aeb94ec97f30f445fc4f759746461c627490b9eea0a8402d842d279e025c31d863f1216041436580bb0612136c225844101be0b7c17091cb039e0d9ca79860b0c1e467c2b99583250a151c2a786e906163f0439987372a2d3f06ac183951f8234646c48fd71c153f06ac192d10e1622143ec882f2bfa0c9439d95de921718fc7ba82a1279e06a436695eb25be4b6426d94a9267e242c07581032be21a540e381cf07363f043999581208e3f0c5d08c91156208f4ac24fc387a22a7417d8fc29f830e6c69390471f823f0c15190091be640147c98eef00ca13ac08991a49f83382c7e0816b1e0557ae7ba82a129e61b3431f863b00b64f3c04b81cf06ce182c28396010e6657fc91693350d9202ec06f82ef05e211048cf83952b06348482395eb152157fe7ba82a10c16141c02d80972bf60bac01395feac033dd415094f30d9a016c1b3860b0a0e18fc31d93cf012e26c46939601245a4cd436480bb219e0bbc220919f072a34848238a9395262a7c1e58ab2ac0326c47ba82a100b60d9c3058507039e18ec04b95fb05d657fe01a937708aa02bc2ed80e8abfb2f3473f8bd8950757ac5418a84a08f411c80082a3209957ee14e9131239534866908df328223f92a5cd4b9172a0e3453a55f9847a0a0aafbc23d230d57c606a80d307ed36266c4828b190152ce2a3854f04593dd61e2805b1eea041405d84db06120b8416f80df0882112c21680970c7618fc0e381cf06ce53cc305860f233e560c2b995f1006e4ffc11c85bd296557c62b992850a4a154409494b3861653e4a74947f1cfe20dc3f081330649467eaf68239006e1c1ca5951318d3e1aec14b4f75878a18ec31f8f7525b2107426d933f01ae4fa4af7851b267e0354081919f072a09ac0e385b9279e073c29f85512261467e99f80d100b6025caf693b49eeb18ec1e2805b012e3dd422095f106d6560cae195ed29e60d9c30587070dd2156c964836503f6467aaf6c3192bd9570e03880df2b8557c6af886cc9eeb3dd41e2933f2beb4cd436655f38aae152c37455f1878a3dd431f805b279e53cc1b3860b0c1e141c36482ef0aa20e6c898d5ad1a4244c299ac0d501ae1b227bac63f0c760f1402d809723961a7c35c86bb052e009c7ba80af01d20d9c99a55ef9a4e1cccac055dd8e6e2cd299ad4f30bb6182a7bac297046a00d4018934300b64f3c99f845501a6040c99a81cf1eea4ed4ac14f758a324ed49bb839b0b7a05542f795ad1eea34845328a630b8629b2690cd212bb957b618d8036abd70f4c1ec8a94abd300f446355e785de099aae3c57f0b0a339aaa9c257205553b662683d91821524681a900b04e638a26a1d4ed2aa6350a7e9d4912b8d3dd67ba8fd31c55348613e826f1c0126c64d8897f11c234844b155e58e0e149418d86e8a15b42b401b81370a7d5766aec8cacabc734642188d56abc3324c6508431195d534637383609a4f5784a688d2717e9578666c8389174553461c18c328aef15dc6488cad0aea330a2bbd4d10af615dc6444fc39e0e3f0c0b58e0eabbf04cc65755dda046504470755db86421ba2a8bc39519a2) (ReplayFast.packedGroup 6 0xda2ac7c4a52b1d558637a9560abf3464cafc56b38c461b0c34d56b184820dbc186939286a319bcb5883510dd15ac617693e0ad5f10a42d784c8828b16f40a285b6ad5b4cec14c56ab9bf6120480d521b8042486ab54c057006e04dc05f56a7889614f2af5c5072bd55a9637f85ed0e595a8e2908ff086230c4419256a18bf208328dbc711093246dab4fc06501ee0b2c0664b218e0602ee2a593e0809f013c05d4afd96422bf41208a5aad3b1464962853d00be439a3a6c5150c2a10dc31884a50e995a6e9bb858929b3017c29e4f8b8c46536273bd69b1cee06bc7c5411d823204742dc54198a32506294bc6b5252d5a6e0d88e76a9a31b7ca68569999a631241ec8c0ca8cb13e4a32569781da01fab4ac1d901fa1dbab49c2eb053d3b6676c8e58ac67008c0424ee79cbe3b740d68eea9db33b9c0d68ed89ee7395c7268e5909f2088420884792c6539de74381ab1ced2dfe5778a7f048629aa58ac23d047e2f9a57dcafb16fe08f458a4afb848208fc57d497b8d0e25ea6e5cf731b96058c0b08e289b973dcc6e1817b1b953dce0bc817702be3dca7b4d69302f23da2b49cdc102c6386ab48c02f08ad5a3eae8813aad1b04540c7568ba6760a5ab44c4ff27cd5a1e11791da85ff0a9416582fea1fb4cec87e56858ca61ba2b40c01f2d015a0e18a83a4a86307d40cf416d82da07f4a1394311b11597e03080370886597a73ac093012239d275ec4ef09f23af289ac2d1226a3732b40c03308ad59fe01a80330642107a89bc15702c2394a7a7c09305960a8c89b430385960c0a736cf55065e3d3a733ce67065e39b2401c8030ec52906520820b141d47f608391fcacfb27bc4e18257148159ee11782e704c9464608b919102a959e606a90c8acef592c135812301c60552b3ac051028159ce083821aace34a9c232966f8022005c89e4a47948e33141028a14948f082c1018a46acdb3d2c9a08640a47311f491c566b883a5512b34c4b90b79599e2e985b8accb0bbc1355663826a4de28e2c0f7238a01fab30c4e90a19597e0308250acbb04c42994b09961214cab2dc6ff0e52178cb2cc4ff098152a6a5486b90d31595e292856cacab018475451498bc64a42002c091000200148a4523d859a48f2b29c1e9033d594607f850cac9f070c0d0476980ca1da2b26c69500520bac34a82b70535592e88d8268ac93197c933564789d64feab22c09b05ce03a2b21c4f1082a118ab20c29b052e08dc34c546d823e51b2b1fc1e5029958f630e869aac771adc34d535b87924d6ab1cc0f700fd1666012801b0b320502b1bd103036958d637c895c932f13e4110963292e31a54261494380e201bc37286dd06c9241670086491c4523464688943132e241401e868112e1250e3848942a9971adc8e54905870a2412a09c72123d1427633595e68e8b08843a2909c9d97010c7654dcd85a2504a1f0c1df07c1250e6e68942a6571a54a65441781e2105a93dc1df24f50c7618e932aac6719248af8048a7834f048c556218bb2182ab0ec05f21ee04f2b0cc2031071584637b872905e251dab06c12f2315581e09a918aac0b177c30555fba22e440c8c5492d8d7e24b2a83c2e32a0d57be2ee927290731454098852f1072445aaf5c2e5263d578e2e9860a981f1cec60755e19e563c5c71481591ee5577634d90b50cdd569604c809d0b79561e0a8856d2b0b575c2b5558182a20d9205dc1010175552664686a5191d25f639d897c92cf1ccc39d8966aa2f19a437454a78a2a14c2a16c5b70b7a17840fa80e88bab0f142ea53cd8a36147c89253c381aa529a98dc05f028144a6ac28cd8a08b40ac1398e1e9faf1884b054f758e0e55225b9d581279a57aa485c37d15091756af785d4912b561c5eb4609972e0e1c55345d58ce2242c30488950baa15cca79860926360f0c8228f7516e5182698d897d29e617542b9890b0c124dc427284e10c1e181ca9c93c3134d182698d94f307861754304912916e51826a7985d50ae6182498d83c31fae3dd29e1c5d10c76413c257531b8baa1ccc39d85871925411682292d524d3072c3075129878615cc3048fd6a09f1aecb0b86cca0870a2c15646098ba2404c0e08608a02717449714fd7ac1a58122eac6710ba93626a138de1285a36a22eac3c30baa3f5c8218b7399b22dcc57c8bf51902362417d823d24d257da7ebc5d507861ccc7bad5dd0f9e53a439b8cd1189a2ac430c86a513630a2cafb871fa7861a2a2eac90b1eea22547ba871f136253cc4859045073617542289013010e2dcc57c8d1917ea3f5c11e863f1be5175628d935d0786187432085430a7a545c51291a722f607140e584bd0baa1a6a809c71f0786410a7bac71f0786242c82784e509c210b425c8f751aae2dcc57c8bf5190235a411e90129eeb1cec6578f752b4a32ea827c71f0786583482795e10e76578a827d31b2252410c66c8b7315f20bec1cd904ea637410c66c8b7315f22fd417d823d07363fda821c73b19a63dd437793c08e3f242cb08871f112b112c27245d59f0a1aec365810d0baa03a238fd61129e641141e18733112a146c5128249045a1bac30e822b047653a439b8c4d0e3e0f649d98c10912b25f49ae861d0c82110c22895dd29d21cdc6688c4d20861bcc38f83d92c4e304238fd1870fae1f9c44a9177245206141448f850d361704351871ea08b))))) (q (q (q (ReplayFast.packedGroup 6 0x3914b8997358aa2397ab99d289262603f427481491cbe48e441297319012590ab96c49d2c515a1e16482cb059a0b447278e4d2d0e398ab8bc4771cae0154b8b564784de088416684eb00d603fc06b85070a02398472d80952c8e39240ed85f910262084b968477217e395ab96c4eb0a1642fc9895647812a13ac03588432c862034404914122ce096c0f281e1065a39149498e469e13210c72880ff04fa00fc03f874f100a3c2472697152c8d3c264218e5101fe09f401f807f0eaa1f4c3a788051e12190c86596479cc61404b218e5aa197394413e80ff05a24d0c18082a31c9d3c268dd8e5b0a025c9c73147a1820e4c2c6c5884304fa00fcb94424781023934166810700d63ddc85f8e5f1cae10440b491e52196392c01c822104de397427580ff2c8e3c24403880d1c8e45bc3d0914104b60cb419d8e55048e4bb47274081ae56398c08382ef0cb20204133572b8d465cac72297312e5a3942b98d2891cae13e47bb8e5f27f620348a0810723c602248648e4b00425cc4170867704cd5cc672682db0c920884130833b1caa5cbe17181ed1ec15cb608390c9020e42fc72b84f900da008c0298e4b2e5a39347bb80891cbe11d49fd8e5d100e202407f916f104a143428884cb1e6617cc73081ef09fe5514b22868525e2393ab96c26f23421924406914127f15cae72e8e63020e42fc0f5845f2e5639440a491e32196397c725801d1ee6039c7b04f7380da471c8e78e4d1ee621e4727572b9cc613e408390bf1cae10444218463101220940f580ff0a2217c410d4083803e020ab94c0f900fd21ae02a90ca908711fc23e84771b16397c4218e568fab0a8c137830086075c6c726822701fe1fd43ea886b1012211c27c806b2e4e190c9a193371c9e0bb499c8e5503c639141818269069a394a181c28107fa0c0ab93c47f2e4b13e42335019a0320212919c2d724655c8e27f96aeae4310542098e591cae124404554538126514ab8fc26f2e3b392c72e971b8c9213e407f97151b1645ec8f28e5f1c925c4c23e88251012119ab8cc64909f220243d48465002e0122b8bc475010d5c5607f82db04ee5a6623f9464acc313ac72e560b859a44f473782251c96571e6dc8e4eaaf31ab42658685098551b64238828a4ef1244042525183a6075c0ea92508183132c0e980c11caa077c0f192519c8e39142d9946d023e50aa060c4ff0182031c0e987272bbe0fdc3428695073a14347279277104547de2a88e5f08fa39728afc72707f13af60e98ebd1c9247dc08f8e4703c2077c7308e55236a0354adb83f10bb20f0c10b4ebd83aa4a1c7234879adea11d49448e57092e396475e86490822457c9448e570212024c16d80690c9221e427c8411065a449c72483791ca6494472a808908ea1194b4a8e5c90db0b7427784730ac215543218e611cbe1c740f386b1264e211443651a18c92104427c8468848f088c1518247234246ae95f9188831b4f748d5818ca6b319549ac542f891e3dea84dc92d0d9938eea178e3b08fe426aa17c47708f6390a6a1cd430b0e571a76bccaf189e32ec41c8a1494ab290c52a4e77aaf22d8a63ece771dad30e6b4c8c7d079630e25fed69907a60f445fe4fd18aa615243744f4d8ab2157c88d4f479e8e37ac7e881651e993d1ea17816702fa3d1a894cfc122513b0660483d9188939ae0b3817302f23b02732ce65054e0a8c7354e659cca0a947a952c9995a284c09a8ba09607159437449cfabda4b224e5cb03139e04cc4e54b03825e04c45814f23a6263c8a799d60b1e66134472e560b89a6133472d520f81f2483cb30445b806a08ccb05845aae2713ac2ff847d0a215c460118472ae1b104cb86570fae161432b86c4cd2cc21a1cb85c823102a12a2b84c05f028559862669660ae0f322cb82c73b1a1528c68cc850c802b005423149e5946204cc4f25703826604c44f4498d8a2a26342d3570184862e5ab7fc3d107a62feab7ed6fd041608144de56fd9552080c4e156fb8e7a1cd455956f9824a067a5fcc3d317f15bde5388b651555509e5d98737172105b6a138d8902da36840ad8dba9a0b5bdc649873d1a095bde39b873519115bd60848088ade7008401a8458aa7b1464a9e56f1814204d40dd4ee78a2a04c429749478e76251a19cc3391dcd259e39d8967269e2562b77c5950c1d50662249418aabb0074016824ea7171294aae85a6a6e73f1c0af8f6a9dc3080c0978ee09da74dcc7694e839d063e1c0d78ede9db3080c0978ede9d1313c49c54d97abee47ec8214d959d123b626c8cd952dde36441518d96addf0a941538df0addb036c06c83f0add7026c04c96e987ce546ab73c09d01361a7ab72c5190b1215b2b71c53b08b15b864048464ad2b203cb4a4def8fce46226cacd951bde0aa470456dfa5be1382b6ec03500660c82a18c0330a4e16f4a1885b6a893276ca2489bca45b026c04e922cadb7178c8fc412d862604b419256d9a6863d2c34d56d7820e479ab6ac58f24f95b4e0d4891eada329e45ed823f160d4886030922108b13c9e7938b5f047a2b92b67c6d706455b3611f8b02ad97005c12e56c999ce04d450d47fd900a1ff248fc0f32c86133c48f56c784525952b62c92d23795b0e2f59272ad831cec2bb56bf8b0a34fab5eca330266279ab5dc73d1ae15ae6617873d18215ade39e8ab0a26b03fc89a56b58e0a) (ReplayFast.packedGroup 6 0xfc03f973d1c8a0054b1f56af81260b5c27c806b2c661dbc407847f08cd591603596330ede203c23f864308cd58069a182671c9e087c8f2c2d72c012c860408e492e66396c27f809d01762c847288109238e1b2c72686491cc52c863218b2122f6392c1378e4d0112021c06a91e496430204724973916425a1c32180811c925ccc72d84eb2c6601ac03696452eda393cb578e630c924d0c72656af81aa13fc34a93352d5e1c8499d93fcac8b13fc04e84eb2c6601ac05d80e92c8a39343248e63219e0bac72a8e4f08023d3ab22c0bb2c8a0bbc7278e6301260a8cabb576d81260a8c8b84b21a2f6392a05dcb211b1602ec23a9786964302ec72e978b1cb203942428e5724ce195c5908e628177397405d84ed1cc25e2c72c97551cba02ec2768e6103f239140f7876582c6392205dce5d2c661d94bc68e492eda362cbcb8e5503ee02ec72257959056223a05dd7951cba58ccbc58e59017639340e980d302c6397c24a91e72dea392c7378e50af2f3974b1987652f2a5e3472480bb1c9a01a40e982d92f2e39140fc90bb1cc15e5e05d8e4d1cba58cc16c8260af2b3974b1980bb1c9a02440618e4703e207cc72282611ca95db6bc68e492eda024472381f128055db605d8e4d1642398cbca82cd2ed95e565908e631cba58cc3b280bb1c9a074c8e682772ed95e4e2aa8e44af1b3974b198765017639340e9808103d207b46c58e471caa024416c91cd04ee2c8472896cb8d96398ab19c0f901fa19a297bc0811c911d96321978b1cb21d946c584972f16396407280d32c6611ca3b2c6432f16396472e80bb1c9a01a40e980e525ee5b2c23992df0836396c04a93130ec94bde05d8e4d05b24bdab65d78d2d955e469338e56af1b5e2c2498e58af17397405d8e4d00d2074cbc58e4503ee07c40fc81eb1caa391c7308e4905b2024407e978d1b1611fc85d578daf1a5e1abc7c477246d5e3672e978b1c8a07c4723809103a602ec726806903d6392407e81f71caa0b640fc8e6108ea42eabc5d78b1c92057c6c5978d1cbe034ca02578b9cba13ac05d978b1c995e3672e84eb017639340b18e492f1702040f481ed1b16391c72a80f910f95e1e0698088a5ef39540f681f728063922920d33b053d427614f84c9073a490207bc0fb01ee19a672480811b1502ee84e81eb1c9202ec6c592f7069a394c069808902f65e2a05dd09d03d639240718b212d9605dc7318e53069a09ac33480baa13b4274bc68e44af0b197c133509da13a398c5908d8aa13b5e1c0698021219242746c5940382be391284ec227045e393c118909d1c9207a40f68e47077e39541cf86cb14b7393c7258e51058e0a8c52d52f781a6038ca01509da13a39140f58e4901a6038c97b8d8b2192008402982651c960d34729817b04f6397c0a48e50a5ef427472281eb1c92038c59081771cc6394cbc2834d256d4276071978f065a5e346c58b2102be01f47318e492f0a07a40f78227266e4bdc730909d0c863964b1f84f70ef6203c233578f81a6038c1328021044e43246c58b212f0a398abc6c0811c92034c0b180892f17127c72f578781c6476abc2ce4b04fa5db2590cb212d97397c988817903d63922590cb212f0a3922590c0e302be05dc7228e532d9639341a68b2104d55b2ebc5815f1c8a155472c80f503a601940fb8e5505ba07c4723809122ce1ea44049787266611a403e96caaf0f19242aa8e58af0b5e2c0f581e903da39147238e552f0a3934bc3887caf1713ecbc48e6103f24c42bc4c4f909f639642a68e60af0b057c72480672f0a5e1e07c8e5caf0b07b472a82dd03de398438e84fb03d2391c04881d301c603343b787f10fea1ac4321826b26860cb41f08e4eaf07004472784690c864d0abc0d67b0126393abbfc32d04c95df607c8768aef74c2c12c57798d365ababbbd0c91b155dd631f824eae7b0b849a0826b2e7a392abb9c10b23d55dc6274841309515cae0408e4901fa127c24e8e5f1cae5c4c9fdc4eb104a20249fd51e58042099a123c08102c23922040d7711cb25cac731976d1eee397cb308107217e395c0408e4d2e56398cb4393fb048e20347229141224e0cb48f25771892e51babb7c42508e547968f2822104b609bcbb6c6cb1ca147968f28e4aaed75d4472452d5873e0642436ce6309de03fc32182c901ce11b44368e4500ce078c1308e4d05ce19947279339108e1ab435886870e3a396c73092f90a9a4b52130c1e300ce0ceca12916722b61ea40098260a84b00340079424a1cb03fc16482ed05d23934727971b2e3e392c8b190e50fa921b6237886ca5ab174496a8e5f0cea350abb4c2c905c20b8c7268e55044a0cec130877727b95d9e0428d8aaecb39141ab8e5484bb088c169827304b95d8e08497619b165d7e0858258aebb057cbadc1551c894a4e0f281e103b6391472392931c915d662b08e60aeaf058cbaac54d1cbd5d4e342829eaea3058c72f574f80a6392c13796f51ca15d3624b8088a5df125c32f92ef08e55d2e00e809d019e396c0428e5d092e5ccc72c574980da04240745747a26e3912ba2c1d9059e204aba1ce47073a067aba0c2ef045e1a549fe573f81260b548b3573d84fe09cc729834d1c994bd620f92f4ae7705f4b9a5733ae2e5ccab9cc1d72e6f1544722573381fa01ac27480952e663944b439731104a459c0ed81d71cc2)) (q (ReplayFast.packedGroup 6 0x244061810f0a0613f42828e611cb6398c0f085a30d0e1dbc3c48819073a2204b908d8b04f209dc729924d1ca10d760658e4d2f0e0cf4727811f1c8e048c1ee8e590a0613f42828e610b7e396c73181e10b461a1c1ae8ade87bb39740658e4d2f0e0cf472784e7066a3954034811f1c8e0244061810f01760f7473185070a02398472d81e10b4603348c69153108a45049ef9139073a0cb41fd871523910f7611284e7023e391c061801f009219243d79453101e07841ee8e61082a0f8627f8e5a867b139c19a8e550196393408f8e4701860cf40f081d51cc2392428385030102398c72c8e5d1b161924421873f04f2394c1a58ebc867b139c19a8e5501963934034811f1c8e024406180cd231a1dbc8a9884710320cf473183e109fa396432483ff0d0a1ab21ffc031075a0a7a1eec4e701ae119443983dc87c3047c72380910186139c0658e4d00d203348a9876f10320cf473191671012035c087801f0062396c1ae829f073a4f7c73085031cb239743248415237611941eecd8b08ea02121aece5b1cc6139c04880c300d21dbc40c918d108e1a148e5835d0b4639842818e590c921ab21aec4e70066007c25684ab082a104c2658e591cae123c22b433d89ce043c01885050a0e140472c8e611cb6168c9ef84152ecd0cd60658e4d00d2047c72380910186043c01881df06ba5e1c9009153066a139c28285070a021dbc72c8e611cb620642d193df082a0e7c1ff84ac866b0d74091812126b248048a9835d2f0e047c72381df019639340918121021e00cc01891a10aca0cd472d978b27fa435c727859f25a90cd6019835d0aca5e1c08f8e470186077c0658e4d00d2048409191a124021fc48a9810f00621a4c9fe86c91c9e1c54390839f234a0f84374819107ba0cf419a86110b4a21743c9840503751a4e03486850ac61ba434987b88acb0d74bc3811f1c8e024406181df0196393403480330242048c8d0876f103248048a9810f00623984bcb8e5b0b464f7c1cf8e4f27fa1a4c34286e9095a10542b28e58af2f391cbc5978d8b721322bc5c0690d0a1a543dcc7b91c9d46868d08e6109ee13cc72c8e5b2d5f5abc5815717acc23962900d787023e391c0ef80cb1c9a01a404880c3019a476e3328e612343397427587f38ac23962332c4ed1cb90d76bc3835c87ff1a149fe8e4e86bb398c08f8e4703be032c72680690122030c12380cd22ce2114404835d1cb219248d0933308d2395c23a8017227a58a403e8d8a86bb047c72381df0ac215547308e5f0e3a4c9c72e42478242047c27d84f91cc243cc72c40cb823e391c04881230242030c05d9717065a0d741ab834d0dd2395472981df0cca396403582470196188c73191db28f213e47279787231a1fcc90083fd07fe39447b08e48af0f58cc72e4665ae2e0484091835d0dd200c433282668cdb199433686e8aecf12b4ba9c39d2ea5198e38196848187030c3318e62848f00c413340c381860b24018826505ba39540618357069239147298165048e362ab8bc03104c9545e9ef8e5aa1bf053486f9642a8c311fcb8b8d8aa3b70c6c08f83570189198e06182c90062476a065c6632a2d03161e08f79077d030e1648025005600c405d8e4d059a0b4c7288e4f018603142d68298818b39341698e4f05b2395406283bb006600ac012801f14920b6c73180310d26032c7308525296a158c09440cb9c9a0b4c72782db1cc61a5472d82d91caa03141dd8e47073a0b34728802b018600949918e491cba032c063810f0bf2168c9ef94610f194bde0bc8e5e818b39341668e51017600ac16480c32e92362c16c8e55004a4c8c72482d31c9e0b6c7318031053e0fc44a8831b2ece048ca0140c39c9a0b6472a82c90176030c1fb82d31c9e0b641d68e5481870b6c73185011cb6141472c84150a0e398472e82d31c9e0b3472882d91caa032c06380c501860b2408780310e2a1b1414c829f056a0e741dd8e4b1c8e08842d193df0f0e1e3400c8849007e172c6c585f925ed5d9e39186930dd15c2e36d8398ad5f14043489330a5f3079c75e834b1ca91d1e0f281e103ce39147238e5502fa2744729446b80ca17cc27696331026208444896af099642e42cf946284633d34730823104663f4472f85f31cc608bc7278035004211ac239964908ea125c72b8d8b0e8e4be4290911b0aca4c423a3c4ef1cb63cccb57868708265c2a235ce631c9e0b5c049963301ae13f42358e5b0d421a1cbb385c78be613bc03284891a0246f49428d1719ee14442e38746a177076c85d576d8d0e393a5f9c31917e6520ab9ece4d0cb24d0ab9cc4ef05ba459a996c069012658cc13c832f22721ea4996973f1cc2078cb9d8e44ae6f39540f18e4503be391c0ec8e49038249aab1cc2772c715b8672c8475093e397c9fd888e9137395c72c841109d601ac04e84752c6602ec27f86cb1cc6226c724973700da0424ba491c7239e0b8c7268e4f1caa19240ec96e12e7d5cde44d8e491b1612840af9736913702ec040810b11361282b57d6331cb63ccc274850aac8b167c2e44b21ac6601a40408e49093e44ec72b8b2108ee398446490baa1bb0bc40408e4900da02ec084974b07f21afc0744015802a079c0ed8e551c920b8c05d8f60802b11fcb1984f900d60b5c04980cd10261dbc86e874f101e5914b5786491c9a4d049fb8e4b065a) (q (ReplayFast.packedGroup 6 0x1d943358d8a8ecb02043b245cbac6600cc2e584730c8614940248e450186043c0f284ed22b60244a128e471c9a049433644ab809212aa349c69300fd1ace13b96390d27001c12d466b809217de2a693108b9701242b2ce45092a362c255c4932621125604084952ed50ffe3bb921c87bb03a4ba49760867b09646c5433585c200c4bbf428d8a0613f473085a31cb5091e8ad8123865a09a2065c2ef0cd609b419693dc8093030c0878033023e04840918e470122032c19a80491cc60b9417882eb05de394472a8e4f1c9a03dc1cf8069048e39642b08e612d5e396c9ef84f32295091e06580491cc60bbc72682eb1c9e0894061801f01aa0b94728824700d2047c72382f11caa0e7c07b8121077e0cd40488123021e00c452d833d03221e2c8a987bf019a0a3427b82a11cc209342b1922a867b032c0248e6305de39341728e51018601a407b8335023e391c048833d2cc21d9a19ec59f0196012473182e505e2048408f82eb077e391c72a8e4f073e007c06a8e5105de39341238a5b044a030c8648d8b01ce00cc018916f0ffe0a3414882a10d0a0934264862f0c7e396c72b8415094a11ec020843a848f09dcbbb40498196012472882e11c9a01a419a811f1c8e0244061833d048e5e1c3b3433d823e391c06580491ca20b8c72a82df1c9e0e7c1708e4d044a0cd407380c3021e00cc8b787850522064434286870b3e132472d4049823e391c06580491c9a0bb472a82e71c9e0e7c19e8d8b0062048409183ff077e0f7472983fd15290f76090812300620f721ffc2811ca60f761a6866304d10cf606580d5249d012606580d5003e012413b971f1b1621d472c404981ee0cd406580e7023e391c0488033067a398427d80491b160d7472c83dd0c86125c23943dd86ba396407b80d51cde46bc725435d81ee1924737971c80930cd4034811f1c8e02440619167101246348a0835d1cb21924255804886bb0cd408f8e470122030c06580e702460484019835d08ea225a1aed1cd0ed2190c0209790867b0cf427c87f2867b01a407b83350196047c7238091018646343e99141067a39541ae8d8b0102221c724435d866a01a408f8e470122030c8b385611cb25c642409734867b0ba4727822500921fca19ac0cb01ce035408f8e47004a00ac0f081d503be39847248e55219e020499182ed1cc6362c7288e4d0ac2396412fd7151cb9032e08f8e470aca396406581e12eb1032e015802501760cf4074825f1c924c2c1ff8e632ee63944277835d01d60cd472a80cb1c9a047c72380910b96582a12fc5651cb20ffc731825f09f65d6212fc11f1c8e07542e583dd1cb60ffc731835d0056009405d833d01d203ac0658e4d00d20244061810f006600c4066918d22a6211c12f94530d66393c342909c8b97159472c833d023e391c0488121018600cc32184730aaa43cc23a9267092e397c7308e571cba11ac6c5425f823e391c0ea8091018600ac01280bb067a03a407580cb1c9a01a43b7882b0aca396409080330e2a097c321847321e611d4730888f1cb9097e0658e4d00d2047c7238091018600ac01280bb067a03a407580cd22a6159472c83dd1cb60d7419a8e5502460484087803304be514c1968e4f07f60e740c8859f09921a5c581456587fe398c1ae802b004a02ec19e80e901d6032c726811f1c8e0244061864909f2172c72481d5254e44f4255c01708d10f761ff8e6306ba00ac01280bb067a03a407580cb1c9a01a408f8e470122030c087803109ea12ac38a83dd1cb219242e58e4903aa03348c6856528a6454c4238e611c9e4f7cba986b28b9703ac040930b0b4b210ca328d8a87bb12ac38a83ff1cc613d4015802501760cf407480eb01963934034811f1c8e024409080c321e639840f083dc89570ffc73184f50056009405d833d01d203ac19a8e5501963934034811f1c8e024409080c3021e12ac72c815121e60fec730839d03c2452c9ef44ab87fe398c0658e4d0c9212aa1ffc0bb066a39541ff815107f112ae1ae802b004a02ec19e80e901d60cd472a80cb1c9a047c72380c3021e13c42558e610aca075472480812616210c39f8d8a8acb47dcb3844ab80d202440f0825f019a0cb48a983fb073a4f7a1ffc02b004a02ec19e80e901d60cd472a80cb1c9a01a408f8e470122048c09080c300661c5439187270dd239840f084ab1cb613cc1eec5a3019a21142e7435d8056009419e83351caa032c7268123024200cc1ae8e59112e125c2498d8b1cbe09dc728932302f239221aec02b004a02ec19e80e901d60cd472a80cb1c9a01a408f8e470122030c087803306ba398c324971f09f23944ba493231b16392472e827903aa394c066918d0e920d2c9269153108e396c1ce95b703221c542cf86b30d0a13221aec033023e0484091833d0056009405d80e9019639349ac91a101d60cd472a80691c8e024406183dd0dd20ffc3938e6103c203343b7884510320d7472d84ab8d225e321ffc0bb07f21b2c1a58e5104ea394a1eec72306b60fe21aec1e1082a168c25686852bbe1c542e585f71cb90cf619a8e5501963934034811f1c8e030c06b84e72f0e0cf41ae83dd1cb20ffc73185070a0239747308e5b03c2518499791d487ff393cb8f8e5110f2362c13c8e53132649321eec35d01963934bc3833d1c9e089427380d7066a3954034811f1c8e) (ReplayFast.packedGroup 6 0x5e1c1238e4d067a39640248e4500ce030c012802b010257ac4218d8b1ca24864060880d101e45043ab814b0d65030619e8e59048e3934421802b004a097c73181951cc257ac728839f0102362c91e864300923914061806705ce5e1c14f92190a0e048c72380332c86118c72d80170b660304260439f84be398c1238e4d032a3984012802b066a392404095eb1b1609dc72843358092391400f815f092a362a12fc0491c8a007c12f8e51066a39240af90f11b150cd619a82e7032a3984012825f1ca239741238e4d01860cf472c86490056020498f88431b1613fca61933304e6396c4068e4b108e0ad4bb686ac866b397419e8e59048e3934324978700923914061833503ae392404085a484bf0cf472c82471c9a1924bc380491c8a030cb8f833503ae3924040825f1b150b9e1238e4d067a39640248e4501865e1c1738e630c92098472a82e31ca2439472e42e7848e39340248e450186043c17882eb1caa393c0f1833b23b1091e12381231c8e049c0928662848f0e7c1708e5101ee012472282ed1caa078c1738e4f0126030c0878031048d0e7e0918e47024e00cc00f8025005600c413282670ca63f0a0cac031032a39341cf82ed2efe0ffa230d3b723090ffe0ca8e4d073e0bb40248e4503ca0cf472c81231c8e049c09280c3021e00c4b1f877b101e5e1c8ad8093012a00447278e5b08d20eec321947904da1a5c1ac86e8873f395419e8e59021e0124722839f2c7e1dec4078775032a39340f2806701865e1c8ad973f2f050e7e0ca8e4d065a012419e85c10246391c093803108c209a20cac0491c8a065419d839f1ca9065619e8e59032a398c32480491c8a0794061810f2f0e50948ad439f873e394419e8e59032a398c32483ff0b82012472280bb065a0ccc729970b07f10ffe0248e45021e0b7c1718e4f1caa0cec1ff963e832b0e7c72880491c8a07940918e470186043c05d82e52f0e0a7c8ad84ab065a0cec7248e5502160fc40ca8212853f048c72380330062024c04a8e4f053e396a255c39f1ca25e1c0248e4503ca030c087915b02be0cb419d8d8b21ba39521cfc0491c8a007c1cf8d8b0102392424ac16321de397a1eec6952d250e7e07b80491c8a079419e8e590246391c0618033006209dc19a86491cc60e7c04980951c9e396c175829f8a021a5414f819d09910e7e0248e45018607940b28e53021e456c988835d865a488a19ad2a72cde11a2091c33d1cb201247228067018602440ee81231c9a0f74728849501ee190c19a8e6109ee1dbc407846708d211d400b8411227a395c13b96291b150cd619e8e592cc20cd473184ab1caa1c9c01583dd1ca20d7401280bb00920614019801f073e0cb41fd8a490a4a04a21cfc091009239140ee83dd1ca203dc1cf44ab87ba12ac72843dd866a398c0248e45004a00ac05d82e52f0e0f7419a8e63009239140ee8091067a396403380c309ce14043b78e5b1cba203c2e54495866a398c0248e4503ba024419e8e5900ce030c72880f70aca1dbc40784950a02396c72e85cb882a518423144959ca203dc0248e4503ba030c04880670aca1dbc424876722de048c726849506763954196835d066a398c05d91df1cc2172c72783f90246393411280491c8a0774061803301761c542e7859f0b46396c264868523a60a422e5c0491c8a02ec19a8e631ca20d7424a832d0246393419d8e5523be3984015802501d203dc0ee80c30122019c2b2876f10921d9c3c2810f0066172c38a85cf0b3e168c72d86950991172e05d933507f61a541ce95168acb012472281231c9a125419d8e55065a39441ae83351cc60cf472c80bb09ee457c7304495867a3964b308e5101ee1252255c0f7024639340248e450aca21f21aec0f7066a398c0918e4d0092391419e8e5905e2395419d966109290cd60918e4d009239140ee8091067a396427c833506ba394219ac335067a39640918e4d0c92012472282df2ed2393a19ad787009239140918e4d09560cec72a833d1cb213e40ee80c30122019c8c68847066a192405d83f90e2a1ac2255c33d0956396219ac33d1cb213e40248e4503ba0244061810f065a5e1c8ad412380620cd409180f71e763942091c3350aca00c409184948acb0cf4b8b433580620cd417682650692394c0248e4502ca44dc3344335af0e190c72a86530cb20cd419e8e591cc612ae27c84958092391404881dd073f043c061915a866b0cf472c8e6309f2012472281dd0122019c061810f006600c419683351ca203dc132967b0ece1dbc0738e4f0f0a203c1cf81910b3e1a6c2648e5b082a11a219ec5cb009239140a580491c8a172c2b28e4d067639542558d8b092a0cf4321832d00ce030c019801f004a00ac05d86671cba0fe41f896330e2a1bf452486510cae1ba473181271c8e02443b6466785c60ba47288e4f01ee09dca2945658cbe0cf2255c497003e021a24ac0491c8a007c2558d8b092a021a255c33d0b960cb40248e450066007c012802b006202ec98897891cc64bf433386611c9a0cec72a82f1296a0fc219ec033067a11cc25584971b1512ae019833d095611ca19ec5cb065a0124722801f0062039c06b826d1c9a0cec1998e551ca6159404291b50679172e0248e450186043c2e584e70a0613f47308e5b1cba079404a963322b5172e72e80491c8a172c730854d1cbe)))) (q (q (ReplayFast.packedGroup 6 0x88404a93f905b64504232913c8603048c7298e5d2c66394400a8073031202046c580650176393c04982d322c61ea48a0830107b603a42738503231a3984232d2f927b639121edce4f013a235c1ed8e5a8603393c04996330102362c03282e505c6398c72a97372e71048e72e8e51002a01cc0c480811b1602ec0918e4b04ba393c8b187a722de0c042328e5b013a03a417282e31cc63954277932c88cb048c725825d1c9e39440c491630f4e45bc1808e5d002a01cc0408d8b0176128c274932d1caa0b8c07488d707b7194432b86a11cc61a1c46c4301844a394400a80e709fa141472d8e63235a479212ece5d1ca2005403980811b1602ec8e7902509fa395c72d8041090a483a091ce5d1ca2005403981890102362c05d81230e9e453c12e93f91c9e398c28291ce824702046c5803f2e5212240b297931cbd00561808e59031202046c580bb1cba58cc23f84eb002a396c8dd8809104a048c727809b238e3934365850d1cc64c4c16d83db204a09cc72544619d7a394a091c289002a396c72c80811b16397423f8301017611847268f4b05c24ef409191c70d4219dc4bd8e6288c306240408d8b2376201c8b7822505a61d243658e632e6e479417191ac802b0c0405d809d238e393472c80811b161b2c7318e5d05b60f6c1398e4b07c2393c00a8e61057e092c895963d0c7e1394aa243e185be50721edc0811b1658ccb4c43019cb2530c150818909ce02046c586cb1cc6397415b82bf1c9e392c11180152466398434383e0846311fcb9441899cba062416f82b706110836bae8e48831358cc3658e63031239343248e590c86083496f8e5b09ea025416d80811b16393c11286870462395c20d92672bae530c73082a10d3a47942e387bf1cbe4f6cbc9423189ea1214b86420d831239343658e6305b602ec03984931cba08c48e783011c9e3984049820c8603020424a8d8a8463140c27e8e611cb60254106c48f1cae124c72f84750102362c3a3846a8313397432193431c9e02ec3658e6305ae024c17093bd041a39640408d8b2682392c01f8267043e139c03280492c66005473084ff1cb61054a6182a12c020f041e287bb0f8245bc0cf801910321d9c723818910fd083617080811b1612ac72e4149a236099a040c1491cc6020472c84971ef6008c04340818292398c1ed8e512d0e3974b1980811c92083472281d700ce13ac0b18e5f093e58a48bd8e571c9611dc1189167101211942038e4d04de2c82118c0931192393c137973c82930f6c72880811c92083472282312ea2396472e81491c9a5c7c18042319cba13bc35183db1ca25a1cb1980811c92083472281d7092e19a41188e4d0cd6024c04a80911c9e396c72392df0c8650941308e552eae0cb4230466b841a39143358e610eca5d52335ce5d2c6613bc1068e4500ce0f6c7289687010239240eb876f1092125c2fc91f5099619ac72d9645217119ae72e9629262508c672e865f25de4bac11884271eea09a2334c0811c920834ba343db821202249448e571cba020472484971cb25b84b998e611136396a106ce5d0102392410681db1cc2158472c973324a2396a106c0811c9202ec1068e5125120424ba586690cd60f6c7318e610aa213fc2b08e5f11363dcc8608e4a8cd302047248e5b2e6619a472c43db8b82083472892891cae02041ed8693092e1554a3584231cbe1834977848315765d3c7264693841a39449448e570212020472496e1011119ae28082e52e9119a61068e5102125d32106c081009202ec1068e590cd2394c724855502f6397a334c4970112055404380d70aba0d1c0118896841b0834b968e5687b7020472485f90bfe5cd4730420d89d601acb4380811c9258cc23b841107b6127c8bd85511c9639842fc8463041a2024729916704f623221edc41108ee020472484eb2d0e58cc72f85ff041a05ec729420d80d6020472480490176055489f832d1caa118c200880b10121e743f89167041a0f6c04881a92e85198e0298086880f13ac23b92028293127c0408e492e66396c2758149011244ec04384651ca2035406b8e570042008c406880905a211dc1338847104a594432195788603396416880811c9213acb1984071c9a5c6c3248e4b27f21ebc3d487f50fa21ab418088870faa1a141508e551c9e0eb41294407893e101c3e8880908cb13ac044913b010e035472b802108ee1044133864308c9101e0408e491b9a221c2038e551ca60d2491145079cb2035c72685071c9619a473197151b165cac0444507859a01acb1984e72e36398c28085071cb6398404a841528c2198c02480bb03b607947248e450102362cb21880d101e45043ab82e70d2519a616682f30a02396c2838e6128c20254b1984e72c8e362c01f8f090ed2199e0ed8e488b97398c2808e5b0a0e3984a308415012a01acb1984e7045e393c16585cb0cc7459c2e7c80908c5172e94985a583ca079cbb244ab895614142b2c2312f0912ae1ff80bb277912562b0931087ff012405d810b1c925d741cfc1771ca60d34a01433d807e03ac0bc807f1c9209f40858e50866b0b3402480bb0ea61ea4359931105cf0cb40aa429f81ee144212fc61d0c81091e04a8e5a832b106ca17412385de19649de40c383b64cba060cf4d04cd012619e8e592cc2397402483351c9101261cf82e704be398c14f81951cc2) (q (ReplayFast.packedGroup 6 0x3924988825506be39540f180eb009202ec383887d04c20da472386430dce0c5c89280090a9a4ea42c9839a801302046c580150216394413b930b000603ac72c92cb08fe09742d982468007005407580811b16019402480bb0006042c72e8e49001220148ed975d02ee05e41cf8e531cbe39341a585551caa39640ec82d908fe49fa008c5f90b99002641080150006042c72480811b164bdc00a80030216392472e80811b1615542a88e591cc211fc4474003800639642aa8e5f0102362c00484891cb900260018e590ac239842aa8e5f0102362c72880111c9a00540758335104a397427685f30a21000e001874f100a002472880111c9a0b340408d8b04ee453c02480bb1cba13ac231801705ce096a004c0811b1611fc72e4003809202ec0aa80811b1639440088e4d04ee005407580d1019e01241968707000639842ad85511cbe120419e807f1c960104172822d25ea395a001c2cd0102362c13b801509ee000c0ed8e492616210c11886b3001249e43d74003802a03ac0408d8b00ca397423f80028023394400a80eb0102362c0328049017605541ab834d1caa394c167828101923964008874f2e760e7c7308e4909ee169498588430007486400182308023032472c8e51017601240aa83571caa0b3c1aa870701ee190c32980110dd2156c73040f78fde02046c580bb009205541a68e5305020d5c72a83fd059e0cb400a80eb01aa019499b8e4b01ee397c2a88e6109ee16947a7932f07be393c72d871d2e82398a07bc08102fa362a064c0811b1602ec0248155069a394c2aa817d1cbd004627b8805002a03ac0408d8b00ca119c234847f00224c2c3338812802b03dc0c48e590102362c00a8e4503ca17dc73040159cba062c0c48e590192393400a80811b1615542b08e5f1cc212242f98335104a0a7a07bce5d0316062472c8073002a032472682cd0102362c13b80f7009202ec1488e4f051a395c020848506021da43a78095001e453c72d825b09fa0cb497d83da851b0a44727809b1cba062c0c48e5900e600540648e4d059a02046c580f700ca02ec20d828d22ce025472d84fd25f603a472a82eb10da062472c80951cb613f4933428d8522393c04d8e5d03123964039801501760c0c146847325f603a472a82eb10d90a363d480811b16019400a80f70316032472682cd0312396427e8e5b012a1d9c3c2827701ce0a4472780bb065e39541f0871507f22544196839d0776096c7238013051a06421f0c0150192393416680f70102362c032818b0312396427e8e5b012a1dbc3fa884904ee39742828e6322e20a842818e6101ce0a4472793270d5e397c34285490aa65ab2197c0150192393416680f70102362c032818b0312396427e8e5b012a1dbc42482770a06398499787cd0a0a398c38e88870b9a39242f893ec852339740c581891cb200540648e4d059a02046c5827701ee019405d8093044a514c99c91670c861efc42387530602395c20d830325be4fc42398e5b1cc6039c343913505221abc1e891dd1ca90c0e0408d8b002a032472682771cba1d4c1808e570312396423a848d06690c0602084852e510b960408d8b009202ec0be8155068e394a0c5c0811b160b94988818b0312153472c42e5831239642b0818b8cca39820a5c32d009202ec0a5975a8313397422f80150192393416680811b1609dc07b80bb2e2a141c23f84eb1cc60624727809b05d603a40378e450316226412e418b83c60c0472a4189819239340408d8b002a09dc16684eb01ee11fc39f86432e2a398c22f8507044a062472a82f105ca0c047229263013202747238e5b03c2105473087270aa2577c19a86850f76205c148818b09590c0617880bb03ba075c7238e490132379407442e58192393404984eb0102362c23f8015059a09dc07b825d80ca48620c4c0c91c9a089404984eb0102362c23f8015059a09dc07b8065243213ac0408d8b08fe00540648e4d059a09dc0c4825b0f5e453c3a79639001249e20c4c1e31c8a0324726832d065e1182064c01501920bbca90412380c25dd2064ce5d002a02046c580bb0192396427581230c86196432e86531cc60b440c4825d04fa0a047258e530606455495b834d0d621ab472a83451c8a1a1438e86e903c639843a48e5b09fe16bc8dc425d81ee02046c5823100720024020803f10e6395c725880d0c7e089c3e991b1049906260408d8b0e9e2014b9341238192396400a82f30102362c05d93371c9600fc13e82310eaa1f4c86582670b964ef2064c65f0aca197c05d8505277900560408d8b1ca2005472e80c91c9a0b8432f84aa81933974728801500e602ec09180c909de13a47318e5b05ca027407440c99ca25b2c728818904ba393c1698e5d2c6602046c580650192024c8b387a9243a0cb4091801500e6012405d83011cb6027407482e307b7395419d975a860339440c4825d1c9e0b4c72e96330102362c03283010193048c12e8e4f044a394400a8073031202ec064973705c603a43658309013a398c1508e5b0d0e48ca091c25d1c9e0b4c0408d8b024609e47298e5d2c66394400a818900ca139c28184fd0a0a398472d8e6306024be40f28e4486031a1c049937484bb02046c5812304e6392c1f08e5082473974b198e51002a01cc0c480bb0246394c18091cf04ba139c28184fd0a0a392c7308e5b1cc6) (ReplayFast.packedGroup 6 0x4e2434086f90b2219d433d852d17924da428c83af0842499c257856d0c1e0724b4e452d8d022ebc33a8beb0cf62f942e88bd50a2a10d4309880d0afa14b2406d3571065202e05884ae83af075c85048058a36289490847ff826a14ca3fac13503691fce229845900b613823f8c63326fa1d3a3f7cd69030e295a3f5d3731c3d1f5625a844109c51f46381856c8f9b45940aa47c1995e04d450a47b98bca4cfa3d7c67d0ba91e9e29d85a48f43017cb7145658aca3994734478b8a364d749bb85890ba2404c942969b02324c3c20e85690c1a47fc9479421062e355496f47898216086a3bbd6dd08491dc62b681172b7d1d96351864c8eab0a5411c474f861e0ca23a4c2410e8f3274195473f86c60d9417681488d673ef47af815f1c011abe176826c8d27061c10183cb222e4ac4b414687964a1cf459d466b894a20f434445678c263a72210c519258a14f402f84570066108420d85670ada07e40aa8f5927690a163d882848cd3011c21c88030149199e121884f0fb25b3c319466581921b8cb34418180ce01940c0465f9f061a7a329cfe520020cec7aa45f785e207ec39392488b9b04bc0998a068b97461c19585c7825e04cc4fc45b5861e570205dc61d0192097c9d2822900b20aec05d45038cb25992279c4f30a062b222d2c05f29ba11622b2c09f1cca3d441548f648a1b027c1528ff48a0f00ec02280471be9141606a92448a072b1c2798431157913ce86a8ac689cf0aa41528fe0895b134c27590da89572794098812f178d125609a945888d7481439643d987960f64649446589e64c0a230c0951d11113634587eb07450ffe08c81a087c304640f481a087bf015c05c43db848235e21cfc6b725150d7601a8297053a0bac4e2429184820a4419543578dfa1bdc341434f8972492a1a2c62b01910cf619e83451bbe09cc7dd434584fa09bc6ee433d9f62376c13b8fae81df011c07781ad254a063a19ac3bb0b610cbeacd863286071ce4130870a85cf2f4453b8b0526aa2f4a172c6b70e550a7e35d9234852711342a1426184c21cec658426184ca09848de4291a6fa18d2130c26104c90a36120939284cb1c24a7c42618d7a1bbc12ec73b1969096e098813313c1096612c8a2b025e2f0212cc1310266277a123c57f2d7d05c604e84ff2639056e0ad8ecf1ee205c46e4415b82b636cc0b28f1482b7056c0ac8e26841b07d48924081abc202041068ec702e6370a106c16702ba36a20ecc6df0dce0d8a0ebce3b090a38fa0c5c08f05960a948b841899b963d1a0bac5192d4d05a609a814ba83614ca07bc2930d3d032625c869e817702dc06a90f905310206795816902fa05d2024c4ed03ce204a00ac2f12641004e09f8d88801f01b424d90ac801b0464b27400981fa4992003c05b1d51000e0018e450102362c12c8007002a042cb438e50800f001c72e84ed1cc2598472c8003010217dc6c54007800e393400480031c8a02046c581651ca60d241c94007800e392c110800d00261d3c8a7825b0012005407580811b1601940a5800f1025004e0038e4b044202046c5803f001a000c722801501d6035c03f816502be394c724930b02160c041188e511cae396400992670c8650049839424800f00340018e45002a03440408d8b0092057c724930b01761d3c1808e57000e1ebc8a0880f0192024c04a8e4f2d8e396a064c0811b1600540018e4502be3924985931101d64f6c730854d1cb211fc90b8230800f003400a80031c8a02046c5815f1c924c2c05d874f0602395c030800702ca394c988835d04b5001e0408d8b0602395c00a80d1019e012410f8007006e08c420d8e58817700240408d8b001a00540758065229e003c409814b2272571a007c0930122003c7278e471b5a096a009c015000639140eb8e492616079473080811b161224baa400d8006391400a80811b1609dc0c540098006391400a80811b16062c00480811b16003413e827701ee392c1138e4c801b005407580811b1601940018e451caa078c00691670f521dd405d8e4d0676076400993d2817700240018e451caa078c0408d8b00ca0054075800d10261d3c0648e5701aa012405d975d1c924adc0c48e4a801b002472a80031c8a005406a80d10092024c04a800f1c9e396c0068e4b0452595472b80f701921d3c8a781d9256e39320ecc33b04b503de00a80d50102362c13b82651c99032600a80811b16012405d830126160832006c0090006391472a80811b1609f40068e4d067622fa006d781001339540048e4d019203dc72b80490126393c11780951cb6005406896551c96003419680031c8a02040ec8e51021a06243a7877127a5062600a80d7031107660018e452ec6005207bc0031c8a00540408d8b01ee062ebaf8e5081ef03240488e47012a396c0498e4f0006391400a80811b165dec07b8805045e005406a93432f0a062a07bc0811b16121400a80d70e9e208418082812686394c3298705068a1ba4b2885b509963fc2064c0031c8a078c00a80eb01aa02046c580651026459c3a788091cba032407b8e511cae0c0413e8e4b27de4cdc0c5ce590c86101a07bc0031c8a078c0408d8b00ca005407588130e9e035c06880cf00920324728810d02ca394c1a2834f01ee392c0c4c7a12c92396207bc22725e9032600a808107fe362a004c0811b1600540018e4502be))) (q (ReplayFast.packedGroup 6 0x2e7c93e89e884130dac9a48dc8800b10ac04183c50782172c38a89ff0bb60014100d5f1028f084c30740058782020c1e289ff0bae10ac2e5855f000a146429e88d926ee04ec399873714261be416c87f92ba100162ed81a30b8204fc0a3897913f627d445289f90b8e1dac1c08201041214542978f1d1dba26342b0883707aa3cb43f084f1064a0c44002831308c1051e7ea8eeb028e0f442e6455f8782020c1e289ff0bb6068c21585cb03fa157c09f8979028f27ec4fa89f90b8e1dac1c085150a5e051c514455f8bae146429e88d926ee04ec08d855f05b205122afc5190abe28063fc86e893ff10ac30349798e6e282450381450b9a4e241b585668ed727d42e38ed11e3a3b741e9818c8b971dac2e5927d14011dae93e8a3c8b97181c2ec85d7142a0e042e58a350a3214f446c93770276045c08d876b0dd25b943fcc65124cd1dae37c95308b975c0c2b3442b88561cdc21585890b1e164404183c10ed625e44ff873b14761bfc2ec87290e5a0f2409a873b01060f041c082030b9633e4637918b0fbe1d2c0c1807d15c1172e10183810d4604d439d83c507820a842b3910f106620dc43387f90f061e643f0840d030605fc3fa81bb0b96525c17993dd013e08ec3b982c70d6e45cc1448c7f216621c251dcc812c3235a24ffc381040604bc39d8c6b2bf634e24bcd3af12f21cec5c649798e7658645eb476b885616441e2876b0e76279a3b5c591078a3724215858901060f043b5873b14651dae3b587ff8e7628ea3b5c76b0e7627fa3b5c5670e371cec3394567a836443a215c5890b1e164404183c507820a8421585671412372450389f513b64d8c50145678b1216442b394e9172e2e545c185d9107207f430545678b1216442b3871b194651fc62086ff0bb21cb41c4812f030e0f248d5471b8be204d438d8c4304c20e249e0471b826a443c41a888b07124eac3854569861e061c8c583a50b52349c1e485c12689159e2c48591197232b43398cd9218a443c37f85d90e5a061c41683c91bdd10ae1e282a10e2a0514a3f94e929f21ccc09a8515218a443c0c3882d22121f9c2d4871b2311051638a953081070f141e082a1028a10ac2b385d10ed6181ca98858f16e615a480981850ba210aca3f94e9026a020c627918b0fbe1e5c30581fd0fe9020e21594e928fe15cc9478733218a324404181690e0e10d49d4867119951dae0a28b730e76159c1e08569202606141e2842b028a19cca7495310e6e32043a7d18b040658da339d6bd026204bc5e54083827e0fcc1cb8fc11e1e4a3c7b5867302b2594c0418e1e8ad316244bc93768acf0f041e2842b028a53ca27ed2c923162e82215c5e3228e1bfc2154145878a0f0437c84fd028a178c8a3842b8e5a10ac5f244fd8df2148480985d10b222fc20a2c3c1078a2b240a294a117c61dac6f281350d02341427e856706d6462c3ee87df10a620d42b487ff0a6215d436a867b2ab23a74a5245699a0a10c423687351941159e3408d0517c61daca508135269215cc33d813f042e114ca5284350e9e3b9412096fc89fb1cdc39e8d23070204d48c587dd0cf619d442994a50ace35ca236cc97086232220a2c6f90a420ebc9b4858d223a15a416c8145084213f423692669bcb444439b873d18ed2b261e083c5159135be372873e95932b242c882170b1a04fc3888bc70d02362c0b64ac98cea2b22146c30f05192dc6187939295934d241b58d790d024f4456486f90a4211cc16c856d251e59a45b88be31ade324c6628caf189e28542ba8169086a53c26b7c7352942524c8888cbf14162aa433d8619026a38dca524b719bca2f8c39b918f29421cf45b8867b1ae631dc09a8d6f0c3238de12087f09bcb1cdc39e8aea9bbb3e2479f815f1ba537361a3856c9b9337244f3838f13b537261c48381142536b621a81689b174f3c53dd62909c919b653d8b9b070a2aaa330c66d06d110ae38385210bc65b6c8a3872d17aa0fbc6aa85b70a024a3c2158691033e4b2c01893090cc219f43164d898e223b8a6bcc5d10c0d355629085e3228e1bfc5f8d28f0ad52fae39e8cc697cb07cc23546739e1e3f1c0ab8f6a85b31be4b4e856c85ab0b6416a90208ad3506429086f9075e4da42c684510886051487386730ad2575c2b6474f8a664d7c3a74bdfa6be0ca25eac5210bc6451c37f872d2a0207ccb7c4bc9978e4ea253dc38b070229ea5e3c551251e4b8a4bcd0130ba225e25d7c6b72db52c8637086e724812c0e2f5930c95bf03f4b894ac9896a50c217fc0f105fd2b1e049969e94b713bcb284a2b89e2510a512c4cd2ee12796275978e938b042480c499380765a5a1f0c1bd07c125ee37f96c292a3023c73a48d98a325a6a0d3c1f1034d064e04c819291af01ac93d48c98a4250b218ec4ef2aed08be117831c8eb703c43ad489b8596465a44cc3192905221e055949491030174889487f87860f14b15487980b6107426d845690eb03c4a0548738b66435a436c2eb0d2a4ab242ec6df22991db60f3871d0ed9075e0eb8e3b090211f423c8e3883af075c42e8487090638f242ed095091238da0ebc1d7212d2126a0a9076908704e409b862485db0bb4135483d8b1a108488e452d8a5a2f7a2f3c4931ef5098e2f392728473098c11c436386c20d8ca6480c48a5b14b430394e10b222fc240cc05b06cd14b6a7185d10bae) (q (ReplayFast.packedGroup 6 0xdb419287d70fce0804b4143cd8e760512189c3c1000a15cc05a82090182528c0a242b9828a02d41e08005018215cc10487370571082637f820885731cec61e42098bb21cb49a6817b83da11aa060d59d016b00142b980b50cea0c4c0a28083078a0f04303860f24fa17042ed83f701821dd43bc81fd0e0e146446c9377130604ac87396e508de1984af688b3132210ac48b40c18cea2dca05ac3130e0e0514002857301060f1405a815302a2181c2e385d90bae156c2b0937704120354183860f0d9a07f40bd86c901824e24340867b06d60d1c37486910c521fcc0eb873719e228845d984f119f503061e280b5000a15cc30381510b8e4ddc189814501061cdc060871a84130f1405a815304260f52060c3c502a2171c9bb80050ae6181c2ec85c10626020c10440b58e0e00142b986070bb602d41fa96e4816b0f041e280050ae60f5428287d124be04fc3f783130e0e051404182a10c0e15bc109817b0b82175c03980c1019e03ac081810b06d21b3437280b524ce1b2434f82b90e6e08240018507114a0f3c1e689131b6636946d88d9d09d221f2489c57300ca059c76683fd1d9d22966d581671d910f5600285730c1d082610483d48adf1c1c00285730ade15b42ec85d711491fbe00285730fde15bc2ed85d70e0e15b42ec88a58dce0f0430783f706d2229417083072779229603886cd05de4cdc9519343058d0fdea8383f68fdf1fbc1fac0050ae60fd493392748fdf00142b98083078a181c2ec85c1062605143f783d50e6e0826b81820917991fbe00285730c1e0f0404183c50c0e176c0d183c502f604fc6cf81671d7d030600285730182181a3e8c1ed24fa0fda3bcc3d50e3717042ec8d270e3628d42bf8a568e37080c38d857f1ad213c45fa471b979a10ac69d45cbae0628d40978bcc87ab05141e2871a841334ec51a818704110c4e1e083c5000a15cc18986070bb20f542e581450d021cdc636857d18c11dd639b81448b971c1c28c88d926ee49d44c1969d0ad60b64a47848f0bae57b444b45c7827e236409d455f840639ac6d043d5800a15cc1e280cf01b2051a189c14507820c4c2ec94a2828700cc0118142816b1c1c1ea842325be57b422380b509c90c4e00285730c0d05ee1e2917e828b05ec2e585c7078a00142b981450abe4ddc46c876b135905ee1e081450b8e172c3bc83c5010600142b9855f26ee04ac9e488d905420c943eb87e7062605ec5098775197105ee19287df0f2e1ccc50a8cbb02f6445a3bcc30b061a0c3c9da8bf68eeb33640c391891f821daeaf2813a8b97172c0a24693abae513a2e5d37711b20f1487386dd000a15cc93a85190ad6513c2eb87f88b8f0f140028573028a157c5d093c928e1157e93a937711b2146437c82d92d3a123c20d856b2bae1944b474145800a15cc0a2860689fb161c64244f1830e1186b0391030fe905160028083078a0f0415085c10bb20514651857f0afa32e43408c86828b05146208b95140e061ca3f8209825e15cc9c4836b09e205ee0fe860e828b15cc0bd8209142a27d44ed857d0b9a0514501918b0cfe19e43ee8a0d141e214c309944882f711840bd857f0afa43143408c3e82f714540c385a9107621043ed87990abe1ccc33984fd02f6445a2afd38906d6581c2be86811721118628a9703189e2e8c2bf818719b216a49c492dd107510ae0c384f087ab42e47f8856c8197036caf680ca862743143998c4e84031cdc3f740cb8e0e45444e74005800a4ddc1e288d90276046c08b842b24ea146418987150782183c28286070bb6175c1fb80cb24ce0b64b7287070e66560c1cb8fc120c9032e28c953d0ca21f42002c3130e2a00142158083078a04fc4ff85db0bae032c037856104023cb4307806b07820f140d18edd00de0a84282821321a64a8c1fb8f3701d6042c6da8e8d000613ac786803b03be0b3c1fe915908c23cd2100c3c1078a068c09f87150c1e07f428292a307aa0fdc74640cb87820f144ff85db06261c5421582010782020c1e289ff0bb6068c2eb813f0626001421582a10c1e07f410980eb020e040c0858e8d07aa3b747688f0d1b6a032c1678f01067609dc3bc93dc87ab0f541e8812f0a5f2e5c41c8b9481973b747688f0d1e6e36d400181df00ce0b3c01d83fd1e6a11847c0915910e23cf4275875d1e5a1dd47a680ca88c3132c26993e71e490ff6267852e87ab04bc0988b86862710ac303842b0c1e020c1e085d9078a176c0d18313000a10ac282821307ee041c081810b07aa313c09783fd08c114be274915887fb001404185d907820f1421583130bb6084c083810302160f5462785d7027e146429e88d90276046c39d83fd190113c60da87930f1e1f6c884958906490f562ed85d90a0a0fdc0fe81a30bae0f5465d8187025e3b5c6ec81b51dba23643c990e70fb63d040b2918a87ab0f5409f812f08c33a342018f0c87ab07f428c853d11b24ddc09d90e702360f547d581870e7635a41fec6f914020b621ead3770256146429e83cb07aa30ac38383692c925b921eac30f030e445c7d0879307fa5232189c0050856020c1e283c113fe17042ed85d90bae068c5d18bd9122e2e3c48a8913040620e40c38bcd1f2223649bb8505042604ec09590e7263e0fdc7d680eb021e1a4c88b8f411f423eac3c782cf079e44248ad84e90b55001621583c5000a) (ReplayFast.packedGroup 6 0x6c40d58e7090fb1f2c821484ba8560742151c2a31d250fee39483fa80a7014c33147fd89a6011c23b8411080e1ff421d47ef811e025473d45af8b5e13fc7f840c38bf2030a358c7f328da13bc16886b080a7089c02986770fdd20fe27484cf0a16466405345298dd2149e2948527006d20e630794f290631cec55147f589d613bc274909e8fe713bc28847efacf2099a3f6c67505b11f4630781ef0c0d1e3eadd860e8f0743ecb8486408ef303dc28092ae85a714ec09f4225844a0b4c147477582be05ac75f476591060efa3a7c50112e11d164f2929925011a4e04891c28d1b00fc13993f2818713a407e80c323c118d60f983b92df1180630982410c6917ee88a870a8beb00a4346433386663f9a2e3c693219915ae8638a81047e0904586456989de52b22b3c72b2bd61cb2297cf7102ae3f3a283c0930596459a271ca2b23a2590a236d193050d0cbe17d823f065d0ff62708f2f09b90fde1208c9d01050c4e06b80e50425049e30993a6816b1c042e9872c81070dfc6c74005878a001405a83f706262efc00280b501060c4c1fb812707820ff463a8fd3025e356c202c18723161f5c3ef87e70f2e4624202911687fb1cf41fb431387ee1cf4189431593ee0c3c1c093648627020c00283c507820c5416c83f7024e0ff456c8a371a6a04d410b813f04060c4c75d43fd85b20ff463989fd18ce04d410b813f04062a6c1c0874918e219fc62b8313862615f477543fd87fa28b409983810ace15f43408a1a87fb061c09783810e9d0fde0938315016a001404183c507820ff46228cb11416330c65f818705b2329409a83f7197a19fc2369607070a2aa2236c1350a2a1f5c3ef91090f2e20d495492b90a62128c04f842d09c611b21fec083078a049c18a80b507820ff465c8a09196a310c16c8ca3026a141c6598aa70a2f184c71b450787fa020c1e083c5016a32e46218a09024e19fc643852f154d0ff605a856b07fa32b428b941919220a8486283c5062a141c093852f1561145e2b580b5199615ac05a83fd195a145c648957f02560c5405a8cd10c260a8486281272a5e1fc228bc315016a15ac6688613078a0ff428382a1218a061c656895d12c2001404181270e6a53cc37f897b0a2e10b4318884d0fce46241e4872b073e5a943bc86a319aa24b4ac783a52a39145e37f86130a32061c4ad895f0a8604ac3f882050a5e09140da87930f1e1f6c425885122121f9c8c586310ad246241b8842f0da2145c1e487450eca1caa2b5c3fd07820f1418a82d9024e310405a8507154a1a04642852f840a0e142e3450794260b6450343fd824e02d41e283c1054215e428389f507fa0e144de4507826a443c416883722121e6428390c5026a443c41b87830d0230fc1028a95070a15ba283c187222e17eca9344d7a6be443a210c2050af220e2093c00501060f141e0812704b6108439e89e088430f141e08083024e096c00284210e7a2e22210c3c50782020c093825b000a061c28342d98d0219ec16c43138716362212dcb9713b6061c5c1412786261a0437c8315000a020c1e283c104b61704093842109ae15ac4ed8b9117062e542ba852e8ad7170437c8681024e1cf421044d78df214642c6856a88432e645c489e1179e085c10184210ae6163441c8bc288431a045d5867b1f220b642be8bc284b70c4c340800501060f1418a867b05b2108426b8bcf04b62eaa26bc73d172e2e445ca85752a8d10865ed873d1735049e0d281a32992049c01980e508e615c216cc6f90a3216341d782d9223a5a74210843f2b09096e5e18515086a16a441d883104b614c21d2c0b127890c56002867529ca001405a83c5010619d418a870305421dd48628cb919860c3c0c384d7259232b42fa83a507921de4a93883b108220c43cc910f0c021fd23bcc5c12baa1cb466c45f58fd21fb44188797107e443c3fa85f52a4d135e05a867505421dd48628315010632e40c3830f000a1464a79867122424ee466583c90b8246248868ab10fd21b5426b4775800a02d433a83c10fa20c540418005016a19d43bc873d1ab61dd41c0918a8fa31cf463a4779825e0c523bac7df0f2e080c88b456bad3a15aa3b5cbab0e7a2e42297c2050a5d1c6e39e8cf28cc31cf46ac45c7825e462cab1856f8b0646fa283c73d179d0c5604183c5062a2824002873d146d0c5605a8005078a0c5433a8a4488e30af4162864125b21a7a1fec1330acd0c561e083c5000a02d439e89f513b6284c505830f062a27ac4ed955b140e0f561c9911c862b276c4de838526ca281c28c858d26d20ebc16c805f0ed611c43fc40b5800a0f14a9987390e760ff41ea8315016a00140418cb1030e32c4a7a85870dfe1c247e9830f23164f043eb86d122121f9c2d4935b074911be37f841b160611ca1fec739000a0ff439d842b8cfa32221fec005148600141fe873b1e350ff600280b5062a0f5439d8cbf07ef184c3f883f584822aa21eac00507821ce439d8c44879f105c8b09156879b2fe463043158e120c4e00294e4857307b4b52425b84b62f0a104d5ed006e18ac9da4201803a5a420a2c12f1405030607983fc816b00141e2870929ca04bca994005878a0f040028145016a0304100873b02564ddc2b9820929d21cdc6ab813514ad080615c814506260f2c18a83c1000a15cc05a82090182020c1e283cd2b72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4eb442b87e101062ea21bbc4370b32323c1bb86751a1d0dde560838b280e215442b88350fc20ddc296487798aa166462e4351886e1bdc35b835105ca1b6c1e480dd05120ba443b88b7109a22a43f39229175122de21b94070c722afc1208bac9153145414486db0b82213488487e70b4e16a491484a3030e59041e289dc90ef315462d8515280e215441a853102662e12375c67518b2322c67a85151a0e21dc68486190dd6006c4ba86a3271619ac2e08187143a1cf495e8cfc90ef322c35b86eba37a1b0e39e8cfc81bb492c06e963a87430e84641873b19c10d4689086bd0dfa188c1a8929687430e842bbccf90acb1cec64343a18aca5c1c361877b0a2a10dc1d08c8f1a6215dc5dd87848743145421b88a9094a18543a693ad0f0a170442688530d461ca488488610dd6547c34783a110ed22a639d8d148f0b12949d0477b99de1cec6424351a172157c1a846c38d6e1b0c6488739237a3222361c6b70e7a1cec8de8d028acb31646298c5518be1b0c62e86ff0ac91b0e35b8739237a315a329c73b187d166621b84a50e9a55449d04565894a10dc3a695432741157e36f8ff10b5e495a1fcc1330fe10cf639d8a0281770cf436f80ba867b12e430e869f076a59a2199c1350f06000a17ec6e5062e477c34d42f981561382159c0bf2732015c2a140c9817e4e6402c825e8177006c1e1922d0c3a02ec064844f052a0ec4294424d99de565c68542258ba61b8c36e85b70d22037a0e4c0e10dd1063618f813a81c3006c7c140df8ba61ca206ec6292cb1034637b933f08d5020636193b680e70eec0d140718ca60ccc7368f5680df10444cb406d861e50ca031cde11c5617e4713403d9c0a37ec1378e18804f11ec7ed402581420aca00dc0812336020406e80d100de01b400d80270abe00f4012833d049a3c7a012c03d0b32037c06e806d00c637f41fc80251c35018e031859901be037413b88b7004b3d840124063807a166406f80dd00e23efc7f68f6107f240a201ec59901be037401285651ec200f445b827704fa50d201ec0df004a166406e85651ec201c4037806d007a37046df826f1b7900f606f80250b3203742b288a91ec2034410981c9037a06a4460807300e201b4031803d1bfe380c6e88d93286a0bf417c809103ba1eb43ac881309d6409a01ec0df004a166406e856511523d840688213039206f40d4808100da22f41378dd5007a0cb419d91b51c2100f608a81dd00da01cc70a859901020dac01e814d031a437c3b9877b073a37e48b78785101e063c999859f1c3a038499586851b22089470448bd81be00942cc80dd0aca22a47b0808101a2084c0de855f118201cc0368df71be2373c17e82f90122077408a868107320cb48ad84eb1bf522a62cc80df01ba01bc0368ec5117a3d84454826f287d22f60b9816704e63b0a454c06f00da50ea2b2c0270abe006c06e80d1004a0936109867d078a093219ed29b0cfe0e6a012c60f0b32230406e80d100e201b4468821b041615944548025067a3f6485145659182234410580dd01a2086c2cc806f00da37ac78f8fbf004a09cc7db455f8aca0f142af45658b3202041b588c101be0344037806d061223a417d8f690aca377c7a281671f8922de2cc8071116e059c7ff8273205122de038806f1ea609cc7ae456581ba0344109808106d623a406f830900de01b400d80271dfa0f0c1b382971b223a6c0b38564804b0204012930128720e6a42ec5d1275116662cc885d11b522a6037806d1cd636ec0ae8da090bb1a0442e455f81020daca4288c101ba0344037806d004a006c2af485d81020dacaf4437782660dda2afc213115204ec097855f1e3d0fe6038806d04fa09bc7034377aa520c92040c3f900de01b4012801b06ee14ac0a080810b1e25aa1bbc8c10e760fe41bb89890b160374068806f00da062410981cb01010fe6460837707f225f22ccc73b11810fe64608377121a23041bb837f0706236a1bbc8c100e201bc1bb885d128651ecae190c307f2164c47e88c706fe0fe42cc88fd00e20fe42cc88c700e6006c01386750cf625dc127897311ee09043658a008b37258c802459986ee01bc038885d128651ecae190c30b32166c4b543f9916e00f21bbc8c101be037434088cd07f222f433a837707a623821bbc91906ee00f248cc07112ee4b9c46348e192fe23841ba803c917b1a0448e803d117a230247bc07100da4b42466c8cd12d650e4a1448bd86ee22f2466c6f7218603740688597285239041098605078611aa13ac2751be1230649a88c10cee253a460c8cd13f201cc0388919118225744a488f7070e28068028fe512c719248074949926a19f44a488c092bb24d433e940c923327e4039807100de258c48c835f10ba257439392ca92bb25744664963926a27e446082570cfa1b2ca06940e926b24d446688f7070e23024aec73312c523364fc895d2712280449a895d13f201cc038806f2c6a23342e088c106f2246442e857094031a044ae49ff8c461b0ca6649fb84fa381a4fcc36b07361a0449a49f78dd20ef4b4549cf85164cf442649ad8a021ca24c8c6990d3e0bacb45498385d22c824bccff70e223ffa22ec45d296925c61f796a492b70f9c1724917899e21c2489c739157522ce79396d09107220c76941ab835606bc0d68ee88357000c0d58e8a914b0264a4548839d06) (ReplayFast.packedGroup 6 0x14642b847b98a421ee250bd6410d3928566c08a7694170fb40744a0787c60f9407449f98e661cec55949dd8e662aca4ebc6e3108614fa4d3c12f04063b8a4cbcf7102be389a4c4c4e10b6e02ac293497791b225da4c3d4d90a7d25fe883860e92fb23642c4897788ae49d24bac4210c1d25ce2e889d692db0b3c024495d822e0d9228ac5152aea462a45bc08307b25682454c58924e91fc639983cc87b31ccc04183cd8e76324a16cc2d918020b641ec8c3e85b30f341e58bf91831093699d829c810725cc041824d12ba0f9c89083c305b11b0e18b81f903ea03141b44517884a225a126c973010625744b686c30a2e1bdc88e86750b1a14641b589750fe222a461f8b91191a09341878613272122a645b88a892eb25ec1728343069654040688897289d257604183d512e522de39e8b3b19fe214468047f192ba297a38dc6cb0db5145e0418973078a1b0c9e48675116e1c6c28b873d19fe2aec5d582410c261fc228bcb91191a2a840a285168e371c6c50146c3991625b436145dd861a50ca1fcc5dd07f125ce329896da792020a4b5c6ff0bc61cb22ccc2e50e52166406e47f1825e1fc24b1c84d10c255aa149c129052600da1d0c5e30741086606a82188bd717ac074495d957a29cc54b8ac1061e55924a7c5a309c520ce41988a5914a133c2668eb0914b41ac2698eb490673adc83f84d120d90e5e2ef872c86ef07dc2b8424d96ca2e42041c083190a0ddc1cb824c8ef7041405e474981420cba126c77b0107020c126874919163224452857917220f0c33a8a03191a04d4550824125ca215442b88350fc2293a3a4c24d010622944198573218619d41b583c30e7a33f467f8abb14362eac09a8748929308fc9aa82fb2ae120ce452824d01060f0c39e8cfd0cea33fc4a7861317565b2437b8cf3129214544198c2510a630541f382e5157652f4680494f8bc635324a4cbab19e65b24887491da9862472452c24d0ca5006e00d88a48a53006c29445278036149a22ec01b08b9082600d82089103006c44045678036159a065c01b0195210e00d88428cbf006c32f4171803605c24a1c01b130d189600d8624926b006c7be429f80360a7a003c01b000d24b600d9654802b006c00a491d8036426a48cc01b1f85227e00d889e921b006ca5a48fd80365aa247bc01b2cbd23a600d96c491c3006c49648db803657aa464c01b1191234600d8ea8919b006cb1348c7803657b2460c01b149122f600d8f7e90fb006c98f486580364bea405c01b264516b600d85ac8f7b006c95144218036269a074c01b01d100de00d8036849b09341cbc0830dee17642c8951112a90936041824d191632441e18a03072e006c37f897b0bb2497c8de95910c160fac35b92a3005213821cbcc83086e15fc09885331066214c751940719190936b82808321ea108409f873b143e2ec43398203049a0f0459e82430dd6351a126d0f50106114c1268f11072e1dae1f3925e88430f0c041433d8b2249f2068c6292a99020e06884210105064e2e99667253a16ea068c01b067a020c37b826301a2178cb6d91472c22071c6c586cb0325034637b85210bc65b6c8a49477277203449e5922f27510d3e35b84b9069e5114b2086dd0d0f0ba417244218bc61082278c0bd020a1b3219ec65301060cf42e98421a7720e8637f8bc91aa90cf6329833d01050d4600d870121610cf600d936d0ba61bfc85842258d6e174c06f82250f7a1b7c380963b25da599a18ad1790b7505ee77895a681070cf437b817b19ca314c6748c85010628640c38ba7061e2adc120837f272645dc1a88cec810719d467583c5174e2ce40418ab682f70e840bd88b70d0e108418a873d09e22eaa18ac9dd062a286a210cc890842280a38dc73d14350d461e482e482f7006c1d0833d0dee0d44af783c707f21b6cb0894770c1605ec35b83ef25464f121fcc01b26e2177c2d686cd0d6e202c496417b8dee51dc0bd860a87430cf41a883c510fa22dc1d083f90d0f1c6c64343f98ed61a1c1218675061e0fe42bc886487f333fc30983f8916f30fc454c73d18ad21f62c8801b0dee57bc9b889550c1e181c0e689a7095e0fb41724083810621de9be935490cb14540998bdf2a190cf63bd833d0ca715dc648873d1a0515de39d873919110cf63298351067a16a4b8385770dd621dc39d8b91191e2194592487797622cf468a886584860a2ca67842d09ca137404f84a328ba4b0c95543678c0e183c257810306ce0ff401190d690773b9c09892e08b531adc8de44198c46577219ec653078a1bac2bb851510760cf40c38135221e20b441b91090f3216a420c9116867b0cf450f483b97621cec5c846538ca6317a375c57324f913c61c0820309e1118641d935287431b0c645435187420d4466e8c5119b6320c375846090a34d5411f82fb107721f442b46eb8bb21baa230c6eb00362ad436d8969257a285c0c38203071611845d246eb8e7a337a335c01b2bde53522ccc2e92c82157c87e435187420d446728ce90b3233b43758c53190a19ac3688513094a20ec30a86db0d4656bc39e886519ce21445a494d2907717641bb46eb8cea33aa335c4a5156e19ac2e085a710761f6c0418ba68cd7006c30a896d0db61a8c33581870e7a286495e8ce68b33321435b91bd06ef1cf4673435187421bac1a8887706ee321c67b84371572)) (q (ReplayFast.packedGroup 6 0x34c614f869a9a53027406783fc86bb03841ae80369a1f343cb734d27806e12fc32f472facb2130439780e51ecd348e2bf8cae9a1f1b8cad243a19aaa162c1d045998d6e1bfc5d785989a1b1adc2cc4c318afe329a607c8a928fd291661896ff1d810cfe607833f04162912685c73b09f90cfe6078a12804f0cfc6db8485004d342639b8cd08d1b13bc34641438a76050a680d2df241a1a62464d2df11921f4601a8d008287050c62d41478fa2051a683d2870aa23e12681c10d01d131de07394fa9833354c60c8c6a8bc318a41aec35d0bc130c663b8cc5079630c2680c6290f7133fe66887371b0d0f361e687332b3d322e67f8d011a912e965d287371915340621884351a5133fe21984351a35303e102820319851fae3f58c0f02ee05846e24c0f9e9205946f148c988e64fc496f80e7142d207e6078de0879b0f3468c47b9a2621a62344d5af103e1a222f0c4b70d3d12f625e85e089771ee425d88c899fb1cd439c8d3292ef1624454841b12ed33de08184de99eb11ec80d46258e0618943374cf38a9e1ba241dc0a1107533b629d961c99d70b849f046518ca23f4266dcceb19b611ec242908e99d74234717847f211533a6242847f20ad33967998f231e41338e311953c99bf00cc22c4cdd8a061b32310c6210c81336e71884771c653366b3d85032c7912ee25d80e8990332047004c978c7e562a644c06108ad05f60be903502ce3d7a0bec17d02ca3d8a076d77d0ed203b475b4c879f1658f43414c81a05e11fc81949fb93f650dc6fe82771ffd27ee81489fb1fd931b66fe901f08fe407262ed44d04e6121480b4c5b80be116262cd00508fe402262acac518a71ccc5614c0f981e3f3a628cfe51d420a9c8104c3d987a381423e8e02987b1204244903c98731ccc6714279850209fc13c8fe2985b37dc6fd84771be930969cf9352982b384c23b8e149093212460a8f8d1c4d26764ce8e2708fa388a4cec481133930661458b52982b3d6c23b8e20981f12147e44365abfa0d92600c7b1050d2e3ea5f8dea86a317641a8478f913e231c9da478b8a8a14f4a2d85590f1d0c569bb88a9202617445c7878a83270e5c3808c010ba6037c18a85010986064c019819e98030f9c05a4bfd8e02037a5fcc4af0c0d2fde979862512312ece0418bb28b0b16142bf8ca4969326945a44be585de1caa36ac6d50a612d2637f8b48905f3fec307437d86fa20bc2bf9523105e161439d837d0e1233049e487ce86fb20bc1be85870b0a1cec6008c092daa2c821bec73b06fa20bc2bf8585194a1c242b9927d28fd10ae1e18c6686fb1cec1be882f0b0a161c21593c928321fc21bec73b06fa00145f287330e124f24a7495bd14752f96417858506fa00145968a432b522e62417c82f181e1cec5f2837d0de21c2c44287d9105e28445d3852c97cb1cec1be86f10e1622143ec882f155e0f14599950b0a592d4622094ec950b09045a8482f8e7620bc0028bf713d62a141c88b0f16ea2f94097823d06561f84338888d181a1bbc3854bf7800a20bca84873b17ca2a145878b75047a19c460683c30dde17ec5fb4be58e762a145ba8c0b04824d4c42b88530fc222245efc3230da61c2a2cec59d2b7d2f6639c8aa8905f2f645ef873b105d273686b8028905f00145fc86f106fa1c2c445874b110a20bc3ec870907322f944e689db172201f45fe8b9502623b9c0c18b9729d207f4af14bfda6ee16249d88e28939b542c4e64bf98e120df4a7286f10e1622143ec8ba72a652f965388ba713792f663848bd917ca0f0c33e85d512f646f492f85d90d825bb44a14be58e762f925fac139026e227a5f8d3f72cca1b325f2c3c507861bc4a84870b110a1f64384873929ca2cb455495f718892f7e33e8bd98e765424378870b110a213c3ec800517b22aac597950b17352f669a98b6596ca5bdc11f8afe979f4404a804bc9a4be1764b1082b9240d2efe64a84a519452eee1458c44975b31041458b28947f1ccc6504a3d8e6633349e48a42939b4de409789cc8bd717b42f545058a0a1ef24f0d3fd077d1fce10189e08d8728fc10194fd1979116e30d8a3c87cb0f9436143f98ba60fe207fc0ff0fe500462768010844f089c22d4ba989fe5de25cfc0fd173d185e07e8616974f0dc49bd407383e601ca581c6ff16052e960418d0c8fdf02443f74983876e260a28ec51d2b1920f637c883c831703c40c543db870e0f6a007c055001d15a616885688a1b0bcc28640fb81f65d12004c1db001100460ed801088b7008422d48fd812e23f216dc2db28c92e7e27592388c2f076cb50442f885e185c3184a3f941a082c51f49e18416278227ec57f09f921d60478874971f06f43064197832e404a160c2c125d1242e186890a971b11142724b8783ee1cb22ddc0290b752e165fe8c3896931ee42f1846a96770facb524b3981a64f32358c0ff0d611db627d876c964b017401b4b218e761ccc6094ac981423a4a560c5d12565242e09a9360871f0e3c4854abfa542068255ec73d18592aee09a800295731cec39c8b2c956f574409e4ab58bc64ea21f6c3ed0d824f9254bc70916e529ce30e95e494bf4d0caf3869a94af1ae49f34a4f8e0e561a524c203148128f630f85c6872f1c041f7839694771ceca3e4a358d121a8c9f24a29a202579250ec73d1559286e1c8838f155507660ec81489433) (q (ReplayFast.packedGroup 6 0x96e39d838f060a1c243998ba304b62e549e494e484b714b48ca8739109a2e64884819304b50e3e39d838e89e3188c48c438f8d0a0c140a387090abe0f1c39c873312ce13c4120872f071e0c3c2da943308660f6438086b705ca19dc39483ef0e4a32fa397c733189e0c3c2da943308662ad4669438f8e021a144b38739071e311234cc78b29e5157e3428305078e1ce44b389dd0e021adc17283ef0cd62aa2278cba329ca1c041c7c3970d6e19aa182d5090e760e3c1828a3f18062e4c120830d2866326c7518a34871f1cec1c786f1060a0df40a3873309e2090418686270e7250cc3ee87e110a6223431986390e1618442168437086615cc1ec872f0d6e19dc34c8cbf195208942af853c8e5f19dc66944f186fa1c24a3885a929c90e3e1be873318261ce42d48c08860b0e3c418873b0e120e541be81470e662acc39c8aa90d6e089427883c10d9a0c1415b872f2c7513c64de96f714ba13c45644ab58cee0f62542c70910c71cec59094e919a6218c59b483ba50a4b7c41d44bb826a090ca969408805f00bc25d43158b120c52313c36f150908e6313823894e71b8c5d442938a3a0a4a4c4c0cf131111c630e84708edb0b743b64a5781fa42ea1dbc6ff15690bf61db82fc84b306a412c40ef83aa03ba007c43d001d25ce39985ca928f0a2c99e48cb8af625fa431c2430bb917ee07b8779098116166f9847b2009118eb4a8462846708cc34d43a1adba4f620a3c671152e19f41d083c50b0a0e842fd81470c82251c5f941478bf611442218585028e251c4638dc88bf716141d083c30e12350c38487390e76539455c8bd9197e311411e86ef0bf5161633e85852792051c2c283a10e121c04af783ed078a0e5c1a891bd003a00bc06793f108aa02149de83090736212469088ca907f03cc41f458595820e8654b83a10b0a25cc9e487090cfa161c32943a1828e16144b98a5727920e844318a358e72555a431c7090e721ceca4394e52a6632fc658812f0dde186425293c10e16311444283e710c628d21d0c3a10bc617d252bd22d04be29cc3c149738b0a19f40a3870919b253ca42ec61d0d3e295cb1e425b9726096ca8f8b9690771c1c42e8bc712e51616002870916e620ec2c28dde90771c245b98d6f1bc6583c7eb81470cfa342c09f873b1bca0fb43b58299107617344868cab177e2eb4782483b972a276c57f8b93172e096c41d4de58e1253a4a3f897f2961378e2e8928500520f1a6efc70929ca54cc4bf91829ba31c041724d6f8cfa35ba6e7c0e7224535be6b783c7028e0f9c12f95150c3a1c241cd8a5f16e658a46ec86cb075a58f26b7c1470e12097ca8a861d0736297c1e3831722c92fd677f8dab1bed2fce3718bf50a85293e3718d6e8f1f14642218a4f0f071144221878e853b57443c142538c16151c3074239863208e2126c70504a63de414e90b7049a08d45f9855d2d69319628c92c5130e319266cd37711b214642c48c65a91e293c09d4c558d261d62575c4990c1d16660998c64828f051c384867d0baa0f141e1859906f92b0638487ae92ff04d4486d3ab298e1c2a3aac6b72c79051e002867106fa1c240a394f30c3a58ec1e383ad073d051e1be825f028e112c33e875b1ba20df40a383c70c3a097c2278441245a23043aa904f19b21c24ac183950cfa25fc486900b206a16041379054921b378c883890d0c1525fe3ad89f8921b153c486475b8b520df20a3c37d0c3a097c33e8d0119b21c24ac18395245a1d6c2b981471fae43dc6f28e9513f25b041e385811be201546904581ac2e25fa0a3c75b0e12051c6ef8ac0828f0df412f875b19b21c24ac183950cfa37bc6e781471bc61c2462a87330b022baa0a3c37d04be373c6f7875b0ae633643849583072a183c0a389f9020e34826efc57306fa097c30e867d1a0247026e7c6b71b9d1d6e384837d0cfa097c3ad8fd721ee377c6f289f929e6560c1ca825f245a0f1c6f8805519b23484365963d076a404a6f8cd2711a2149c1da85bc9bdf1b2c6e74de586fa097c38483952b0619f46ef8cd91b9e1b2c4fc8de3ac5234826efc6b72db6373a3adc7091bbe1d6c560cac129e51d6e384837d1bbe53cc12f939919b2560c1ca8dcf0d721b2c2c493e720aa402c75c903521064204166826f0eb5377e1be825f08861adcb2d91ca9bb334844fc475599b21d52045d2892bea022a6e8c7331ba102f605e933509e1375688395f49ba3161c2bf8cf09b9f472c36694c327cd372631d93b49b8b15ec73f4dc1a08a400257cc73715f136fe04b80cf2b9536766ce949c9b77251c4cd4a658e7a299269ac70129a234d41b44db7a276450c2724db3a2861a0c24e84e48e5f18a435b872f249536c6a37860e94d7271c56680a114d536ae77f8e0304de38524b1c96326a51c9639287270cd51b1e64f8cd5094a32e2362c6c70d8a03a2160c059058136961be96b89b3f1cec6044d9d8e721cec5544d9384d259ec119963a9b1f1adc92586990dba1a1a674c37d2939305682c8ce91829362629095008d0f355434382309ae703940d142318d6e08c41724bcf8a4a2f3a5f2c55108d51abea8e8437230509b613686af17c9355eb5d8cd09aab42dc129872a9a9b07b43964d3b8d361a7431484c09a6b14942ad913f0e5908c691f8728807f00fc1184d33ac0602da691c7330e76348a2c2c73b0b09) (ReplayFast.packedGroup 6 0x2ae4a7294871552223462243558e760e42007c41906fa14e444c800f085214ec384862f039604dc09c86770402115c4eb8bf708360d5435e883886ab1c241cd866f06aa0622007c1392192021c067800e85370f0c14d442988521b8c308937113ae210c2a1842d078a15cc20c837d02821c24318885710a61f84444870b0e761b4c1c8832329d23a8ca724429a6e214644578bbf123210fc28e81cf09c910661e186fd0e0a1ad494b84b7083210a425f83c50f81106631196e70e1214642788987078a1c1435a8f8b216a106487e85552b9112de31196e7252e12dc28c88af09e11bf67c585190dfa2f1c381933a978f04e409b86b51f1659ec31196e7252e00dc21194fe8dfb19dc3178bbf252e54243118f8b0a32150cb40921b178e1bf44688055125a1c241ca967b10fe37625e3c6e907860c825dfd50904652eb67128e2b0b46375a590c24b0cfa2c825d4d4c329512c861258b21243e17546dc839e96cb156444b4b218786587a57cc2432485224606a80d307e107de0fb8be48a0f03c428344e989d2133444847fd8202137a203c407100e45cc940823f0ff92a4e0f681ef28ed2a0e5418a9295432a8439b8ac49593007c66f448b89162aaa560c6e50c812ad617696650f012ace6c681ab08fe36524d3ceb31b3211fc75b44fb9922287c4d38bb089f313ec27c907a92bb523c09d88c712b916162c29002950b0c6c8824a69a05e13dc81b4a3d9e2a3c4423b8f1294371cf4572497394362bbc1c58cca828328f40a04895a97257621c1c383112906ae0d58f8f035639f476d4863abfa579c3c0466d92e619ca065c15110c6032c1334141828219b2431c70710c518261f394f2871b0c3c22643838c120e0c1c64a3d8cf62dca113d66d044e099a50ac5890f1e22a2508c581078d281635b87550e52151cb4542758c762fca138c27104e92776220844f118d275646884e092872be455848bb87163342446d36f051621344b182818fce1a8ca0b922884ff294c09a8d5284372d4c09a89d482832dcc1b59389117618bc140955d019e007486480d9012e00ac04c89430282086c6df888d110609fc6c648bb850222ec1c088c4935b0dac9c4428186d64e2414049a584825b324bac975070a0e2c5cb4975954e0e0453b495b911a26e41c089bc921b020c64948cb8e7a2e72140c005050114ce904940689172a9421a8aa084f314b4120827886bf28546c0823f16090a0634082810df618bc1b5824b11961c4c2b986751286256c486873d06be25d41f6897112f603a41c2807d172a2e7421a92e5091621542848835172614cca778e7f0262144c5cb888d134a5b6c88c80af2d161b2c89d8d9092eb0e145f1495b919618bc4ad80830e7a29c45528aad026610d4a9692e492b75bec465494386d64472486c38b070a2bfa465c8cb07160e145cc48cb94f20e04554488d87160e144ed435f870a2e42140c62f0722059639e88b282c305846ed81651e8509e6296824314d1076637d81d906bd09d677682811b4509c613d827f1b4d05de138827482c305840bb8dbc84eb09e413a8dec84e309ec138827f1bfd218e18d958090631cd42e547c18c46264485c84188d73213c972468d8c52171a343d011202a11fc61645818e021602312c70112b63432128c05d04a10e463178b6487130e441c48a7c871b0e3453b458f81c60394364458187ce5152119c233088b0f1404043878dbe1b8c343423381020f0c384837d01021f049b88233088a188c7c586b5252e413cb3d82970d9a12cc4a18021006216042a6862484670df43e085a9070e348c3e0808106fa18bc384867704960e549b88db304661aec35c89751286108424c855109ca073c0b642338cee11d42f884cb0466163c841900b206a42243468e288fe3042c00d47c18e1202041be94f3268e45141e187b7073d1e2e0b889ac8e9b220434cc03529b51a1e343963a81035424040423384d24d0c11945dd85125aca040c0050e9a2ae41be86990e9a1e2c1e385dd0102448417e8ce28f171d343c586771572177638494e50e761ce41218c090bba32fa3c5c74d0d3218bc041870929ca54cc46591828e9b1d6c34cc37d0d320f1c3998a851f160ec467146998e121a6433b873310c51a663f8870928fe15ec6f244458c5e1a0a1c3c445070d19ae21a8dc4870f16543c541938e760e1c0a3819314790e1e0a38193141a2e6c3358387155519ae6538135186224322bfc005078d0e3e2d48a3a83272a5c0c98a35071e064c39d8733279232821c7c1930e76281464a8b930afe25fa182c701072e1adc9a7866a84b708fc1584193860a051c0c9831704b61c041f3838f2a224f9434c83e52242178c60f8bcf03424c5a34cc3050abf0f9c6e8438f83260c1412d83e70e021c2439d87392a221704172876b2306521c3a685e31961096e0c981470e66096ca75873b29620f0459b838f025e51421c7c70929e610b421983d90b2a1a6212dc7330e1253ac39d947f0f8210dc5598241288d064e39d81930abe096c1c7873910624f24622830f07ea4e4a418c7090e5f4f24a4341938e76157c12d838f060a1c24397830f03264e4c12089bd10624eb442b87e12c0e2a92418c4371549064ea438cab1422064c21b81350a2a32da397cc4b13ea310430a8437026a0a4454a455f8e760e3c12d8733189e335c187952b2725)))) (q (q (ReplayFast.packedGroup 6 0x62e4df84752066035c0c581950cae40b42aa854d08164b7c7af9037021204040839031114a366c03390231d423ef44c387590ff608740048a2500220b2c342871523d240820c5c9bf08ea035c81c8a51206e143c816926708361fe432186510cb615542a48f5f00ce079422a818b2046042c35943fb81a6035406788c1118e0fea0c5c067206e40e407580d301aa033c0c58ea100b6040c46088c71f7a0fec81587312a061db20c5d03320720b44179903703ca019c27780eb01ae023c9ed876d108e40ac3568685130640849ca818b26621f040bb4455a06613bc07581090202041c8118ea11f7a0b44047916908a9143e5289037206613bc07584851c020424080810720463a847de84d3130e17e42874a518a9a26fe23a9033190240bc23b96292059131620e874f0986115c81086850c7e4bc47f2445580aa261c26584cf2062107426284550a763bea4c3c41722f63f92262c4c51d9618fc7f248bb832a40ba417c1a9035a3e5c08c8e0c8b7b21b481045958aa21aca233c6b30aaa119c817452782f23ef228dc0a7014a0a940d493252041131622b87a10996371c77d44b382f240d2205ce012066320424292672059100e7de8e010d6605ac3d58efa87f31bdc36d923f0e550f2e1218986837726fc0978a74834716f49ff8526830f12cc27040b5918e4592012c0b5030e29445f6812f17da2db455d8cd11aae068c6a78bed16da061c52888bb06561f743ef88530f8e1e5c0128d2d037615cc1e541bb9aae2fb45b683f9105e1512012c0a1004a102c0dd43f9885a112ca048d7a87971d2c668818714a222ec2ca8d110406060c03e8af28347334467f8d5717da2db40c38a510346080c0c38a5111760cac3ef88350f2e5bc40dd8d2d013e13946a3842d0ae6529c30385d31ac9068e5f68abb16d9061e5bf8187016b334439e80b51ae1061e5798d091b0e2fb445d81871af656d48c387dd0f8e214c5b68cd1123255b46c28289162a58ea0c3cb6d1a12361c5f6830f117633445798919081236143eb86b70eaa1f9c144922921560f249f28c36816b0f045e3851b079233444d48c7b07960f4461b8d87016a1adc35f950f072e35946c283f90b5a0f1469684c514a2068c252818708063e7a5e3c51b079233441e08c7b07960f4461b93e51b0d146e1e083c50a36353c5288bed178e31ea28dc8bb078231ec5f683c514a2146c3eb960c8a371f9c8c48185030e359428d966719fd2f1e45d96070fae1f9c8c48185030e404c6b248bb91762bca5ddc19d1a4d1b5641a86d497230b2c52b4b7f878631ea58ac6110c652aee11e8af29407320c5c88c85162a280a535c67b0105163e23a864103ae187c7bd42778b1e57d4109426fa082417413b8e428437086c56a89c714d62aea10dc85d13f636ac11e8c3d08fa086c1378f0a96d32b345de823d168d2c5609a8ce4961716ccb2c446588261344232957b014904a637186e502512bbe29d931a8a6b14d422c4a4980424982520ca41149237a423e8dea949311fc2408fde94833f6c6f384891fb9275e8438e2d08fe41f2254c6a70951119e91b846720e6192481649a796fe269c58a95b31615269e5778b1516d10db612b836d2a160becafc471f85161c7c8c5491985f624624c3d37f230d246611e8d96919b059425b485d98da19beb55848908fa37da263cff909023ffa256c1cb078d0f36b448606861319bc33d82db8cfa0f3216cc39b109106966d7885c80d30b6c466867b07320a8403482db0c7e19bc33d867d0ce24b7cac1837d034a479c1e082b5095a212416c42b58d960ad4b1e41a58cf6560c15082db0c7e19bc33e85d50ce24b7c18381a520be418c83084ad0e8a426475741a587820b64331884880d30b6c31f866f034a19c433e92df0cf60c2406b84c11b5e0c1c1cc891900d112b682f902b20c2387c8268041059a11ec13b91c480d319ecac1867d0baa131c84c83c12252417c7d1902b20c64184757904d1f8e011c03482cd0959246633d95830c7e19f4b6b84c6919b44ac42ed53909811bf6ac184c790925682184c2db0cfa479c31f866f0ce24b7c33d83952b06212460b8d191586324468883d32aa50b6e337867b0cfa175433892df028e583c12f93e701ae140485f929f06120f041ca958322521bf4833902b20c2387c7578dc101e611fc16d4309ac1e097c337867b0cfa17549f380d7253e42fc07381470ce24b7c1cc830906e30e645618a9114fe29ac1b889a686130c240bb41a58cf619f42ea81a52c1e187412f93e7083a217407380e5098e0ed475641a58c7a2334263803307820692263c4c7098217ec6b948cda2564a846bb84c0915f0e4c37d839a911b05044e943319cce0cc419d8ea0908723340aa483991820efa3f8c5b30fe2182a3e0c6e9045a0494496466f873e19ba37ed0091c4e40cc83b908704e6467a369d0c10d9919be9a285e32a9519766888d190d4a3452318c6710cfa4b7a29cd3f70cba33aa28ec2cd04de3cc2278c8b3041612de1c896f7173608f45974429ae22021a20cca411492081465f43558b26022404380d3003e05520bbc1771a4107de37b855103ee51da126cb4f28462f12007c41906fa1c141e2835507861c2420c837d028218bc125839b049a3fbc00787390e762ae45dd9486801f4ddc20c83c50786003c1aa88a906fa1c2439c873b29e6) (ReplayFast.packedGroup 6 0x133c81884d3205a10745858f972cd616bc06780d701aa047c81783011f7a21f481184eb00d6153c2a886e91ebe1a440ee93e320710c060fe8594857b03ac0698dc7014a28ac287421f80820404081859482bf15440af8f5e823f1534020d03301ae40dc02085f3206a005c81780738926154c2a48516802f034c06a80d7206640dc2fc8fbd0f7a3a840838e010076042c81185f3206a062c0399031023e132c2698017205a40e420e82d1043e47140bb828f8c7e1264644421fa066134c816902305420aa41528fe5204201847f4411f80e640c406980d501ae40cc2fc8fbd0f7a3a8404781071c020194085902309da062c08f82a105520a947f2902110da4ab481c868505a215a444985c5242a20a208fc0d301aa035c81985f91f7a1ef475081071c0213b40c580eb146221c2039d0330bf23ef4085902301a6035406b87bd1d42041c70084ed0316105403989172e621d72039d033099e062c07580d505420aa41528fe520424ab4342970e808340cc81b84ed031601cc81780411d420af47de810702163804811803b002240c42678455107e0bd49f94011820e380401d810b2046004481984ed031603ac00b850b27e6208c0bb917310e20a8415285bc802f042c8118107011e01ac81984ed031603ac06b80d3019e132c269811d279640b4810841d27ce0b2c2618685002e1eec8b787bf0ea61d9c9ed803f03c23d7c0308f97023e210a00bc2a5059601ac14792f1043e005c7f2892d0b9e141c0f081e51f2e047c7af42bd8022023c035903309da062c07580d703b60af400491670ece2084061916f0a16380426584cf09a60424818902d2046015424e84c4857b004481984ed031603fc700810920460b3c165902b2042102c4128823101245cc15e964320610af681980eb01aa1a5408e84171fca08a495683dd05420eec30680a8823b132c269874f083a40b207fd03309da062c07580c3104a1442061c07503fa40cc40481790d6605ac81a8efb022e2794024caef20590046035903309da062c07590390092408c0858fbd002240c420a84cf0a16030c4128823023a20542544011a0720124811810902163ef4035818b206603fc44788251042047410e86ab00210aee2cf93e6823b062c404972481ff38047de81db011e40cc276818b01d600248b38821101205e4285816b206a132c77d846700be14ec20e91a88093023c035903309da062c07580d701a60bcc16880ff14ae209441188211f7a1d4c8b9881300921a4c083803f03ca40ac7cb8e0108aa3d7c01d9031023e146c26584d302aa40b41ad96a3045a24b2020c073205e01ac81b818b2066041408190231f7a04748188095008240e41688a56808340c420a81031f7a041481181011c0201ac819903703161a8c02082bb20590106276804109d213349f988251046030c13e8801102a0b2c21d896314490aee818809502063ef4082902300d640cc0c582bb1722408215dc05b020a040481982bd007e0aec7f4403f9c0205dc01f8fe4823b047415ec75710560af208ed03309da062c075811d0a210af60c5903309da0fea08ec1031f7a01ac81984ed031620944108809023a4964004411d820a408c16882cb2072408434a811d057a385a08ec10520460b2c81082d1207204047008301206501ce819903709da1fe40399031084604747508101020a380481182d10596102c81c9021104a1d3c3a983018162136c436902d02ee0c0208ed037206613b408e87631056102a08ed0370ff201cc8188423019e129c7008109020e408c7de82d1059640e4810874f0d2a132c87484171b8e3f9477d811d04522c92253c073206240cc276865b2046042c253465b8846062c16882cb081640e481088250e9e1d4c265899305ea21c2306c1ad1f2d129e7de80750cb501ce81984ed0eda20944118753100220548b980732046042c08486ac80e740cc16782d1059640ac81c90210ff63a8430684a7244e167c2d181a900e63e5a3fdc1011c0240e40c59033032a40b402084cd0602104c512843b04fa258a3b6c18b206603ac28584cf099a3a84816810520460b443b647f980fe3a8408081030d5b38047de865b82f21acc2aa90348817062c81983fb81d6144203fd033206e13b40c580eb011e01fc7af806703ca102a03fd033206e13b40c580eb01ae035406783fb1f7a041cbb98e012046019401d84552062108c32d86931f2e1ab403f93f30eae134c415902d01fe1db60ca90388d5b38040678177023e4a1c38385550aba40d444081731df5196e0c5903301d6208428580ff09a640e4306c19520591156700803b00ca408c047903309da062c07580d5099e20fc28593f305420a94410817720421a4c02493191f2e0eec81543fba06e076c047903309da062c07583fb0817204ca3188210b3e142c26584cf08150fee0fe818b00ca380424b896f0aaa18320c5d03301ae11d40c590350912120c23e8e01205a40bc0848101020e106c0ca90231d423ef481c85ff05a2196c81b83fb03b6225c22a855d00ce3d7a32dd033031640d42448e0108fa40bc0838fbd0caf1584328c1631ebd143e77d882f20610fee819818b206a120c81684891c02015423e902f0836033c46388c1020e3ef42ff80d724ce196c0ca860d07f640ac3988a4488ab40cc276808f01d647d4a3184cb099e167c205d0b92061)) (q (ReplayFast.packedGroup 6 0xa8415280ef20423e5c0f08235052e06bc0899212802f00443ae80d301aa035c3de8ea1020e380401d8051206603ac9408917014e40b481884cb27cd004603f8efb01a6035406b87bd1d42041c7008041206e062c404815902e63d7c81a8555205e005cb21801080ff034c06a80d70f7a3a840838e01007601440209037007e1b84373818b2066033c08d83e11f2e078403f80c104562204207824f049218bc31f82a1205a134c94088030875030606980d501ae1ef4750808f020e380401d810b204640cc020903709da062c07581771fca264c07682a90ea20b4416591732072408448b80a7023a40c203fc10b2046034c06a80d70f7a3a840838e01031640cc02e805f02ee3f9481689930552468c9404051808200fc373859f0b72031c0d4803f01a604940cf831700a23a8408081030805014601f80c7035218d4815812501a6067c1de82d52042010481b81e7206613b407580512046042c0848fbd1c0217e4032807f2e7e030c8174051807e031c0d4812501a6067c1de9021012618d481582d5008240dc0f382f3054a030470081071f7a06c40288efa818340cc020903709da00fc37286e10dce062c075807500ca00ecbbe80c122b205dc81884d30f8240b2063d033008240dc276818b01d6057c750808f01f63ef4083810b1c02408c032803b018e17cc00b9035205e04f42aa8f5f019a5a347cb80ef031e028c815896d0eb1033601d8065011e1e1c8a987530ebe03344c982f50145063e0838e01007e18d40de81591df504f60208017205e40dc81985f3206a03fe0f285551ebd031e07d8fbd0216041c0af8ea1008240dc07f80c700fe11548178011802240c207fc0eb2066062c020903709da172442288270a2103ee0af8ea12066010481b84ed007e062c07580d303fa17e407f902b027a3d7c0c6902d02ae3bec359816301f640d20c6c4d32afa489a07fc041206e40cc2fc81fd031a185c2009023021238043598179206a155407f902e831b010481b903303165e543cf415fa066010481b84ed007e034c082810320463ef42fc81db024604f481584010c2e1e6c10e85c8827b0484994412382060404359405180a2063207dc49b276103be01f86e50dc21b9c06a82a1054a03ea020c0ef020e3ef4020902f0a9a158432890348083010481681011d42011c81984d313ca201c40a9173027903be020902d20663804091902f02be154481a8f2901de3a820afc041205a40cc7008123205e27944039173007e1b8437380d701a603542b686b30f7a3a84269835a824715342b0817c808340cc02084ef09d622ec81c40fb93ee4082020c041206a15447af913b007e38040ac8efb02362bba020c041007e15cc07d8e0102f205f40b98fbd06a647fc77d40fb8ae600fc37086e7031640cc0678109020e01548118fbd0bfe03ec2b6841b0922230446395d7225e190c38a87270d6240e207dc03f0dc21b9c1a981210ac256fa020c03f01ae0354067902b01de3a840208fbd020e21f47009023059e03ec81a812303be078c7cb8f5f02e64a1c77d83172505048e700803b011e00fc0c580eb0ed205dc115812281f740ac06780d701aa01047de887d20460b3c0778ea1020e380401d8065011e00fc0c580eb0a9a15448178f5f03c61dbc3b48159101e05dc77d96430456046c4969030808340ac0208e0100aa03ec89d903481f70104700810920460b3c0778ea1011e00fc0c5903301a6033c0b781631df63d7c2b087ab205e231c035840f08c503be08081031c023ef4020c15f096500fe077903501f6380401f8ea10206149a01fc0fb1c0203bc81a8041206600fc816817d1e521584817403f8392033c06b804101aa063c7de887d01f638040779035206605f40b98efb022e158c2b0855b083e220401f902e8393010481984cb099e134c818902d083a59acb4480fb1c0203bc81a80cf02fa05cc77d805f0392045c07041c981a6033c02f81171085063e07d8e0101de12ca07dc0fb205e03bc81a81071f7a195c02040fb82023a840838fbd01de40d40209033019e03ec8168055043e132c2679031083a16bcb3596891616167c7cb81ad03aa0a3c0c7810f022a07242b18f5e851f1e344158ade843f40cc27581071f7a03bc81a804103162e7c4128823101220548b99217027b040475081071f7a371c77d80eb01a6029415e81a9035a167c08fc3ff1f2d03ee0838fbd02023a8481984d327f62e7a077c041023e40bc10f8ea1051e0a4c816903309a60424811818b01de40e452d882322e6261a077c06b206613ac26980fb2056062c07580ef244a17c428590bd13c903ee0838fbd0212408c04780fb0eb2261a077d03309a61044275806b0316167c0778f970b66138c81840ef808e40cc26981071f7a0424811818b01d606b486d80ef0cd20b3c08781130a5640ac77d85f700a204f2149d13b051f087c7509033023e40bc020818b01ae034c06a80cf1c020c047de860510fa0a3c01f83fb205a1264149863f2062020c2f7859f09c50fee7de903306b61d7440489e486b7181401d80eb014a06a410b403fa0463f9401f91a3082d0a4e20e84990c0a018431f8ef50f42020c29a845713c61544a598292851f033c06b804101aa047c817821f06023ef443e8ea12066132c26784d3206240b420e835b0ea60a3c01f435b8996010410f8ea12066) (q (ReplayFast.packedGroup 6 0x240e68fbc8017005c816800b1ebe00ac07280411c0205f40ac8efb0a76003420d848d18b64384239861b2ba22bba006c017205a002c0208e0102fa3d7c0ac8efb0a76059c0048fbd005607a47cb811503da40ac0f79037005e036400681d301ca3a84079808f205e320401d9031083a126462d863b25c64cc434288d720421a5481c873129fe0b7438e8d1322b633ec67886470c8a0cdc2d0887a8083005c8168001217d00ee267894e8057002c00b902d000200ac0be90bf1c0100ae00b902d00163d7c0048fbd000244ec700815924aa3bea005c0091f7a07ac00b902d0002002c0aa87ab003e3bec0158555206a05cc93b8e0080573a840048fbd03d6002c3d58efb00864a1c7cb81af005e0554015800d003e03cc000902f00d600ec818891f08ea0214640403b80123ef40f587ab1df6010c9438f97035e05540878031000200ec81581df234a408416f9253008100ee0f5815500560b8c4058c770dfe1e2a005cea1002e40b4017800b007606a477d804301e6023c0048fbd000242fc700806502e640d42aa854b0aa240bc640903714d2247c818809d083a0114b97902b016a079c16a80611026314497f40458e0e4cec43f403b801249ac7de400b80123ef40f5802f002e40b47508001217e011c0228099013602747cb90212062475c700803b01e64c14005875d207220240ca902f1902590a023ce010076017c20e841b206240bc64096d321cd011602f972f016900be0048fbd005e000400b902d217e3804023903502e60112023c001002e40b485f80471ebe01442aa8c8080a300bc0d48ea10002005c81690bf1c0200ec81180511fca05dc3d691a32e5101460178017205a18fc024c3c50495011e0178001002e40b485f8e0100123ef40ac804583963bea01fc11715dd00be0008017205a42fc70080091f7a00bc24c803e805f000400b902d217e38040048fbd005e00fe868817c805f000400b902d217e38040048fbd005e05dc31f81431df605648688f5e805f00247de800123e640dc2768017205a42fc700806520463a84079808f005e32040ca903905a2085c2f880ff063a21d48fa82a11fca132c64b402f807603ccb948757105614442f88216802f000400b8475090a022470040179d4200247de8017005e036406d8f60805f00247de800d09a603cc01782a114624a02017c0091f7a003426980f3005e06a45189226805f002458d8fbc802f005c7008ea1204600fc40080171c02408c750803f1012134c023842d005e026c04e90212062137c152841312d2279441f8439205e15e42499034807f134c3ae8817104a21c420b8a5b05420a947f29039204208a443682eb053240c43429770805f408c70084d3008e10b404788090ea6264c0bb802f1df6017401f89e5205e01142ae855527e901160328f5f02fa01142b490390bce103c2918553087618bc3a6404583ca153481b403f9df60194019811702323d7c0be8f9703ba15a481c85e713ca40ba017c17302b240d47af89e50aaa40ba00bcea10002022424f8497206a3ca481740118efa060a006c4ef09da40e446d9036801300040048e01001a3d7c0ab91b31df500360048e01001a3bec0b79035093e0004044400d80123804000886e801307f403a81790d6640d42aa800d00ea07f40bc90350b2a00240b58efb0d66045c2a595f300223a8404b8057126a227caaa858b03321a0a008cf9714d240bc0d68010801b01d40fe8179206a16545348009206e076c0b58efb0d66045c07a8065000202640f892870f9a0034750808f002e06a410294c9033e4c942cf8a072042518c2e482d7108a40e441385012066320481884cf0a15003604c93d50386003450393d107bd005e8178011822e2bbc01f902d246e201c8b992272065002603a81fd02f240d42ca903703b605ac77d86b3022e03d403280010dce1b840048ea1011e00ec00b8353062e0c648158aef205a00fc2aa902f14d201140088f970132069c9479291035200bc0208881206631443a24011a06e076c07a81ad002101161649167101248da008c18500210106047829707ba0a8481c80a305ba45a201fc11715de01d42aa9396802f0024750807503fa05e481a8595206e076c0b58efb0d66045c07a912d250e15547cb902f14d206b40088aef272d00460248f97205600ec047903700ca119491b903110125cfc8b39021059e0b74811964d2071002637286e100ea07f40bc90350b2a05ac77d86b30002015c2aa81cf017243ac55b92c10a76162c0cc9397116d000606780d3007e1b840088fbd00023a840808e01001206a40b584031df6015c4ae4009807e000475081011c0204148119033008240dc27680111f7a076c004879d158e408411a81230242034c06a816b08063bec18b8057052e02b409d400980023a84091810520460404020903700223ef4819803f01a6185c200902b06a6100a000c041206e00447de90330bf213b40c580eb011e005c28588231042209c8b9879d00a2185c0528001008a00ec0048fe51c02478c81182f70151014603f8efb00223ef402880d3035206b408f4017a066134c00b902c80ff40cc020903700223ef42fc84ed031603ac02181b1031a40b400b957d0149005e028903301ae132c26793e7206100460209037007e035c06980d50f7a042c750902300fe3bec0088787002e) (ReplayFast.packedGroup 6 0x1cec50140b9819218740a386411a0221ac0bb8370812f182c1298cf30c1d022e00f8033254254da042c05b0cf6187418b87070dd23dd49d985fb0ce22ea4b51869f26860eb4076405b8b5219ec33e85d50afd00ae02d802b0782092c05d863d0ce219ec0428317276502165b9837d252a33a41ca8025012e369202dc3c10056092c05d912b00b602144398028810b0f0401583c3049602ec2dd85d30c7e19c427280591a65016e31f84dc805700ac05d802b07860f0402d8085011600a4948408b8ce20df433d8025072a2dcc2d9808b19d2369412b8bf10001022e2e980c2810b00ac02d837d0cfa0f0c33885bb0cf62dcc1ca8025011601d405c86e30dba187c042964b2bae0004079863b10922b0a05cc0750ce20df42dd867b004a0e545b9867d258219042168441089e575c06680b901e60004854826b05da036c41c40f384e6166a05cc42d0171033603a85030d960004a0880b995222b0c4e38a7f15aa2674485408b805619c402d837d0b7619ec012839516e619f41e0808b26e22d44aeb8bf101721904227886b1032230402891df10721384258972328261ba205cc0850c7601449e784e48117016c0158b73072a02e43ea934b228e4b8c290867d0ce2139431d808b089e11746f0854f0ac6372a05cc02b0ce20df433e83c307821e948a392e323e24b7c26d86411092021432e8e2c810b477c98b405b8056016c18b863b2765016e0158b5126e219c41e084dd0c82188427284b1005221cc36e83e500b60354b0182992dd1016e50380e9262e546c16f86cc80570214066805b096a00a44399723005603cc18b951b06b20f8cb4280b881e700a4b91853919b903be57d8a6f14b2090c546402b810a033402d8029078200ac25b80ef0ba60592077c3c1005612dc063c73700af15ac5788b6b047a2fa2015c0570782021406683c31a5203bc02d8029096a21cca8d83e309ca12c450383e702825c8c07980f50cee2e344438499091e4fac0638a292e120e6c500802a81eb021406683c10786016c25a802910e65c8c077951b07ce015c27280f3062e1a0c9ac86cd251249bca7981410c1e1e841cd8fb31be605ac77740f3862e1a0437d947b0cea18b401087ed246103be02b8085019a016c01484b510e612c41e083c31a52139407791df077e20e418f805f00aa0df407980fb16e60e5407a8f931d2606bc77740fb8cea178c3649013043103ce92d80f281df5b6c07740f593ce294c52589f32d62271a077c6cd078203bcadb927081df015c27286cd251203bc04280cd00b600a425a887309460f041e18d29077e20e418f844700be03d408588830726496c4ad80fa81eb1b8418584e50d9a4a2492d80f506d62dcc38982151106256a07ac0fb072a03d433a87112dbe21745d240fb9eaa37cc0ac8eee81eb0e5433a87112dbe217407d4057810a033402d8029096a21cc1e083c309b61e9407a80570ba2451c2a8856103ae128468240f580b602140668029096a21cc25883c1078634a418b951b07ce281cb0180ab020a08e438285290c9e1b3202bc3c107861e940778057020a4eec07a40fb81f61cdcaa48c25191d03ee59f8bb32aca345a02bc3c1010a03341e187a500b603bc01484b510e634a436691df107202ac02b80f5842603ce1c9816c81df0214066805b0bca00a202dc3c1078634a402d40d9936e22cc10384b680b7452402d40cf943a2b9a02dc4e10782021406683c307fa041436680c30cb2016c2db93ff1311016e27084dd00b602141e080cd07860ff408286cd018619640d1819d0caa4a341d988bc819b12e46878665068a1a745dd819b05f20a7a061c4e12c060ff2042c3b1018612e401497230782021491d80cd1356033c99d40cd897212c4b91923b0d9a43fc9ac86e906ae47a2042c3b1018612e4014972307823de425a84b1019a038c06985e903f207bc8a28299267651cc010889708b20214077868311320362077c70d0e1e0622066c0c309720ed40149723078212d425880cd05be0bac36640ed87360d8206ccb7306fa0e544d381770b0a2b0a067c7030df21a0a066c09b0532008499d80cd0e4252aa066c0e90d9a21f408284e508b22bac340914729e5031e22c86771baa2baa061c3b523e103064d3873b096d02e61ac8148816b0de453c40ad95920552054c131025e2de2053c5e328ed028e02b8119038604ea04cc3e7062e1d9204bc257000101fe39e804680d7274cae9837907162dd2023c047178501464828e2c808f01140238d3c808b2b448c18045169a329433a8d3f07820fdc63340478cf6460a022cca523062b4417d80451846011c150867b0cea34f469f9609047e52dca5d404786ea2b42022c0451a82011c633855f1a89011e0a082a12a4a2b445e1830f08121f7442986750cf652ec69f4045a3060114568867b0cea34f44288d3e808b1a142158c6723062b4417d94a1145a080c10b8ad10df6261434083e728ee4f946738bc3027e0f94470807d025e3b840848da0808712247fe404196e62ba46618d7516c631d448c8be0807710842e980df05e21cb2017c2711dde3c1c13e8da8805700941c484ab048e3c5a00bc695216d00361218a60801706b423240098c765742000d033000200340048fbd002e084c005914300123ef40f58f5f001a38040be81591df6162409f401780123ef410b800d8016))))) (q (q (q (ReplayFast.packedGroup 6 0xd3a091ca352a39047e3408a6a823b095462e411b88921e3a08ac5df0e49044e4a387d6821f2a8453581039586314c5628083002a244a07fd5c5185d02d600280b481e331646f940b5a9ce2f8433d8bdb01e22f745838a7926aa215c3da88b3016a1a045d58b9905f655ba07ecff72dea37ca05ac141016a2df2078d4e70cea2f82025c2430c2a0c3c1459187075255cc3ee87d700961f1c43387e728ba410c345868f245203c40d784d105ba13d40ef916a81ef0a2c0a0918b0e3e0a043eb40f5adba0342066c23d08da1022013cc4501ea1a0407b867b01ee19d462b8c711712009c0668141188a31cc3098a9b00fa037c58f83c513fa04bc14884350fda011a06fc24105f6199c600402798ae31c463184331712009c07e8c4515360504120863910ae1ed403e828705f6037a07ecc5718e2318c07e8b88804f315c6388c631712009c07ecbfb153603ee21982412882189a013c9fd18ae31c463184331712050454d82410c72215c3f08026819b2fec54d8b8906de08cc63a8675019a31ca07bcc4501eb1cec63a40df878a2c7a066cbfb2b9a0dbca1e40c984821ae201dc03b0ba64ee201dd5e326da174c06487012a22033401d96d51075036e1cd8364819b032435f8bfc819308942e9925f03da032406f86df0b6e599c014889128bd032692f81ed044a174c17883f100524a12061c1bf0a0902f62e689da8177132c0c940b98056273205bd47b07ce0c5c69a40978a12136440e812680374dac2964015802a006caff4015802a006c305408ba0f23f2c0bc8e22810b34e42be8cf8805f1f3ca8c84a529f1009e097832a803b2dccb7a89d70109005600e85d9000a0054338867b0f5e009c92380b7005e006cb09867d0c1e2dcc2a6839b027e275c27d40598c3226c4626402f8cfa5bd2013c0150ce2176433e95f50112006cb09867b000a17640178671004e051c33e94e92b4200bc0a386cd0bb2175c00a86c905de19ec3d780bd0cfa022c906863b2c3a086c33d8b730bb21ebc33e802f07360162045c67b16e6163c2a682d8804f17642eb802f002a001433886cd2bbe19ec3d780bd0cfa176c00d863f11524a8489590fb05b6068423980271566336c60a808b0802284a00ec097003a00b401780150cf6176433880b9000a09240a340b9935226d435289ae812f1a8c04b80b70cf619f42ec85d50bae176c2d6925d0ce2009401780152a96006c2f88b73017602e42a685612bae499c22d912b0c8102e635180010c9241dc7e590750fea02e436340bb8ce200bc5f882e119b2089a05cc09501fa1dec75984cf1a5e260451386a703fe47d205bc67d005e051c15f802f028e430416086710c7e44acaeb91bd011700541be8141005e1c24aa5839b0115025e35186cc805f006cb10867b0f5e006c3058671002a00bcb018005016e030c01184ff2bfe1322017c01b0c160054aff84ae803700bc31f80970035022e41988491871021662f8d15167a2ec456180698c3226c200dc005005e021436691ef0cfa5b5c31f867b002a006c35f86c116e644acb16916d1ef60e6c034883319c225a41be84211421006e04286cd0ce219ec00d4085810a00bc00a863f0cfa5b5c36582c1057e530c937867b01161cac9f28b73225622bc870837d10662124670408b805e0afc33d87af163502160178015057e530cb16402f8cf600ba02dc61f0c8100be017805b010a001458d4085805e5cbc94587ae80b71b2c017c6cd0ce2005400d86c10d7e00bc0a3837d26e20e5c21087bd09ca4f1431d876b17a900be338801b0d7e1b045b98015005e0f0c21083c51262244447a89af12c2246446f402f8ce2006c3608b73005e040c083839b00b6190431084e52796099c41981771599016e338801b005e040c35f80150c76016c9e2802b17a9016e338801b0cfa483401781070206176431d839b16e619f43038ced00b300142c4867328ae0212017c67100360ae4109401b8cfa00542ea8276802b016c04586cd000a016405c881909c21a5431f861d0cfa1104227844b0cf62dcc82794a928de4d1c3d78685002a03ac1cd813f0cda3c0c0178f0722ea3bba00ad22d002a006c41c857e8173016402d861d0c82025e8b684e48117025c02c861d209e441a02cc0590c3a413c161808a812f187415b96148117016c3058187245a1874827808b0bb603a2045c05b09ca0164183805b0882113c30e867d245a16a433d80970baa23041e3405980b6182c307861d209e48b4a5480590bb636dc681405980b6187402c92c10cfa11c432084db0c16413c307869f012e094c2a783b12d15016602d860b0c1e18fc27282c500b252cc124408599c22cf450f80a119de022c1998bb080d32dcc31f82d880b701a402d86cb2395016e30e80692c2e016c80984bd0fe1016e034805b0c3a02143bc81a4810b187426093e71b5e0ad4320406980b61874a5480bb00d202145b784c0810b1874916901303360ed46984069817219c405d80850b522fc4aff95b700d102e6338867d01764b7c30e94a92d46021402d83c30cf616a4064810717e256dc5b98395078202e4184863f10910326338867d25be1874a54922d0d9a1aec34a8015003605c48f5941f077d02ee02d83c30c3a03dc0648671010a1a7c85494a90cfa19ec2d483b116e60e5404b80b92dae18fc8d3912b1152017423988490dfa) (ReplayFast.packedGroup 6 0x237207ac98f007603d2080d2cf121d03d639b89b28167000c4af80a78e7a2662001c1e30005023639e88d280070f0c001950503f1000e1e286f703fa347400180a728ee1b6cb0880b3011a0e8435b9330811b0fbc04640b38d2a3552046c08d01d20504048809312a23e643de810106963772053c0b30f02000c1e281fd0232254468e86f7011a024404980a72d4a4fa41d781cd1f1204a407a955f2dba435a07ac6c501ea02bc2604129812602444a880a70f021bdc8a18dd305ca024c04881411f32557c86b834729ba1dd2059c003078a07f408c89511a3a1bdc04681fb0166178c69594c121ae02bc50596dc816707f41e280030e4e04644a88d1d011a024404985e3039a1a6c69d8f890c5602cc1ae81cf02523b540b785511f39046668e86f70122023c85a8d550d2e1a543c081fb21fa21942d780af1ce63a042ac94ff28d239e2001c1fd0dee0f140018d550d2a1b6c3c0833521f9000e0fe81c7011e024c0e285b3034e0834734811900050716047809328ee58440f983f102823a944e88e69038a000e0e0800302ae3a120fec3c503fa071c0ff83c50dee024404a80931f3635541748a17012a02440498f9b078a1bdc35b8d5483ff0f1437b8091012a024c0ff8f9b05ca35520ffc3c5038e07f637b8095011e024c75387ef1aaa07f4a3b87810b6243fc4c841fd8dee023c04a80931d4e35543f790fd05d207cc19a86b71ecd07e64a28737133d078e1e2868103c623e4471808f002a241c33a83a70c260cbc45c41e383f20f0c03581ff0266078c493857d03f907fe1e1806b0122024c10288eb03fe24a2102c3c326d212b430741ff8752090c11e801511a907e62b98597078607f40fc890083fb024404a81fd11f223fc00a8907086a442c481803b0e6e24520fec06b026626540f1892b124600ec39b893283f30244049893b11d624a41c083a9047a233a0f8c08f0126096a0f4c08f012624220f1d2bf259d06f612183a8831b1cf468f41278102012c1e28ab881ef2ae4025d4f70e72011605a82430e123f4c31780450466066418688110e76048ca1987dd197e214c55486772b2a020a022c0b504861c247e980450e021ceca99804b05ca157c1e48027230e0c3c3eb94330fce32fc2ee83a2809725044a280b5078633040138615009603da022c2a10c5e06a404081410e761ce4a7b80b51166092c3338193110a01e42b98aa9024e330430a83db025604d49628044824f02d4380814105ca157c09383c9004e4604658407982821c2c5ef86cf26fd01ae0a0806a80ef01e403b810e82a323c445141479a0e0eda086c8df1242070c488410596e60e540128833159a2ef40e18c2082071a1c616848519e9016602c813a81e702d43f9820513b5036e0c9821707360cfc0008fc91f6637847e68e8704e61344566408b9562271c1038ae880df19cc771405982a21c1c02c806f091e595a037c49900b300cc02c8c5b0f420544383965718ca149418d90d880b3007c0a8870705a6116cb474041816a461c013401d820625ec00e806f10d24524002801d0116040c31f86cd028e040c00e806f0cf619c401286a312e2050408680412d6e539439e948700b22cd2045c1e3003a25ec0c589710e0206f408286cb0c761cacaf283e70f060f1c98d884a80a303cc028406f92f62ebc9f394ca803b19ec00e81e90cfa198c1cd867d02822124329401d87da078c33881ef03d2040c4b8897b0cfa1c040a0825f028e190433d80250dc606340f881f9078a2fcc9d187270d9a5d240de80db02a244fc2a88d43003a0004424808b20de5244037900a81b719c4320867b03e21c04372862101b507e61f6867103de097c320818d0afd07c638086410dca19ec1f6867103de03b20c6c6e50e020f9c9f2818d06d24c5c1e194c883df099c99b862083d319c44bd867d08de11cc01a80230c3e190400282488207078c0c5867112f619f4081846f08e64b7c01a80230c3e137c32080b10491040e0f1867112e2062c08181050d9a19ec08680af0afd0436380831707ce03b411795e6820719ec0f183ed12e2062c4bd867d0e02050408683c3078a4464270842d089618fc31d89dd094657949d99501278a4494289839f268e1adc502926f2e921ca40e885c10256040c0f481ef0a622f2c6778b53047a21720f7c82d106e44243f085a718de2f5cafb8b5a83d3460c298882d106a442444585a72d820c0a081c10303d2460c2bd873b131a2a9a0f4cae115aa2a7428a8a7e83cf11f419c410d83c6062c4bd810d02164d1c272863b13ba4ecc9e2410d83c619f40c581e714f604320f3c7010d961cac1f3857e83c719ec6dd41e1a77e272c11f816683b714640ed95be83bf407480b8477203d02a605489ed026627620edc5250a7d0756002824a83a708142b741c9ac524ec42a241c384ae0dbc00041bfa14242943249040837b202c2b341bb8d061ad464341b1add624920d7c5df1a9a58120d6c8e101d21cac17186cc834b2c0cbb741a38e2249f20cdc6cb0f020b8c1fc406180c248420cccd9f185d063e9a9852c8187030c0df8312831b1c1c05380ec831725ec4b883ed01d1061e39b85ca82fb04d40b8c24106560a4436a87de82cf06ec0988133137105969df8433086a288c0978bb4818707a406140b98172447a0afc37f1231050e311868c827b1b7452741278056)) (q (ReplayFast.packedGroup 6 0x5040029377115207a459b40798e7607c43998015199a1c2403c41f1802a1cec0a08ea32daa16a49e4808309fa1c2c36886ef199e331c9c38ca883d304ac2169451174501e6a74952b00f10186116806104a215020f1d18303c646f4351925f07921adc5e582a103d200546a441e99aa618541e18c6b18320e320f1c03b1a7232b444a8bcb146619cc10195fb18d600542d4876b1a92354c9e38c268007000c3a041cf8006459a00cc00300310726120810e838f18bc1ec41c591b201620dec9f9128506e60978404834f04d426b8328823b0054a7941098e6e028a07bc0a30e6a3572021c62f000a092c33a835f01ee2b7400280f714c62a9c02187152c624514a6180b9034e0bcc23a86f70c5e184c0db92e51512215c0a083ed0f961f84ba482ad0646461c144830b153206942af809902062b2428f8a8481ef010c38a80052c624514a6180b9034e1bdc07b811d035a04241c280f0823b1bdc38881ad0212217207bc043000a530c38a80b901ee11d42378473006a008c43181b90e2251ac7f6811d1bf906e6861854d0e35069e02182f30e2a02e45e98b9725ca215c3da8a77214e2dec0a0956e81ef010c0028715017211d437b862f0ae6430c33a86cb049658c4a6191450f0206b4084866f034a0d0c1c94043800a1c5405c862f0cea03dc5cb8b05034e2dec0a0824b06be0b9c53b885705f61ed40218286834f00141af800501ee2c145cb81b925ca215c3da905b14ed03de07b800506be06e40de92e510ae1f84317824b12ea0e4c4088ff7180e0bec54440f7834e15cc8618715017211d433a800506be06e40de92e510ae1f840a0832306160694195812b0c5e092c0d180f7038a0bec26380de838b160c56c41a7800a0d7c0dc81bd25ca215c3f08141065604ac8c3862f049625e40d380f705f62a641e1812f138103de38a80b901ee4b1465141a7800a05041af81b925ca215c3f0832b230e16442c6859904b20f0c0d341bd800a06f40e287110e2a00145318b2b07160d7c317824b017201f41938df316963ddc2cb8fb304162d5a0e2c715000a06f45318b2b07160d7c317824b017211d403e83271bfa07245a541bd8e2a02e42b990c30b06068c5ab41a58dee06920dcc67517a6001438a80b90c5e32d45ac824304962b741bf80df05f6010e0218978836f090c40d41a7946e1cf45044129ae5a05b208cc7111c7d0406035832681ef22349ce40f590a6544a05cc0a3017203d404186812daa526a07ac67d0cf633e2066c73b1966005407b40b9819a040404180f5017103de39c8cb081eb03d439d8c4281eb1c241c1830f0e7632cc33b8cb52866090455340cd878203d40808083019a0df4061876b01ed033638483830cee157c6c98233072a0332080c67d002a15da07ac3c10aca19f412583c3032503365e88c291abe070c56d40c38e7632ca05cc73b172d02ce39e8026814709946b480a30d0233ea051d4810cea2b8c03e80a2814f095c06482410509028e051800516b9028e33d8d6315c6359c11f935510ae1ed40518c2b02820a1c17d8cba81470de49eb409582665312049cff50a1a0a9c7fb40918d2a5ab2047c07d019901be6c1803b1ad9005e09f8217067e01ba001c0030e76005a046cdaf0171005e0518017114e025400a894b11f2023448d80a7011e024ca2e91fb10210236001808d016623e40518095002a252c04880930abe0c1449181bd11c902ce47c8095002a252c00b88a712ae07a4053c3c511c9028e001814112360dec46140958146000a00bc0030122024c47c80950166005c1d48923014e255c2af808c814f030c47288f9000607a405340c391f2024c04a8091002e0ea4094401791f2005c4a280151296090446140b38352000c04080a792960054051c73912890256001814106e6246a046c73312c9005e39c80038232000c00b812f11f1005e0018017128a029c00188c3000a239400a867512960e9c0f8956726a9005e00188c30232001447280a70122023c04981b90f261e543bf87c7002e07c4158894b04f619fc0e98936802f000c00288e5011e024c1574003800a000c4718003000a005c39e88ec802f000c002801511de0464048808f040601ac09781b30f261f6c45a832a8007046410181190122023c0db87930fb6005c00188bf02322e9c45c4017811e024c17d808d002e0aba046c2030231005e08c87c90f2e024404781b68007029c33d8003002e090c11e88d48007000c047809311720bec00b82ab0c5e1f243cb80f4802f22e404780b3074e56644834003814e023433a80050496029c0488095011e024c1d380031d223a6473893431d1e005c74f86491d2e1a0496f4017876a005a001c0050496050408c8091012a069c0018f950146030c76c4003800a000c3d281010231069e34080a68203023c049887925be040c5d2812f2ad1023608c8091011e024c04682ab0f921e5c080408d85f6005404641198006228c08c800500062284053808f0126005433a88ad074e517412186130f890466001811882a31cf405a41298782248a08cc8ab00061cf445340f5800623e40a88907002a02d2059c675014f257c053895f01ea257c00188b10122023c05988410f32040610181b68167024404a92a90b564ad44c54003800602cc3e187e702020f0c49740b380060f1447980b312be023c00a89a12736) (q (ReplayFast.packedGroup 6 0x20c5cb81070afa02aa051c675001d0216340800e8087160c04140198e6e003c0518043001e19ec39b873d01460cf46ac400f80320214a4480a3031e053c0618085001e00641e2806b01ee2cac5cb8c070cce05d2007c10101720064a4480a3010a063c007825c81730064a4480a3010a0cb41be83c30d6e0f1405c847500d6190c46481010466343436e83992c7642a459080010b361cec00c83c52e022caa080c0192912028c042818f029e030a07bc73b010b5224a4d80a327922f5c05c8475003234e4042949b078a2d6c00a8d610486040205dc4350105006600c80830d020064a4480b88033001408480190176358465c81d300d62d6c57080cd80fa037a05dc01501ed0066066858701ee17c413081c903a604bc0358081008a4f04442888b109e1e443ec866728961d2c09683110476091405d80190406310c1e08b2a803306040c1817f032210bc00c41918eba1e1c43881b303ba06420e9c109172e1cec5eb41c982121ffc50441098392282433d81091471072607b81c903a607141ea41d381ee4ddc0e4c13f039204bc0e980f708ea19ec0ff807d03e215f40838d370213010c08441ff8cf607240358acf15b615f40808dad06be0f0454c41f19b6236d2055c0ab0cf632ca0e9c59101ed07260e981c916f5074e07b8b9713be080c23a806b14ee01f400a867517a233645e08259086a15f458441c5838a0eba0e4c0f70b221be41968954838f04bc12081d328961df207bc1c9038e19ec33080f7038d07260e3867b196603de02180f6838f071c65887391971071e39e873b1ab5068e18b836281570904080409980d608fcb12403781d2068c2af83e72a1e0c5c9f2870122420f9401b819301562f3c60f800521fe0262055c3c1100900de380855f07ce543c1f296eb27ca238435f9121062e00ac9e2955f0156137421f96eb062e2f3c60f8099046e00da0d1c0810e760df439c838f1979051602381330169043e39b81068107071c087808303e1043e04181a3038e29ac6894083834619ec5d28083284e051448681c9021e020c0358ba52a260fdc42b8c610fc20f0c195812f144107260e48ba4828b072439b92e510ae1f840359187065630fc1e1814483e31cdc64641c78cea068e0d18653038e00545d241a38346020cad041a3802a194a0b2c13f2006059477740fd81d23524569806b0d02020c0f883c5169e0934125810705f601f407e80e91a921c440d141f1820e2f1451781f1007603a46a48681010634dc569806b034615cc9df807d040657ec0c18c690efa1f6419583c10499068e0f886ff01d235240d1871281d31c240748205290e03a410281ff06fa0114442884f0e124d4ca7287390e760fd20ffc1ff040a081e00e837c840b01e40748a43040a2a5c0c780e90102011444287d90abe1ce402380270082581c12089c2840b03a4a7341ff81d2290a0c7c0e9031e049c1be80791485063e1e280e9003a012e55c804b148503a6074803b002a1d6c022888910ce0f1439d818f26e25bac4b38925129a239c49c9367127d063e07483510eb503a63ad80e9072e1bfcaf783ed022b00ec2d496210f7a4f12074c19301d2005412540e9802a03a49b8955d032503a608a83ed0dfe57bc1828397007616b407486cd074a497c0c9823b002a011444287d9109e05041f387270c0e15cc39d8107031e461c4bf89f4831f063c5cd41158dfe0df4172934f0d6e045439441fd872a0002049cff501260a8c75541f9916601020f9c01528cd07c602381e98e7a041a0edd3ed23d506764b58d8907724d420c5cb8104ae29fa045c08b004a03fc12b8c11040e27ca0a7c3c5009d041e5528107194e19ec0c59182820f2e54120806b020e30140a78ca90c2618cc42b92d71729041e0c591830316011ca4f8681020d062e002806b002a329c5948b950486053c6548aa526aa215c3f095f7065631041e185cc82eb2214022414f8cea32b40a787331d4632ba0a7cb95294219c48908ca7029e05041f38c410cea32b402288850fb2461c1208aa4829f19c465381270cea32b2083c33d020d032630986f501921f9442d81472a9e5582083c93d190a2a9433d8b95194e090403e80470b06062c002824b029e1c446fe901f020e180c7db414f808e2e545528ca7048201ac12590091be6180c0838fb2829717b41bb96a4828f01ac1a04105808e02d401381330295036e1f6891d01d102fe55c8e76803b005400e405d96e60e6c00b405b802a013c37f801d0a4225ac5a496db26a21b040f9863507e236240ce861f0cfa19ec44b859c809f01e400a801d06fa19ec4cd867d00ba013c221805a809f1bfc28c8015003a19c4b25867d00ba19ec03c814712f658b41be8473017e1dc433d8b73002a14ec02786410c4209d447e80da817f19f44bd867108e6005400e86ff03b6005400e839516e601e41be81470dfe1464338964b0cfa01744bd962d009e04142a881750e5a007c0a78121240e2c5c1e180bf0c76036a082c16d2786441c0ad8177208d013e0279629020905d62a88b8702a9017600a85190dfe08b4950805d11ee4b1c2c6889c828f19c42258079002a00744bd81752476051cb1784dc80bb01741d540798eaa005437f839f003a0ba41d68230808b1ccc39d873900f2331439c873b003a32f40228005165901e639d873303e201e46918015199a) (ReplayFast.packedGroup 6 0x533a0d7c00522664dda0ccc11501ba02142b98589299e51fa0cbc08500c20c54a3f85d101ba020c0cb860681db045406e808500c2020c31780ed25a64a1425f897d28fe35e40cbc57316e60c9ca744115810a0184041842d086a303a076c0dd01da51fc31c808526ee04ac2c480051152003c06e884d10ae44243e587e1022a181c30785c11032138425185a70db20ca4a744115810a0014107858911b222a4030862f04160f344be968104021f4432f83c3051253a4a9f953081db003c06e94e9026654b4a538637106e1b5ca9d40dd810a03742d481bc81bb021403081bd00de020c317803b237a4f2400786a3000a03441038785036a090c0dc40d1a37a1b0437f897b035e0452042d4e5043e53cc37f897b00c218bc04280dd073e029c17e855f01a22d940dd86832cf627fa06ec06f29e61bfc0429591167653945b980ed0e7a065cb58939301ba0662076d4f316e61bfc04295911676539405896b12726068c06ec30b0c1203b4890822f04cd0216a7994e500c218bc059808500de0e7c1e480dd0fd248a414481ba81bb1f6c5b99186810b02cca72830f16e64e4a030c225044e53cca728677004a184c030800f175e5b6c2f1896b00de1a8c1e4808501660c3c226828b0439021603794e5078600ac2fa80852a6901861138061230619dc01294e5044a4b945b9885700da1f84059832b078604d4a9a4061844e53cc37f822524760184053872900de1a8c10a4061844e53cc37f8519000a18bc2c580612476167c33b8225045603743129343072a2dcc0009009045b402c2fe80fe8457089c2e0923b024619dc01294e5044a01bc25292e5109a215c88487e116e6535c2d342298b82181a113d6d5044a53a41138677004a4b945b98742844f04ac9bb813328fd089611296d5037b0014107823f03790896a72821f8486087600280be816702cc0eb421b8a12020a10ccb7307ce0e54000817701fe1cf40584215984a1294091420d87e60fc436086cc810b083495d918280df02143e74037806e01ba045c0370115062e01b818a80bb00dc02e41f3806e07ca0f1c03703c500be01b802e802f00dc00b410d806e043207fc03701fd084e01b833e804b00dc0124211806e2da2107c0372b45083601b86ae841700dca8c4207806e322a102c037225107fe01b92c883cf00dc48841df806e24820eec03712c1075e01b8c4c83a700dc68d41c9806e30820dcc037168d06d601b8bbc836700dc64f41ab806e2e820d1c0371821065e01b8ae8832700dc5a94191806e2cd20c0c03711e9049e01b8bfe819700dc58c40b1806e2ac2042c03719aa0214a4c40a38142020c2198096810b14b457b80a301620f9c380808500760e6c0d140b1806e14b457b80a3010a294c61d872f1aa609fcb3187df106a1cf46ba803b001e443ca538573006e00ec042801500de10dc69783c106cd028e01b852d18fe0214529873d1aea00ec0dc800e810b521c0518085041e5812051c2112c41021601b89af11d1012e1dd94de808b0c5c3744037808a00dc3848084808b012c05140338062007c01980ca806f1c2401b94f3002a00dc0258a3a806f012c1038037078a0df402288850fb22a5c1e1873b173612dc8c38c46806f081c1be8701006e049c1cb80b103aa064a058d5ef00764dc49e283c7016206b2093c2071486012e02583c100960f142bf40e98b6e003a055cf85001d012e0258180810302bc270404b810218bc025873b03210206040862f0e12221402280ab06fa049c33b8b73177e03a40cb8d23008a56aa0cbd6ef039655fa074c0e90076363c1c3945b09fe4f9c9c0419183224f2407441918fb20204a75873322fa30cc9c28c4e83030f1c040c3c30c5e00dc8be80810e122dcc0c0418f89ca1e944244181808a221433394e882ff1cdc6be417b81061534424412f8cf635aa080cb2d1552542c604406f9df204045f3817b149604bc665820312e61c5439e8a5500de003cafd876b18f104065f3817b149630d45d387df0f2e1f74433812f1996080c38a873d1ada01bc8de93c90bb2003c0da86a30d6e1af408085a30d1235fa0bdc17b14aa0e744d18351179105ee1e18c7882eb273c9b7407d80fa020a0b2d07120d6168c7d2414f83c2059209cc243065504b60d581e71b2904760ef811d202a11e480d411d88fa120c808411b83ae1284041410988661a040414101827e19cc5b983991e3103de7dc8f870b463ed2006c00d0499030e01080230c5902e63838dcd0dd102ae39d80a3024e02041be80ab01722efc00288d9032e030a05cc0a3024e02ac01d961b0106028c083857b024e02ac01d80b9046605ec51f40b98dda1bc460940ab8106028c00780ab01d2041c2bd866b106a222c3998c3318261bc438540ab8146049c040837d015604e409b8bbf0172030e454897d2436234431483c30f7102e622280a28157028c9bb81268147290c05193c91475029e35b8728814703a451d408580f2047200cca830fd5003e007867b003232cc00c8aa700320214041807d00d6028c603800f172e029c33a8cb4814700640428b970106003c55380b91962160c05180ab020d028e00c80a3172e24fc0a0800f075e00149b4858d085a2cac0959451023632ca05cc00f017200640518085172e24fc0a083af000a4ddc2168b2b0256514450a8cb28173003c00c8aa7010a)))) (q (q (ReplayFast.packedGroup 6 0x2c0158005010a18bc34180290072013c01d8c9b0192300a027cb4501922c4201dc013010a001400f80cb001600ac0148039048201ac030866705f61ec4141803b04ae063201dc73d183500e65c98bb916ee25245804029802e020c009801f000a02140308029016a00e44ed8aff012e2e7201cc017010601840428005003e004c0a88029886601ac12080fb0c72215c3f083230dae00a439e8b130e9227ba014cc0d02022c3c04b89ea802f004c00f80cb001600ac002808500c219f43408025006e030430992e510ae1f84a729535017e048c31387490345004e0098061002e0542009c013003e032c005802b000a0184058867b0d022aac52e89bd1552028c551401780c23674009801f0196002c015800500c219ec3408083002e26ec52c8a8d1516025c54340179436184c0db8a648027007c065800b0056001404280250cf61a045658a67151e2bb45568a7d13e2020a005c08500c2002c067800b010a01840148061010a001401d867b001600e43408083009e005c009404f80d632fc0e38a0e802f01840428017079200ec33d800b007201ac33387f705f61064206403997d604ba014c8cb0169004e39e8b60801700ec3408085003e1bdc030804f00164fc401189550e2215542c6806b042e021c009400b810a00ec37b867b003e032c00b83eb009e1adc092872700521a04002800f00c20174388800b0106092c03582172c5203c406c8f3880171c44041824b119a040c3d28f770112021c07b806b01d600e480190071f2640340058e9280bb00ec37b801f12a9013e035803b0cf6001403088cd00761bdc394801f009e15344aa404f8076001433d824b010a007c55a8393140100ee00f80cb002e0fa40028085009e1c9c02e803b00f2023433e80b328ea07bc0378b7301060454ad8912b0da6575c424403b810a1a0c00b804f0e4e01840428025003e001417680c116e60e54125803b20120004249822c80bb005c0278727010a009400f800500ba022c24782ed0075022e00b804f0e4e0174042868280bb0214012801f0cfa02cc31f82ed16e611bc08a8a00809f018400b801f000a021402e8181009e02cc31d863f05da2dcc37f829d022a000477780ff0e7a07fa02ed1f900c2001400f80cb0d461adc01480a100ba022c01b94e52a6a02fc25d91828117007c06586b70052017400b83eb001e001428180b316e604548018abf02c9017635186b70142005c39186cb0d7e01840428025003e032c1f5800500ba00dc33e850301662dcc0868083032600040d684310116048c67b87fd103d0176042806f00c2007c065801707d6003c002862f024e06b402e87fd05da092c10c405d8c5e0014030805c814301bc030800f000a013c26e805d006d005e00b934480bb030410a4017802e007c02e86f70e22255202ec01f0729005e1cf86ff002e001400f80cb001e021402e86e706160c7c0a380a10fda013c0c040a1803e001403080a10cf61a04035811f2186092c92d8217027e15340948a3d031e053a050c061000a007c04280250302045433e806b0106064c00080ff031615d40d3953480bb007c065872b262e1ba458b85470e26018402e4017800a021403081f5073e028437f81250cf6013c0358016814302cc0fa8085024a1c8405040b3803e19ec1ca40a1803e1e041ca401f8166001400e8085078e1a0ca88831707ce0284059819b000a00741f68701010a01840d2801f0e221604062928d0291028600293e507ce0f1a04bc4330142025a059c19b000a0074030868100de00dc06080b3000a007434080c1006e066c0378701010a1a8c4b18289078e0f9ca88951b07ca25ac09240b382824f941f380b2803f020c1258683042e0674b9687a50112021c9d8811d01a6008400f80c3136e47b405b819f025906761258a4101b221720cdc0050abe0f1a0cccfcb0e223f720cbcaaf1666333c625951326fa57da059c0b316e253920c0c02f006d057e23992df084e0672092c1a1215e04948824127804a01bc01b818103ce077438b81de8197032c37b80850d0225ec4aa81f70296049c2a3934508d6224454980830cf61c440359405025221220a5c77708e5049e06586f712aa052c0428681010619ec388812700d64d1c42480870042007c0af414b81961a040cb86f70cf60214237967f159211640a580210642540406182e5024e08320cbc0cb0dee16344aa415f8186576a094c7a70251051e88d826c824f066c065c085032e001406586ff014e0b940fd87b7268d032e04280250196062c03581fc819701bc0308d9d0dfe021401281270332032a093c085004a18640a3812702be068a0a3c085004a1bd4a8587dd0fae217c3f1814707924e0cab04199872a070a0cbd66505da4a2a0c9c1e30325037603580dd0316000208ac005010a00941ca8b730002062c06e80ed83e602c206ec23d0386032a068cff31d2e0a947fc40858cea19c401b808500c30cf400a8037067a00ba01dcb73049603041ca8a00805f03740428061010618bc017803b0b5246f49e480d1001e01bc35182070f0a074c37594ce805f03740428061010618bc076806f032e003c0cc81af005e0454a3f88a9000a4ddc4bb961322ba562c42e4115822a037498a8199109a4424042822924d906be076806f032e003c0cc811501ba021403080830c1e2fe40d7947f0afa) (q (ReplayFast.packedGroup 6 0x19ec5408af1002e02cc4e48681002a2b5c03580bb010202c2059c01700d60f0c1e28a9f0ad60c3c19187dd10a6005456b85b525ca02ec33c8af4816305a424a8a9f078215aa057c679002d02ae04b8bf480ff005c03f8106814f029c00b81070e6e19ec015407f867a01fa053c01703d2011c053833d021e2f3456b85cb04820cac33a87dd01ea3542034c0170b2201a430340a7935a005a04fc09f014358a404480871e223c5406b8023010611cc789409f80fa36a204dc473005101762e1805c812b005c37c85c10b8615c496f80e8802304cc04a801080e7023c830405f80d6387c800827d2099016e33a8016808b1a0400b40378cf6005a017c08f0f463c4a014c01b008100965c78de9012e379a00ec0af175a023c83d8fa70b4641d200dc01b1c42023c834401b8106022c7114017805e00dc00d40158052060400a92c5002e00a4022801526ee4b3400e8671004a016c9438b73073218ec00595f30aae154409096770156055400080e501fe0aec057821b19f9016eb1480a6804b14dc00ac025008a00a400e90eb002a005c28c863d0c7e14f47e8809e804b005404d805f008a00a400b80252762029a012c09b0a32009400282b3008a00a400b839927621904372853d16e6005402f80a100e618c487188330422016a050c029008a005c1cc93b10c821b7428c853d16e6017c0bd8a18804b00a43388025002a011400b844b0c420e640028d8b04d201ac6ce807d01ba37ca04fcb730732085c1098fc91f96020c5b98399042e084c7e7409b808a00a400e405f80be0f0c02f8017022e4a1c89687ab01c6292409d845104be2b044f0405f8ce200a400b800b23221eac1cc80e304d60fcc0508205003d011633e818100530f5400bc0170cf600a2020d06d1c4e024483b4029813e005e05980170016529200bc51903020ebc05880170c221c1c0228615008200a429696e700bd00a600b86d7016204ac0a081810b1a001438385190c22011419287dd10a618541d7842d223a00a402f80b9013602740ca86a0805309e431c401783020ebc21680b1025600140a0800b016e00a4a28801714b902de059800b17c5017e09b805f000a08242f0843d107902ce0c0858d016249a40e240b1a6d20602051c133014502be83f90850b463ea2053c2170732062429d816c814704e49be8af8814319ec076409f802a006a01bc015006d020e23b8082812f11f4041409188f6020a047c47f01050236240808281171214041407b80f6020a042c487010502062be808280f31224041406f8b3e4492007c5b9001d01b62df800e80d31744007405d8a42003a02dc1612b5901669e181da809f0bac048404180be016201dc06b00d100e60358286805703f46a54029911a0a42013c88d01bd007e0358dc0803b002c2ea401b801653ca00bc73714d9004e39b84b68017002c009801b0d02020c33d8017001602140308141003a02d41e183c5004e22cc0fc830f0fba214c00f8b5f15ca0bec047401fa5ca2d840668ae6803b1cf400b401b802e02140308025003e032c00d801d006e0504a7280bf0e7a090c64e8040802f002c1e1801680370f14005401780160f140658141002e075c0d58085004a064400e80370c260f2a00bc00b078a1a0437b867b00160214030824b002e05041f6801f096e00a400d83c900561adc0538a17119200e46238b9b230e1f5c3f39229051258ec5398629029228041a587110b8d00e600b801f005219ec25b8141007200ec0368a948077005c00f8029028219ec030803b03f221dc596403b80721bdc0308085001619ec340801707da007c014801b0056029c35b8a1709fe128c1f7934f01b623241e484b70282092c04184d500762c745939177268e02bc0c291072e9213940e880f1236e217201dd35510aa215c41a87e108120cac36c812b29de4da4083403980c20214005867b0d02005c1f6801f0052006c01584b70282020c5388aff26aa215c9a387b505e655ba015c3c9096e0504125829b00564b94426885710c21f2c3f081f9007229c45c18aff0a5a0a2c0ba936b08c23fbc158830b05e60d2404f84e7034a19240684039896e4b9442b87e110aa20d40a08083032e0c8c36c94ef25b6041a015cc4717362cbc664830f0226461a00dc017003e00a40a086f70cf64f9417286a30036311c5cd8b2f155601a4664401b802e007c33d86f705ca4f943518029096e4b94426886100562e0c00d8afe8057005c00f8061028219ec25b80290dee0b9497288570fc207e442a883500564f94351950f07da1a04041800b010a065c1918c250db2128ca7781070bd6020441e402b828206c44628959129a0a3447d4029802e007c0a086f70cf6002c04284b7173a254c6638c49005216d4172842d02120fbc64d911901b500a65568b9d198e31241468cce803f0f0c00540178016004e1e180ca801702140308005003e004c00b8083005200ac005867b156a00e41258cc7096e32f4605850904ae3faa005c017003e032c0058005010a1a0c03c808d0dfe098c02d40398052005c009800b003e032c04280610cf61bdc55a826302be054455e80390e7a04ba01cc1c30e224702015c0290026007c065800b005600140428039007606d433d8bb6807700ec33d802503720db40e4403b9a4a2d0c1b68c1c807306cc33d8c988053005c009801f0196) (ReplayFast.packedGroup 6 0x3e8cd8000800f005c030800f01860a8401b824b002e0114030800f000e04fc17d807d018e3bb4b7a8da2802f003c00382a1027e085c00580370496030c00b8edf047a2f8a00bc2a101b2085c150824b1dbe002c39b8a46801f01ac0838007027e005c00c800f047a0cac3ef874b008a01f4021818328b202ec01b86c2801f000400c8217027e001c08396fd001e2aa200cc06b027e001c08380170542006400d8081006e12dc2459458803701ac05780c5155a12dc3a38aaa803304fc0038107002e08f4022806b06561f7c41a81070102443c0344017800229c400b804500fa02048cd81f0802f000410b80b501e6003e2bc919b1dd5001e055800b030d000e000919b0235000600580b900b6001c06880cf001e00dc00c801b0aaa15242a6813d01a6007400f8017001e050419680c108e6008c20780871c42370c7158da9009a019c0f28111029a1dcc0018221044600049a18e0a803f003c0a08df3002e10a200ec699002e11ca00dc03703aa006400780d1019e050400d8029000a03440078041019e00540a093b10142051410d808901aa021c010826728de5bd49e780cb003a07440288093052e012ca2a401d802a20c200dc019006e0344067801500364f3c02a401b801e03440678141005100660078033006e001c06880cf002a050489d8aef08a64884b798da9099637cc00284f103c237841e193c3039a573c8838267052e366470781771c3e0b541e7400781a2033c03e800701a2033c020808b0032003c0a0854d20e215542a48015019602c439f801f062e011a00cc0d1019e001c2aa920b27da0062003c0d1019e01dc06880cf000e023c020401980ea034406780bf02d9001e06880070aa2003c0a0807501a2033c0208029017e00ba003c037001e050400e907d001e050427c94af20f6019403a80d1019e00540208029003203e43d396f308a602740038f130036132c759816b1f96085c02c81a9038241440528fa705a2315200ec00f295e050403a80d1019e00540658041005200643d396f3013a001c49685011e26006c75990050a9600140b5804f1f96412410b93c300b2088c0d486c920a21a1444d4019801e52bc0a0907b00ea03440678015008200a43d38f130036152c0a980190786085c01281448037003c0a0802e8033003c0a0803500de03a200bc00f01ce373c06e400f808a01ac06880190aaa006406880df00824a1c2a8854b00b600dc00d803f019a59dc0008049002e003c01a887918fa182cb7e967d00fa018a007c041003607440078879003901260f58015015900d600e806c8033016c06880cf0172002c00c80e4803f017404a401980a600dc02480b900be014c0358019006e007c0688177006a0f148a28789025100d6029805f003201ac01b801f02ee03440668029006a0f14a6140358786052a00fc26b04d2039c01a921b0135006602984cb00be01ac0058037078a0f0c12583f300822fc400c94c300f2007c54180731c3d007e00586cb003d006600083f300a605dc541904d20020b341e78eaf039a006202fc0d121da01c4029809f006e002c0688041228644ec03590ef0042008c1348045280a035cadb83c508e6017c07790050106400a038c053012e01c204fc0370091025e022946e80e300dc0689143227607442728071093e034489d806b014213cc7b681571f9101c689d858b0786150c59c808880a70054029401f87e6007a029c06b00a5017e000825701a201c404b833b0662036c2038f6e80a7011402d80b901c2002c04f84ab015202f412b800100a60bb49fb929500bd027e070813f013d038609f821702ce5bf47714053a79e42a402989c501260b1c4e540bd8b9602a41e980ab817a04c40834097a0be020c8304051960204cc5a0401f8002007c0288b8480f34b7c90584dc808f05040234031815600c403c80971c6102ae719908f011a424a018ce35011e4242016c031005a008407082950d3500962fc8017804a01e40478016808f011c082403d807a02ac4fd403d84de2fd4046803c80131694004931a81d7002c05840478102011a072c0b10e6e1cd455440178332005a012c025002d038e08c801681bf0d5400b40dd83b2005a06dd593002d034ea3d801681a34d2400b40cf8b26005a066c70d002d032e37d801681931be400b40c58cfe005a061c73701610166085805880ab139402a8ac92de62752060c473002a537205fcaef0f4e005c38680088083005c03580c31f9e010405f815b002a4e240e580c08083005c022806b002a4e2402090830087020402180468083005c03580c31f9e07ac9c493c327da1ef475b878920a6005406081a90df202fc713804500ee01ec03e854b0aaa010401f8f15028a00dc22984cb07860f14052968b0ec2412c3e9873d05fd030e022806b017e389c0bc816b132e420c78a803f0aaa00a2060c06b017e389c10b813f1f9e05ac78a40bf80d602fc7e780c12106058c0b78f711e2a045c00a96748183127c00b806b22863adc05f8fcf276258a433180892dea3c54836900901aa414c0b7852f1d96420c1aa85550aa21d7419686fb20ee42142a588090f52104427b84690a3a190c0a48000817f02fc05c801728de4f0cb3991fd03da19e40ec40bf80d64674893946f1e2a3dc40ae849f210502e69c48016816f1f743d980390167011403e40b1802e))) (q (ReplayFast.packedGroup 5 0x283a001c00100b6331a000c001078a005400481070006003400c8037141a04d409f801f008a01f400886c3001e07c2004c03700160024000800d078a1cdc5264009802a06a405380030032007c05980128007003400180ea8003003401b800b16ce00540038015001a006400080eb001600dc5b5802b199a015c09982fb016e006a000c00d0002000e01b87371555000639b8037002a003400c84b7009a00d460581330196092c59780010c86007c1e18c470076332400780451dee23249d880090005003600a801d020e1cdc00a8019003a00b400b8107078a00345aa80b3004d00b600a800b15ad007e0228080803b006402280bb010214ca00cc0190e6e03ac00580372a820054005805b008a007c5e68bef0176184c0168081101a00540058bcd2cba0072016c015008a002c00f8bcd01760064586807d271e4e3404c401f8e6e006200ec3c513d100660228019006e2e6a00cc05b173a00640058ba2803300543098a71020e02ec00283910c72215c3da884d10b218bc12586f30002192c326845f04aa01f4040803905e6003c80b972d0079005e00a80a68027080c008400d802a01fa000c0170d46190c01f8005008a0004009803704960204006801902e602140468ef3202200542d24019800a00fc0008045006e020400686a30c86004c125804100865b64366400d8032012400a800c803300544d2824c80030114000401391920c5c00c4001800a00fc00786a3006e01041258033000201f46fe801315fa08f411f8b8a80271a8c020800f00fa190c18b802d0032013a000c6a3007e0104002800f0c86012c18b80190026000432480511c0d006606484250d9a530c239401380f6012c00280370d460104064800f003e00c400e8019002619240488f63207605640238f008027092c009901c803f019401f86a3005a001401b824b001e00d435486ab0c86014c80e84b707ae073c3d48f31003e40fa029c00f0c861a8c04781bf00a300b400f404b800a00fc38a871900a100ce002803704961a8c01f8041001e190c38a839d119201441e884b7203a37f4048807d0096297453880331555014632188c90d46010401896230d9900c60078030809f38fc324801f1c0d013639b804b802a041a024c01514e9011e00a8008803f007c0a18a5e80830114b7a86cc807f1a9401f80150081010e6f686491bed010602280370a5a1cdc6648107017602049048600807f1cdc5574035865a005a008c06b002100ce03580a28003038c000402f80d605c2014c06b02f900960359360804701aca28402180d6461a00fc34d000100761a48000803701ac19540198696000200bc3930001) (q (ReplayFast.packedGroup 2 0x2c8a004c0011afa1cdc0014007802a3542002c0050002000c005805b02fd001600a800100b6029c05d80190956001c017800514cd000e02d8003001a0114004400d802a000400c8003001a090408383c3189200843ee8853008a02ec9c783c51661003602d80011559002600a81070176000400c8aad0052) (ReplayFast.packedGroup 1 0x45006e016c0018001000a002c39b8006800b002c00480bb000a00640408133078a0f0c006830f0049003600080190046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36885 : (runProg 6 (evenMask 217) (s36885,get4 s36885 0) p36885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h94 h96 h104 h107 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s36885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,Z7522,(R u1 Z3 1)⟩,⟨(R u12 Z764 12),Z4978,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1614,(R Z5431 u96 96),Z1614,Z1614⟩,⟨(R u64 Z2473 64),Z6808,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3854,Z7755,(R (R Z188 u76 76) u84 84)⟩,⟨Z987,(R (R Z5087 u84 84) u90 90),Z987,Z987⟩,⟨Z1827,Z5586,Z1827,Z1827⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6931,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4275 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u56 56),(R Z5197 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u71 Z2019 71),Z5689,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3057 121),Z7103,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u12 Z571 12),Z4545,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u12 Z1406 12),(R Z5325 u90 90),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2259,Z5859,Z2259,Z2259⟩,⟨Z3437,Z7275,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3689,Z7568,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z5001,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5462,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6840,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z267,Z4055,(R Z7823 u104 104),Z267⟩,⟨Z1076,(R (R Z5115 u84 84) u96 96),Z1076,Z1076⟩,⟨(R Z1866 u104 104),(R Z5607 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2771 u125 125),Z6961,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4364,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u90 90),Z5229,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5736,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3254,Z7146,Z3254,Z3254⟩⟩,⟨⟨Z647,Z4687,Z647,Z647⟩,⟨Z1464,(R (R Z5350 u90 90) u96 96),Z1464,Z1464⟩,⟨Z2308,Z6733,Z2308,Z2308⟩,⟨Z3489,Z7349,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R Z7623 u104 104),(R u1 Z39 1)⟩,⟨Z879,Z5037,Z879,Z879⟩,⟨Z1744,(R Z5511 u96 96),Z1744,Z1744⟩,⟨(R (R Z2611 u118 118) u122 122),Z6866,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4138 u84 84) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R Z5134 u84 84),Z1114,Z1114⟩,⟨Z1919,(R Z5634 u96 96),Z1919,Z1919⟩,⟨(R u120 Z2860 120),Z7038,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4441 u96 96),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1363,Z5258,Z1363,Z1363⟩,⟨(R Z2186 u122 122),Z5770,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3319,Z7184,Z3319,Z3319⟩⟩,⟨⟨(R u94 Z681 94),(R Z4913 u84 84),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5374 u90 90),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2401,Z6753,Z2401,Z2401⟩,⟨Z3525,Z7424,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,Z7734,(R u65 Z71 65)⟩,⟨Z943,(R Z5063 u84 84),Z943,Z943⟩,⟨Z1771,Z5531,Z1771,Z1771⟩,⟨Z2651,Z6898,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z329 71),(R Z4186 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5170 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5661,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z7071,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4464 u96 96),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1389,Z5293,Z1389,Z1389⟩,⟨(R u107 Z2233 107),Z5826,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3378,Z7220,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R Z4945 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1579,(R Z5401 u90 90),Z1579,Z1579⟩,⟨(R u107 Z2438 107),Z6783,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3570,Z7489,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R Z7526 u104 104),(R u1 Z7 1)⟩,⟨(R u12 Z775 12),(R Z4983 u96 96),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u64 Z1625 64),(R Z5436 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6818,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3862,Z7765,(R (R Z192 u76 76) u84 84)⟩,⟨Z1023,(R Z5094 u84 84),Z1023,Z1023⟩,⟨Z1836,(R Z5591 u96 96),Z1836,Z1836⟩,⟨(R (R Z2740 u54 54) u61 61),Z6939,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4295 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5204 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2041,Z5694,Z2041,Z2041⟩,⟨Z3071,Z7121,Z3071,Z3071⟩⟩,⟨⟨Z612,Z4582,Z612,Z612⟩,⟨(R u12 Z1410 12),(R Z5333 u90 90),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u107 Z2269 107),Z5871,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3446,Z7295,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3694,Z7584,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z5011,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5482,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z6844,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z271,Z4074,Z271,Z271⟩,⟨Z1088,(R (R Z5120 u84 84) u96 96),Z1088,Z1088⟩,⟨Z1894,(R Z5612 u96 96),Z1894,Z1894⟩,⟨Z2842,Z6978,Z2842,Z2842⟩⟩,⟨⟨Z436,Z4383,Z436,Z436⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5237 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z5741,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7152,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z652,Z4704,Z652,Z652⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5355 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6738,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,(R Z7357 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,Z7645,(R u1 Z43 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5043,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1752,(R Z5516 u96 96),Z1752,Z1752⟩,⟨Z2632,Z6886,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z315 7),(R Z4143 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,(R Z5142 u84 84),Z1129,Z1129⟩,⟨Z1923,(R Z5639 u96 96),Z1923,Z1923⟩,⟨Z2877,Z7044,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z496 12),(R Z4446 u96 96),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1372,Z5267,Z1372,Z1372⟩,⟨(R u107 Z2217 107),Z5777,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3328,Z7193,Z3328,Z3328⟩⟩,⟨⟨Z689,(R Z4920 u84 84),Z689,Z689⟩,⟨Z1553,(R Z5378 u90 90),Z1553,Z1553⟩,⟨(R Z2423 u43 43),(R Z6759 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3533,Z7445,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3809,Z7741,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u84 84),(R Z5069 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1791 u43 43),Z5545,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2657,Z6905,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z333 71),Z4206,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R Z5176 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1981 7),Z5666,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7077 u104 104),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z556 12),Z4472,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1393,Z5301,Z1393,Z1393⟩,⟨(R u107 Z2237 107),Z5837,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3385,Z7244,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),(R Z4951 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1594,(R Z5407 u90 90),Z1594,Z1594⟩,⟨Z2443,(R Z6788 u104 104),Z2443,Z2443⟩,⟨Z3593,Z7494,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3658,Z7539,(R u1 Z14 1)⟩,⟨Z799,(R Z4987 u96 96),Z799,Z799⟩,⟨(R u1 Z1663 1),(R Z5441 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6830,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,Z7778,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z5100 u84 84),Z1049,Z1049⟩,⟨Z1848,(R Z5596 u96 96),Z1848,Z1848⟩,⟨Z2757,Z6947,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z389 1),(R Z4308 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),Z5211,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2055 u56 56),Z5700,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u116 Z3117 116),Z7129,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z625,Z4648,Z625,Z625⟩,⟨(R u12 Z1414 12),(R (R Z5340 u90 90) u96 96),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u107 Z2274 107),Z6717,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3452,Z7303,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,Z7591,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z5016,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z5493,Z1723,Z1723⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6849,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z289,Z4115,Z289,Z289⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5125 u84 84) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1899,(R Z5625 u96 96),Z1899,Z1899⟩,⟨(R Z2850 u56 56),Z6993,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u12 Z453 12),Z4416,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1347,(R Z5242 u96 96),Z1347,Z1347⟩,⟨(R (R Z2161 u46 46) u58 58),Z5749,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3263 u125 125),Z7157,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z663,Z4730,Z663,Z663⟩,⟨(R u94 Z1478 94),(R Z5361 u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2334,Z6742,Z2334,Z2334⟩,⟨Z3509,Z7400,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,Z7690,(R u65 Z63 65)⟩,⟨(R Z915 u90 90),Z5049,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1758,Z5521,Z1758,Z1758⟩,⟨(R u116 Z2642 116),Z6890,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4162 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z5150 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,(R Z5645 u96 96),Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z7049,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4451 u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1378,Z5273,Z1378,Z1378⟩,⟨(R u107 Z2222 107),Z5782,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3352,Z7203,Z3352,Z3352⟩⟩,⟨⟨(R Z700 u110 110),Z4931,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1557,(R Z5391 u90 90),Z1557,Z1557⟩,⟨(R u107 Z2428 107),Z6766,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3547,Z7449,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,Z7745,(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,(R (R (R Z5075 u84 84) u90 90) u96 96),Z972,Z972⟩,⟨(R u107 Z1808 107),Z5566,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6918,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4235,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5182 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),Z5671,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z7086,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z560 12),Z4486,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1397 12),Z5309,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u107 Z2241 107),Z5845,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3422,(R Z7252 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),Z4962,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1600 u96 96),(R Z5413 u90 90),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2454,Z6795,Z2454,Z2454⟩,⟨Z3610,Z7504,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7543,(R u1 Z18 1)⟩,⟨(R Z808 u96 96),Z4992,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u1 Z1675 1),Z5453,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),(R Z6834 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3903 u84 84),Z7800,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R Z5107 u84 84),Z1072,Z1072⟩,⟨(R u116 Z1858 116),(R Z5602 u96 96),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6953,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4318 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5220,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5707,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u64 Z3220 64),Z7134,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z635,Z4667,Z635,Z635⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5345 u90 90) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2282,Z6721,Z2282,Z2282⟩,⟨Z3458,Z7333,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7596,Z35⟩,⟨Z859,Z5030,Z859,Z859⟩,⟨Z1734,Z5502,Z1734,Z1734⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6858 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z295,(R (R Z4127 u84 84) u90 90),Z295,Z295⟩,⟨(R u94 Z1107 94),(R Z5130 u84 84),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1905,(R Z5630 u96 96),Z1905,Z1905⟩,⟨(R u120 Z2854 120),Z6997,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z484,(R Z4428 u96 96),Z484,Z484⟩,⟨Z1355,Z5248,Z1355,Z1355⟩,⟨Z2171,Z5766,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7164 u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4905 u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1485,(R Z5368 u90 90),Z1485,Z1485⟩,⟨(R (R Z2344 u110 110) u125 125),Z6747,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3519,Z7408,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R Z7707 u104 104),(R u65 Z67 65)⟩,⟨Z932,(R Z5058 u84 84),Z932,Z932⟩,⟨Z1762,Z5526,Z1762,Z1762⟩,⟨(R u116 Z2646 116),Z6894,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4176 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5165 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5652 u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z7061,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4456 u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1385,Z5287,Z1385,Z1385⟩,⟨(R u107 Z2226 107),Z5817,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3372,Z7208,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R Z4937 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,(R Z5396 u90 90),Z1566,Z1566⟩,⟨(R u107 Z2433 107),Z6775,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3564,(R Z7463 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3837,Z7750,(R u12 Z156 12)⟩,⟨Z978,(R (R Z5081 u84 84) u90 90),Z978,Z978⟩,⟨Z1820,Z5575,Z1820,Z1820⟩,⟨(R u116 Z2700 116),Z6925,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4263 u90 90) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1187,(R Z5192 u84 84),Z1187,Z1187⟩,⟨(R u7 Z1996 7),Z5685,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7092,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u12 Z564 12),Z4498,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u12 Z1402 12),(R Z5317 u90 90),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u12 Z2255 12),Z5852,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3428,Z7265,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),Z4969,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u96 96),Z5419,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2463,Z6800,Z2463,Z2463⟩,⟨Z3619,Z7515,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z7523,(R u1 Z4 1)⟩,⟨(R u12 Z770 12),(R Z4979 u96 96),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u64 Z1615 64),(R Z5432 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u64 Z2474 64),Z6811,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z189 u76 76),Z3858,(R Z7759 u104 104),(R Z189 u76 76)⟩,⟨(R Z992 u52 52),(R Z5088 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1829,(R Z5587 u96 96),Z1829,Z1829⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6932,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4283 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u56 56),(R Z5198 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u71 Z2021 71),Z5691,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7108,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u12 Z572 12),Z4562,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1407,(R (R Z5327 u90 90) u96 96),Z1407,Z1407⟩,⟨(R u12 Z2260 12),Z5862,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3439,Z7279,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3690,Z7578,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z5002,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5466,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z6841,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z268,(R Z4059 u90 90),(R Z7824 u104 104),Z268⟩,⟨Z1077,(R (R Z5116 u84 84) u96 96),Z1077,Z1077⟩,⟨Z1871,(R Z5609 u96 96),Z1871,Z1871⟩,⟨Z2825,Z6965,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R Z4371 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5230,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5737,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3255,(R Z7147 u104 104),Z3255,Z3255⟩⟩,⟨⟨Z649,Z4688,Z649,Z649⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5351 u90 90) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,Z6734,Z2310,Z2310⟩,⟨Z3491,Z7353,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3750,Z7633,(R u1 Z40 1)⟩,⟨Z882,Z5038,Z882,Z882⟩,⟨Z1746,(R Z5513 u96 96),Z1746,Z1746⟩,⟨Z2613,(R Z6874 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4139 u84 84) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u94 Z1116 94),(R Z5136 u84 84),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1920,(R Z5636 u96 96),Z1920,Z1920⟩,⟨Z2862,Z7039,Z2862,Z2862⟩⟩,⟨⟨(R Z491 u90 90),(R Z4442 u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1368,Z5262,Z1368,Z1368⟩,⟨(R (R Z2187 u110 110) u122 122),Z5772,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3321,Z7188,Z3321,Z3321⟩⟩,⟨⟨Z683,(R Z4914 u84 84),Z683,Z683⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5375 u90 90),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2404,Z6754,Z2404,Z2404⟩,⟨Z3527,Z7434,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3803,(R Z7736 u104 104),Z88⟩,⟨Z958,(R Z5065 u84 84),Z958,Z958⟩,⟨(R Z1787 u43 43),Z5535,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2652,Z6900,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z330 71),(R Z4191 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5171 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5662,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z7072,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4466 u96 96),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1390,Z5296,Z1390,Z1390⟩,⟨(R u107 Z2234 107),Z5827,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3380,Z7223,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R Z4946 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,(R Z5402 u90 90),Z1590,Z1590⟩,⟨(R u107 Z2439 107),Z6784,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3572,Z7490,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,Z7527,(R u1 Z11 1)⟩,⟨(R u12 Z777 12),(R Z4984 u96 96),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u64 Z1626 64),(R Z5437 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6819,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3863,Z7769,(R (R Z193 u76 76) u84 84)⟩,⟨Z1032,(R Z5095 u84 84),Z1032,Z1032⟩,⟨(R Z1844 u52 52),(R Z5592 u96 96),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6941 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4298 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5206 u90 90),Z1235,Z1235⟩,⟨Z2052,Z5696,Z2052,Z2052⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7123 u104 104),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z615,Z4583,Z615,Z615⟩,⟨(R u12 Z1411 12),(R Z5334 u90 90),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u107 Z2270 107),Z6713,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3447,Z7297,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,Z7588,(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z5013,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5487,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z6845,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z286,Z4095,Z286,Z286⟩,⟨(R Z1097 u30 30),(R (R Z5121 u84 84) u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1895,(R Z5613 u96 96),Z1895,Z1895⟩,⟨Z2843,Z6982,Z2843,Z2843⟩⟩,⟨⟨Z440,Z4391,Z440,Z440⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5239 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2136,Z5743,Z2136,Z2136⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7153 u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z653,Z4707,Z653,Z653⟩,⟨(R u94 Z1474 94),(R Z5356 u90 90),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6739,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3503,Z7366,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R Z7647 u104 104),(R u1 Z44 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5045,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1755,(R Z5517 u96 96),Z1755,Z1755⟩,⟨(R Z2634 u52 52),Z6887,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4144 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5143 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,(R Z5641 u96 96),Z1924,Z1924⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7046,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4447 u96 96),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1373,Z5269,Z1373,Z1373⟩,⟨(R u107 Z2219 107),Z5778,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3337,Z7195,Z3337,Z3337⟩⟩,⟨⟨(R u94 Z690 94),(R Z4921 u90 90),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1554,(R Z5380 u90 90),Z1554,Z1554⟩,⟨Z2425,Z6760,Z2425,Z2425⟩,⟨Z3534,Z7446,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3821,Z7742,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u84 84),(R Z5071 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z1796 107),Z5549,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2658,Z6906,Z2658,Z2658⟩⟩,⟨⟨Z334,Z4215,Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z5177 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1984 7),Z5667,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z7078,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z557 12),Z4474,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1394,Z5302,Z1394,Z1394⟩,⟨(R u107 Z2238 107),Z5838,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3386,Z7248,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),(R Z4953 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1595,(R Z5408 u90 90),Z1595,Z1595⟩,⟨(R u107 Z2444 107),Z6789,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3594,(R Z7496 u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,Z7540,(R u1 Z15 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4989 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u1 Z1666 1),(R Z5442 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6831,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R Z7787 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R Z5101 u84 84),Z1058,Z1058⟩,⟨(R u116 Z1852 116),(R Z5597 u96 96),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2758,Z6949,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z392 1),(R Z4310 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),Z5215,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨(R (R Z3120 u122 122) u128 128),Z7130,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z629,Z4654,Z629,Z629⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R Z5341 u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2276 107),Z6718,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3454,Z7310,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R Z7592 u104 104),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z5019,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,Z5495,Z1724,Z1724⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6851 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z291,Z4120,Z291,Z291⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5126 u84 84) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1900,(R Z5626 u96 96),Z1900,Z1900⟩,⟨Z2851,Z6994,Z2851,Z2851⟩⟩,⟨⟨(R u12 Z456 12),Z4419,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1349,(R Z5243 u96 96),Z1349,Z1349⟩,⟨(R (R Z2162 u46 46) u58 58),Z5752,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7158 u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z673 u30 30),Z4731,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u94 Z1479 94),(R Z5362 u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2336,(R Z6743 u104 104),Z2336,Z2336⟩,⟨Z3512,Z7401,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R Z7692 u104 104),(R u65 Z64 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5052,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1759,Z5522,Z1759,Z1759⟩,⟨(R u116 Z2643 116),Z6891,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4163 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z5151 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,(R Z5646 u96 96),Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z7054,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4452 u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1379,Z5275,Z1379,Z1379⟩,⟨(R u107 Z2223 107),Z5784,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3353,Z7204,Z3353,Z3353⟩⟩,⟨⟨Z705,Z4933,Z705,Z705⟩,⟨Z1560,(R Z5392 u90 90),Z1560,Z1560⟩,⟨Z2430,Z6767,Z2430,Z2430⟩,⟨Z3550,Z7450,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,Z7747,(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,(R (R Z5076 u84 84) u90 90),Z973,Z973⟩,⟨Z1814,Z5567,Z1814,Z1814⟩,⟨(R u116 Z2694 116),Z6919,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4247,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5185 u84 84),Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z5680,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),Z7088,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z561 12),Z4490,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1398,Z5312,Z1398,Z1398⟩,⟨Z2242,Z5846,Z2242,Z2242⟩,⟨Z3424,Z7253,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),Z4964,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1601 u96 96),(R Z5414 u90 90),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2459,Z6796,Z2459,Z2459⟩,⟨Z3611,Z7505,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3674,(R Z7547 u104 104),(R u65 Z19 65)⟩,⟨(R (R Z809 u76 76) u96 96),Z4995,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u65 Z1689 65),Z5457,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6835,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3931,(R Z7808 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,(R Z5108 u84 84),Z1073,Z1073⟩,⟨Z1859,(R Z5603 u96 96),Z1859,Z1859⟩,⟨(R (R Z2767 u118 118) u125 125),Z6955,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4319 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5221,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),Z5715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3221 64),Z7137,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z641,Z4668,Z641,Z641⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R Z5346 u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2285,Z6727,Z2285,Z2285⟩,⟨Z3469,Z7337,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,Z7608,(R u1 Z36 1)⟩,⟨Z864,Z5034,Z864,Z864⟩,⟨Z1735,Z5504,Z1735,Z1735⟩,⟨(R u116 Z2589 116),Z6859,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z296,(R (R Z4128 u84 84) u90 90),Z296,Z296⟩,⟨Z1108,(R Z5131 u84 84),Z1108,Z1108⟩,⟨Z1908,(R Z5631 u96 96),Z1908,Z1908⟩,⟨(R u120 Z2855 120),Z7005,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4431 u96 96),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1358,Z5251,Z1358,Z1358⟩,⟨Z2177,Z5767,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7166 u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4906 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1487,(R Z5369 u90 90),Z1487,Z1487⟩,⟨(R (R Z2345 u110 110) u125 125),Z6749,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3521,Z7412,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R Z7713 u104 104),(R u65 Z68 65)⟩,⟨Z938,(R Z5059 u84 84),Z938,Z938⟩,⟨Z1763,Z5527,Z1763,Z1763⟩,⟨(R u116 Z2647 116),Z6895,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4182 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5166 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z5653,Z1957,Z1957⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7063 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4461 u96 96),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1386,Z5290,Z1386,Z1386⟩,⟨(R u107 Z2228 107),Z5821,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3373,Z7211,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4939 u90 90) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R Z5397 u90 90),Z1574,Z1574⟩,⟨(R u107 Z2434 107),Z6779,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3566,(R Z7469 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3839,Z7751,(R u12 Z159 12)⟩,⟨Z981,(R (R Z5082 u84 84) u90 90),Z981,Z981⟩,⟨Z1822,Z5579,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6926,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4264 u90 90) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,(R Z5193 u90 90),Z1193,Z1193⟩,⟨(R u7 Z1997 7),Z5686,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z7097,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z565 12),Z4500,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1403,(R Z5319 u90 90),Z1403,Z1403⟩,⟨Z2256,Z5855,Z2256,Z2256⟩,⟨Z3430,(R Z7267 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),Z4971,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1605,Z5424,Z1605,Z1605⟩,⟨(R u64 Z2464 64),(R Z6801 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3620,Z7516,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7524,(R u1 Z5 1)⟩,⟨(R u12 Z771 12),(R Z4980 u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u64 Z1616 64),(R Z5433 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2487,(R Z6813 u104 104),Z2487,Z2487⟩⟩,⟨⟨(R Z190 u84 84),Z3859,(R Z7760 u104 104),(R Z190 u84 84)⟩,⟨(R Z994 u52 52),(R (R Z5089 u84 84) u96 96),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1831,(R Z5588 u96 96),Z1831,Z1831⟩,⟨Z2719,Z6934,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z363 71),(R Z4286 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1212 120),(R Z5200 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2022 71),Z5692,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z7112,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,Z4564,Z599,Z599⟩,⟨(R u12 Z1408 12),(R Z5328 u90 90),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u12 Z2261 12),Z5864,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3443,(R Z7283 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,Z7581,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z5008,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5469,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6842,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,Z4065,(R Z7845 u104 104),Z269⟩,⟨Z1079,(R (R Z5117 u84 84) u96 96),Z1079,Z1079⟩,⟨Z1879,(R Z5610 u96 96),Z1879,Z1879⟩,⟨Z2836,Z6972,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z430 65),(R Z4372 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5235 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5738,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3256,Z7148,Z3256,Z3256⟩⟩,⟨⟨Z650,Z4695,Z650,Z650⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5352 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2313,Z6735,Z2313,Z2313⟩,⟨Z3498,Z7354,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,Z7639,(R u1 Z41 1)⟩,⟨Z884,Z5040,Z884,Z884⟩,⟨Z1749,(R Z5514 u96 96),Z1749,Z1749⟩,⟨Z2625,Z6884,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4140 u84 84) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u94 Z1119 94),(R Z5137 u84 84),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1921,(R Z5637 u96 96),Z1921,Z1921⟩,⟨Z2865,Z7040,Z2865,Z2865⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4443 u96 96),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨(R (R Z2188 u110 110) u122 122),Z5773,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3325,Z7191,Z3325,Z3325⟩⟩,⟨⟨(R u94 Z684 94),(R Z4915 u84 84),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5376 u90 90),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2411,Z6755,Z2411,Z2411⟩,⟨Z3530,Z7440,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3805,Z7737,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u84 84),(R Z5066 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1788,Z5543,Z1788,Z1788⟩,⟨Z2655,Z6903,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z331 71),(R Z4203 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5172 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5664,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2962 121),Z7074,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z554 12),(R Z4467 u96 96),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1391,Z5297,Z1391,Z1391⟩,⟨(R u107 Z2235 107),Z5830,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3382,Z7227,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R Z4947 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,(R Z5404 u90 90),Z1591,Z1591⟩,⟨(R u107 Z2440 107),Z6785,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3574,Z7491,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,Z7528,(R u1 Z12 1)⟩,⟨Z782,(R Z4985 u96 96),Z782,Z782⟩,⟨(R Z1627 u30 30),(R Z5438 u96 96),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6825,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨Z194,Z3864,(R Z7771 u104 104),Z194⟩,⟨Z1044,(R Z5096 u84 84),Z1044,Z1044⟩,⟨Z1846,(R Z5593 u96 96),Z1846,Z1846⟩,⟨(R (R Z2743 u54 54) u61 61),Z6942,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4306 u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1239 57),(R Z5207 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2053 u56 56),Z5697,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u116 Z3105 116),Z7124,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z620,Z4631,Z620,Z620⟩,⟨Z1412,(R Z5338 u90 90),Z1412,Z1412⟩,⟨(R u107 Z2271 107),Z6715,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3449,Z7300,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,Z7589,(R u65 Z29 65)⟩,⟨(R u65 Z847 65),Z5014,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5488,Z1712,Z1712⟩,⟨Z2556,Z6847,Z2556,Z2556⟩⟩,⟨⟨Z287,Z4099,Z287,Z287⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5122 u84 84) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1897,(R Z5615 u96 96),Z1897,Z1897⟩,⟨(R Z2848 u56 56),Z6988,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z446,Z4403,Z446,Z446⟩,⟨Z1341,(R Z5240 u96 96),Z1341,Z1341⟩,⟨(R (R Z2157 u46 46) u58 58),Z5745,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7154,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z654,Z4714,Z654,Z654⟩,⟨(R u94 Z1475 94),(R Z5358 u90 90),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6740,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,(R Z7388 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,Z7688,(R u1 Z45 1)⟩,⟨(R Z913 u84 84),Z5046,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1756,(R Z5519 u96 96),Z1756,Z1756⟩,⟨(R Z2635 u52 52),Z6888,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4150 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5146 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,(R Z5642 u96 96),Z1925,Z1925⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7047,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4448 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1375,Z5270,Z1375,Z1375⟩,⟨(R u107 Z2220 107),Z5779,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3341,Z7198,Z3341,Z3341⟩⟩,⟨⟨(R u94 Z692 94),(R Z4924 u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1555,(R Z5381 u90 90),Z1555,Z1555⟩,⟨(R Z2426 u43 43),Z6764,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3545,Z7447,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3822,(R Z7743 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z5072 u84 84),Z969,Z969⟩,⟨(R u107 Z1799 107),Z5550,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2659,Z6907,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z335 7),Z4227,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5178 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),Z5668,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),Z7084,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z558 12),Z4476,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1395,Z5305,Z1395,Z1395⟩,⟨(R u107 Z2239 107),Z5841,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3388,Z7249,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),Z4956,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1597,(R Z5410 u90 90),Z1597,Z1597⟩,⟨(R u107 Z2446 107),Z6793,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3595,Z7497,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R Z7541 u104 104),(R u1 Z16 1)⟩,⟨(R Z806 u76 76),(R Z4990 u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1672 1),Z5447,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6832,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R Z7798 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,(R (R Z5102 u84 84) u96 96),Z1067,Z1067⟩,⟨Z1853,(R Z5598 u96 96),Z1853,Z1853⟩,⟨Z2761,Z6950,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z398 1),(R Z4311 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5216,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),Z5703,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3211,(R Z7132 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z631,Z4655,Z631,Z631⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5342 u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2279,Z6719,Z2279,Z2279⟩,⟨Z3455,Z7314,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,Z7593,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z5020,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,Z5497,Z1726,Z1726⟩,⟨(R (R Z2584 u52 52) u58 58),Z6852,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z292,(R Z4123 u84 84),Z292,Z292⟩,⟨Z1103,(R Z5127 u84 84),Z1103,Z1103⟩,⟨Z1902,(R Z5627 u96 96),Z1902,Z1902⟩,⟨(R u120 Z2852 120),Z6995,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z459,(R Z4422 u96 96),Z459,Z459⟩,⟨Z1352,(R Z5245 u96 96),Z1352,Z1352⟩,⟨Z2164,Z5761,Z2164,Z2164⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7159,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4732,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u94 Z1481 94),(R Z5363 u90 90),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2339,Z6744,Z2339,Z2339⟩,⟨Z3515,Z7405,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,Z7693,(R u65 Z65 65)⟩,⟨Z917,Z5053,Z917,Z917⟩,⟨Z1760,Z5524,Z1760,Z1760⟩,⟨(R u116 Z2644 116),Z6892,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4167 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R Z5155 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5648 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7056,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4454 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1381,Z5276,Z1381,Z1381⟩,⟨(R u107 Z2224 107),Z5785,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3357,Z7205,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),Z4935,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1562,(R Z5393 u90 90),Z1562,Z1562⟩,⟨Z2431,Z6768,Z2431,Z2431⟩,⟨Z3551,Z7457,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z7748,Z141⟩,⟨Z975,(R (R Z5078 u84 84) u90 90),Z975,Z975⟩,⟨Z1818,Z5570,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6920,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4248,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1183,(R Z5186 u84 84),Z1183,Z1183⟩,⟨(R u7 Z1993 7),Z5681,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z7090 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z562 12),Z4492,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1399,(R (R Z5314 u90 90) u96 96),Z1399,Z1399⟩,⟨Z2253,Z5848,Z2253,Z2253⟩,⟨Z3425,Z7254,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R Z4966 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1602 u96 96),(R Z5417 u90 90),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2461,Z6798,Z2461,Z2461⟩,⟨Z3613,Z7508,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z7548,(R u65 Z20 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4996,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u65 Z1692 65),Z5458,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z6838,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3947,(R Z7809 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,(R Z5113 u84 84),Z1074,Z1074⟩,⟨(R u116 Z1860 116),(R Z5604 u96 96),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6956,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4322,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5222 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z5716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,Z7141,Z3231,Z3231⟩⟩,⟨⟨Z644,Z4670,Z644,Z644⟩,⟨Z1447,(R (R Z5347 u90 90) u96 96),Z1447,Z1447⟩,⟨(R Z2294 u76 76),Z6731,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3472,Z7339,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R Z7613 u104 104),(R u1 Z37 1)⟩,⟨Z875,Z5035,Z875,Z875⟩,⟨Z1740,Z5508,Z1740,Z1740⟩,⟨(R u116 Z2590 116),(R Z6864 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z297,(R Z4130 u84 84),Z297,Z297⟩,⟨(R u94 Z1110 94),(R Z5132 u84 84),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1911,(R Z5632 u96 96),Z1911,Z1911⟩,⟨(R u120 Z2856 120),(R Z7017 u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4432 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1359,Z5256,Z1359,Z1359⟩,⟨(R (R Z2183 u110 110) u122 122),Z5768,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7169,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z679,(R (R Z4908 u84 84) u96 96),Z679,Z679⟩,⟨Z1490,(R Z5371 u90 90),Z1490,Z1490⟩,⟨(R (R Z2346 u110 110) u125 125),Z6750,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3522,Z7413,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R Z7723 u104 104),(R u65 Z69 65)⟩,⟨Z940,(R (R Z5060 u84 84) u96 96),Z940,Z940⟩,⟨Z1764,Z5528,Z1764,Z1764⟩,⟨(R u116 Z2648 116),(R Z6896 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4183 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z5167 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5655,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z7064,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4462 u96 96),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1387,Z5291,Z1387,Z1387⟩,⟨(R u107 Z2230 107),Z5822,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3375,Z7216,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R Z4940 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1577,(R Z5398 u90 90),Z1577,Z1577⟩,⟨Z2435,Z6780,Z2435,Z2435⟩,⟨Z3568,Z7470,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3840,Z7753,(R u12 Z161 12)⟩,⟨Z982,(R (R Z5083 u84 84) u90 90),Z982,Z982⟩,⟨Z1823,Z5580,Z1823,Z1823⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6927 u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4266 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1199,(R Z5194 u90 90),Z1199,Z1199⟩,⟨(R u71 Z2016 71),Z5687,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3055 121),Z7100,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z566 12),Z4506,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u12 Z1404 12),(R Z5320 u90 90),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2257 12),Z5856,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3433,(R Z7273 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z758,Z4972,Z758,Z758⟩,⟨Z1611,Z5426,Z1611,Z1611⟩,⟨(R u64 Z2471 64),Z6802,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3632,(R Z7517 u104 104),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7525,(R u1 Z6 1)⟩,⟨Z774,(R Z4981 u96 96),Z774,Z774⟩,⟨Z1623,(R Z5435 u96 96),Z1623,Z1623⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6814,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3861,(R Z7762 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z996 u52 52),(R Z5091 u84 84),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1833,(R Z5590 u96 96),Z1833,Z1833⟩,⟨Z2735,Z6936,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z365 71),(R Z4291 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1224 120),(R Z5201 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2023 71),Z5693,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7118,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z609,Z4571,Z609,Z609⟩,⟨Z1409,(R Z5330 u90 90),Z1409,Z1409⟩,⟨(R u12 Z2262 12),Z5868,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3445,Z7293,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,(R Z7583 u104 104),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z5010,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z5471,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R Z6843 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,(R Z4071 u96 96),Z270,Z270⟩,⟨Z1082,(R (R Z5119 u84 84) u96 96),Z1082,Z1082⟩,⟨Z1893,(R Z5611 u96 96),Z1893,Z1893⟩,⟨Z2838,Z6976,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z431 65),Z4375,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u58 58),(R Z5236 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2126 121),Z5739,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3257,Z7149,Z3257,Z3257⟩⟩,⟨⟨Z651,Z4703,Z651,Z651⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5353 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6737,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,Z7355,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7643,(R u1 Z42 1)⟩,⟨Z885,Z5041,Z885,Z885⟩,⟨Z1751,(R Z5515 u96 96),Z1751,Z1751⟩,⟨Z2630,Z6885,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z314 7),(R Z4142 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1125 u118 118),(R Z5138 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1922,(R Z5638 u96 96),Z1922,Z1922⟩,⟨Z2866,Z7043,Z2866,Z2866⟩⟩,⟨⟨Z493,(R Z4444 u96 96),Z493,Z493⟩,⟨Z1370,Z5266,Z1370,Z1370⟩,⟨(R u107 Z2216 107),Z5775,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3326,Z7192,Z3326,Z3326⟩⟩,⟨⟨(R u94 Z686 94),(R Z4919 u84 84),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),(R Z5377 u90 90),(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨Z2417,Z6757,Z2417,Z2417⟩,⟨Z3531,Z7444,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,Z7740,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),(R Z5068 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1790 u43 43),Z5544,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2656,Z6904,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z332 71),(R Z4204 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5173 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,Z5665,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z7075,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4468 u96 96),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1392,Z5298,Z1392,Z1392⟩,⟨(R u107 Z2236 107),Z5831,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3384,Z7241,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R Z4950 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1592,(R Z5406 u90 90),Z1592,Z1592⟩,⟨Z2441,Z6786,Z2441,Z2441⟩,⟨Z3589,Z7492,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,Z7530,(R u1 Z13 1)⟩,⟨Z788,(R Z4986 u96 96),Z788,Z788⟩,⟨Z1659,(R Z5439 u96 96),Z1659,Z1659⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6829,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R Z7777 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z5097 u84 84),Z1046,Z1046⟩,⟨(R u116 Z1847 116),(R Z5594 u96 96),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6946,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R Z4307 u90 90),Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5209 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2054 u56 56),Z5698,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u116 Z3106 116),Z7128,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z621,Z4643,Z621,Z621⟩,⟨(R u12 Z1413 12),(R Z5339 u90 90),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u107 Z2273 107),Z6716,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3451,(R Z7302 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,Z7590,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z5015,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1715,Z5492,Z1715,Z1715⟩,⟨Z2560,Z6848,Z2560,Z2560⟩⟩,⟨⟨Z288,Z4103,Z288,Z288⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5123 u84 84) u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1898,(R Z5616 u96 96),Z1898,Z1898⟩,⟨(R Z2849 u56 56),Z6992,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u12 Z452 12),Z4415,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1346,(R Z5241 u96 96),Z1346,Z1346⟩,⟨(R (R Z2159 u46 46) u58 58),Z5748,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7155,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z657,Z4716,Z657,Z657⟩,⟨(R u94 Z1476 94),(R Z5359 u90 90),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2332,Z6741,Z2332,Z2332⟩,⟨Z3506,Z7398,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,Z7689,(R u65 Z62 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5047,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1757,(R Z5520 u96 96),Z1757,Z1757⟩,⟨(R u116 Z2640 116),Z6889,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4151 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z5149 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,(R Z5643 u96 96),Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R Z7048 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4450 u96 96),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1376,Z5271,Z1376,Z1376⟩,⟨(R u107 Z2221 107),Z5781,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3351,Z7202,Z3351,Z3351⟩⟩,⟨⟨(R u94 Z695 94),Z4927,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1556,(R Z5390 u90 90),Z1556,Z1556⟩,⟨(R Z2427 u43 43),Z6765,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3546,(R Z7448 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,Z7744,(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R (R Z5073 u84 84) u90 90),Z971,Z971⟩,⟨(R u107 Z1805 107),Z5564,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2665,Z6910,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z336 7),Z4231,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5181 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),Z5670,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z7085,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z559 12),Z4485,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1396,Z5308,Z1396,Z1396⟩,⟨(R u107 Z2240 107),Z5842,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3390,Z7250,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),Z4959,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1598,(R Z5411 u90 90),Z1598,Z1598⟩,⟨Z2451,Z6794,Z2451,Z2451⟩,⟨Z3606,Z7502,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,Z7542,(R u1 Z17 1)⟩,⟨(R (R Z807 u76 76) u96 96),Z4991,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u1 Z1674 1),Z5452,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2515 57),Z6833,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,Z7799,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z5103 u84 84),Z1070,Z1070⟩,⟨(R u116 Z1854 116),(R Z5601 u96 96),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2764,Z6952,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z415 65),(R Z4312 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z5218,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2102 57),Z5704,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z3219 64),Z7133,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z632,Z4666,Z632,Z632⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5344 u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2280,Z6720,Z2280,Z2280⟩,⟨Z3456,Z7322,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,Z7594,(R u65 Z34 65)⟩,⟨(R u65 Z856 65),Z5029,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z5501,Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),Z6856,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z294,(R (R Z4126 u84 84) u90 90),Z294,Z294⟩,⟨(R u94 Z1104 94),(R Z5128 u84 84),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1903,(R Z5628 u96 96),Z1903,Z1903⟩,⟨(R u120 Z2853 120),(R Z6996 u104 104),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨Z473,(R Z4423 u96 96),Z473,Z473⟩,⟨Z1353,(R Z5246 u96 96),Z1353,Z1353⟩,⟨Z2166,Z5762,Z2166,Z2166⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7163 u104 104),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4904 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1484,(R Z5367 u90 90),Z1484,Z1484⟩,⟨(R (R Z2342 u110 110) u125 125),Z6745,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3517,Z7407,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,Z7705,(R u65 Z66 65)⟩,⟨Z926,Z5056,Z926,Z926⟩,⟨Z1761,Z5525,Z1761,Z1761⟩,⟨(R u116 Z2645 116),Z6893,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4172 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5156 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5649 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z7058,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4455 u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1384,Z5285,Z1384,Z1384⟩,⟨(R u107 Z2225 107),Z5788,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3359,Z7206,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),Z4936,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1563,(R Z5395 u90 90),Z1563,Z1563⟩,⟨(R u107 Z2432 107),Z6769,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3563,Z7461,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3833,(R Z7749 u104 104),(R u12 Z155 12)⟩,⟨Z976,(R (R Z5080 u84 84) u90 90),Z976,Z976⟩,⟨Z1819,Z5571,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6922,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4262 u90 90) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,(R Z5188 u84 84),Z1184,Z1184⟩,⟨(R u7 Z1995 7),Z5683,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),Z7091,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z563 12),Z4494,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u12 Z1400 12),(R Z5316 u90 90),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2254,Z5849,Z2254,Z2254⟩,⟨Z3427,Z7258,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),Z4967,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u96 96),(R Z5418 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u64 Z2462 64),Z6799,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3615,Z7512,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R Z7557 u104 104),(R u65 Z21 65)⟩,⟨Z811,Z5000,Z811,Z811⟩,⟨(R u65 Z1694 65),Z5460,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6839,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z3955,Z7822,Z247⟩,⟨Z1075,(R Z5114 u84 84),Z1075,Z1075⟩,⟨(R u116 Z1864 116),(R Z5606 u96 96),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6958,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4342,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z5228,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z5733,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3237 u61 61),Z7145,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z646,Z4671,Z646,Z646⟩,⟨Z1461,(R (R Z5348 u90 90) u96 96),Z1461,Z1461⟩,⟨Z2295,Z6732,Z2295,Z2295⟩,⟨Z3475,Z7347,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,Z7614,(R u1 Z38 1)⟩,⟨Z877,Z5036,Z877,Z877⟩,⟨Z1743,(R Z5509 u96 96),Z1743,Z1743⟩,⟨(R u116 Z2602 116),Z6865,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z298,(R Z4131 u84 84),Z298,Z298⟩,⟨(R u94 Z1113 94),(R Z5133 u84 84),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1914,(R Z5633 u96 96),Z1914,Z1914⟩,⟨(R u120 Z2859 120),Z7037,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4440 u96 96),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1361,Z5257,Z1361,Z1361⟩,⟨(R (R Z2185 u110 110) u122 122),Z5769,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3318,Z7176,Z3318,Z3318⟩⟩,⟨⟨Z680,(R Z4911 u84 84),Z680,Z680⟩,⟨(R Z1499 u125 125),(R Z5372 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),Z6751,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3524,Z7419,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,Z7733,(R u65 Z70 65)⟩,⟨Z942,(R Z5061 u84 84),Z942,Z942⟩,⟨Z1765,Z5530,Z1765,Z1765⟩,⟨(R u116 Z2649 116),Z6897,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4184 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5168 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5656,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2956 121),Z7068,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4463 u96 96),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1388,Z5292,Z1388,Z1388⟩,⟨(R u107 Z2232 107),Z5823,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3376,Z7217,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),(R Z4944 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1578,(R Z5399 u90 90),Z1578,Z1578⟩,⟨Z2437,Z6782,Z2437,Z2437⟩,⟨Z3569,(R Z7479 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z164,Z3841,(R Z7754 u104 104),Z164⟩,⟨Z984,(R (R Z5086 u84 84) u90 90),Z984,Z984⟩,⟨Z1825,Z5582,Z1825,Z1825⟩,⟨(R u116 Z2706 116),Z6928,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4267 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1203,(R (R Z5195 u90 90) u96 96),Z1203,Z1203⟩,⟨(R u71 Z2018 71),Z5688,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7102 u104 104),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u12 Z569 12),Z4510,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1405,(R Z5321 u90 90),Z1405,Z1405⟩,⟨(R u12 Z2258 12),Z5858,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3434,Z7274,Z3434,Z3434⟩⟩,⟨⟨Z761,Z4977,Z761,Z761⟩,⟨Z1612,Z5429,Z1612,Z1612⟩,⟨Z2472,Z6807,Z2472,Z2472⟩,⟨Z3633,Z7518,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36885 ok36885)
