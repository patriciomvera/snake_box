import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s22752 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6051198663690790535176) (lf 155653) (lf 155653)) (node (lf 7315267621) (lf 936856480001851440) (lf 7315267621) (lf 7315267621)) (lf 122060489179290) (lf 3375445)) (node (node (lf 14027071633) (lf 7674755336560062316552) (lf 14027071633) (lf 14027071633)) (lf 17114325151) (lf 13208400242012188328006) (lf 8855193843688383250456)) (node (node (lf 972861642219094152) (lf 7231817312605183361044) (lf 972861642219094152) (lf 972861642219094152)) (lf 58829979623499) (lf 140203773485263) (lf 9150638995239772962856)) (node (node (lf 1351717) (lf 6051252716781923729434) (lf 1351717) (lf 1351717)) (lf 123709085573325) (lf 140204243271902) (lf 8412724216084984234060))) (node (node (node (lf 9463472261) (lf 8781343808202534502408) (lf 9463472261) (lf 9463472261)) (node (lf 12819226795) (lf 8191327250706466537534) (lf 12819226795) (lf 12819226795)) (lf 1144037465621479582) (lf 3375461)) (node (node (lf 5704425491) (lf 7010429357724455305228) (lf 5704425491) (lf 5704425491)) (lf 15235375299) (lf 8121032805) (lf 8412634115505134338072)) (node (node (lf 156132798840852) (lf 7305649324896429572116) (lf 156132798840852) (lf 156132798840852)) (lf 1053962173263995074) (lf 16175186152) (lf 131955086458956)) (node (node (lf 100617059377319) (lf 8191093047033168429088) (lf 100617059377319) (lf 100617059377319)) (lf 14295916739) (lf 3244303) (lf 9371999948313946046548))) (node (node (node (lf 92368641532036) (lf 7969732104954111623176) (lf 92368641532036) (lf 92368641532036)) (node (lf 3691307031) (lf 8781695125257353756746) (lf 3691307031) (lf 3691307031)) (lf 123709958062288) (lf 3441009)) (node (node (lf 819742003801809042) (lf 6051225687487578062860) (lf 819742003801809042) (lf 819742003801809042)) (lf 1026932878448541828) (lf 13355938164705535475786) (lf 9150611964845915668504)) (node (node (lf 14966595743) (lf 7969885233938512265236) (lf 14966595743) (lf 14966595743)) (lf 114362968260748) (lf 958565) (lf 2031736)) (node (node (lf 57727112241161) (lf 7305793448880598712356) (lf 57727112241161) (lf 57727112241161)) (lf 118761551593620) (lf 3227943) (lf 136355548954736))) (node (node (node (lf 1695903) (lf 1071931485487235080) (lf 1695903) (lf 1695903)) (lf 8120623129) (lf 55531981545509) (lf 3441021)) (node (node (lf 1677893641) (lf 7453250294686092181516) (lf 1677893641) (lf 1677893641)) (lf 5436399625) (lf 7584194637) (lf 8855355982071061905448)) (node (node (lf 15100813465) (lf 765694403246637078) (lf 15100813465) (lf 15100813465)) (lf 14966989007) (lf 136905775456473) (lf 139654620758136)) (node (node (lf 127554691580068) (lf 7969849215037097885734) (lf 127554691580068) (lf 127554691580068)) (lf 123159866671256) (lf 3391803) (lf 666609718516678668)))) (node (node (node (node (lf 1204357) (lf 7969660047360073564168) (lf 1204357) (lf 1204357)) (node (lf 1351139265060569100) (lf 1071971067906097200) (lf 1351139265060569100) (lf 1351139265060569100)) (lf 69825498701915) (lf 3490133)) (node (node (lf 1812127763) (lf 8781587002582412951560) (lf 1812127763) (lf 1812127763)) (lf 1564833) (lf 7584161893) (lf 1245208)) (node (node (lf 745499) (lf 6051252713483388846100) (lf 745499) (lf 745499)) (lf 12175328519692063694914) (lf 1080995317913600174) (lf 112162400469046)) (node (node (lf 125905424130211) (lf 7674566195271317061658) (lf 125905424130211) (lf 125905424130211)) (lf 123709085556881) (lf 1148553160883421374) (lf 8855464088253328293964))) (node (node (node (lf 10000375941) (lf 7231844327605877866504) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 7969930296323065118788) (lf 16040583343) (lf 16040583343)) (lf 1843297) (lf 3506533)) (node (node (lf 83572884127876) (lf 7674512144379207122956) (lf 83572884127876) (lf 83572884127876)) (lf 6778626117) (lf 136905372803301) (lf 8634031073187070640152)) (node (node (lf 2214846487) (lf 765693303735009300) (lf 2214846487) (lf 2214846487)) (lf 44535388921869) (lf 974947) (lf 119860995244116)) (node (node (lf 100067236446375) (lf 6272640672762163413028) (lf 100067236446375) (lf 100067236446375)) (lf 981901281160872082) (lf 3162391) (lf 136354072559706))) (node (node (node (lf 630797) (lf 7231871349203642138632) (lf 630797) (lf 630797)) (node (lf 100617327796375) (lf 8560289168072744091736) (lf 100617327796375) (lf 100617327796375)) (lf 123709555343520) (lf 3252619)) (node (node (lf 100066162565266) (lf 7674539165976971395084) (lf 100066162565266) (lf 100066162565266)) (lf 1630279) (lf 131407411962027) (lf 116559507521576)) (node (node (lf 12819095703) (lf 8560226080294565445652) (lf 12819095703) (lf 12819095703)) (lf 5436465227) (lf 991351) (lf 131956025983066)) (node (node (lf 2751766537) (lf 8560181053094384680996) (lf 2751766537) (lf 2751766537)) (lf 8120901717) (lf 3457325) (lf 9371972933313251541088))) (node (node (node (lf 5435957261) (lf 7969849198544423469064) (lf 5435957261) (lf 5435957261)) (lf 1405189058061467672) (lf 128108474425541) (lf 3359103)) (node (node (lf 5972959257) (lf 1044912086343614476) (lf 5972959257) (lf 5972959257)) (lf 5973352517) (lf 893005) (lf 9371900844932887904296)) (node (node (lf 2617548835) (lf 7969849206241004863510) (lf 2617548835) (lf 2617548835)) (lf 16040714443) (lf 16712007896) (lf 8855392018564662329398)) (node (node (lf 1400875) (lf 7674737338654227218470) (lf 1400875) (lf 1400875)) (lf 1794139) (lf 3244351) (lf 5682227753418909384712)))) (node (node (node (node (lf 1597587) (lf 675614714117668872) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 1071978764487606320) (lf 4228259887) (lf 4228259887)) (lf 140202833862875) (lf 3490139)) (node (node (lf 14161191059) (lf 8781650052977196253192) (lf 14161191059) (lf 14161191059)) (lf 13356277955) (lf 8121098345) (lf 136349643374616)) (node (node (lf 119857371898002) (lf 7231844334202947633172) (lf 119857371898002) (lf 119857371898002)) (lf 120410282221763) (lf 62129856913457) (lf 131953610063926)) (node (node (lf 1026913085091496068) (lf 7674701303260138422298) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1008921229322190992) (lf 3318163) (lf 119860995244116))) (node (node (node (lf 13221666949) (lf 8191075019440519381000) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 8781623064364780814404) (lf 1466419) (lf 1466419)) (lf 53332287299617) (lf 3457383)) (node (node (lf 116558232961156) (lf 8781316788803793485836) (lf 116558232961156) (lf 116558232961156)) (lf 125907840311491) (lf 136355549880548) (lf 128653061865496)) (node (node (lf 4228112411) (lf 8781415872393642328084) (lf 4228112411) (lf 4228112411)) (lf 12249124497688531386380) (lf 2023651) (lf 131955623329876)) (node (node (lf 2751782949) (lf 8560036937906308562980) (lf 2751782949) (lf 2751782949)) (lf 12544308436063486509076) (lf 3490077) (lf 139653010145376))) (node (node (node (lf 13691388045) (lf 8560036922513145774088) (lf 13691388045) (lf 13691388045)) (lf 135801968320663) (lf 876643) (lf 3449251)) (node (node (lf 18143619768329) (lf 7231844329804901122060) (lf 18143619768329) (lf 18143619768329)) (lf 1687751) (lf 130857655943338) (lf 131952670539816)) (node (node (lf 6509830175) (lf 8191048005539336503318) (lf 6509830175) (lf 6509830175)) (lf 5302214727) (lf 974903) (lf 136354475212896)) (node (node (lf 7046832169) (lf 8560262117887677497380) (lf 7046832169) (lf 7046832169)) (lf 6510288921) (lf 3260721) (lf 9371999957110039068772))) (node (node (node (lf 3288604689) (lf 7969876220142187741192) (lf 3288604689) (lf 3288604689)) (lf 172626681348122) (lf 127558718603460) (lf 3473791)) (node (node (lf 119307817394327) (lf 8781695091172493295628) (lf 119307817394327) (lf 119307817394327)) (lf 5973254153) (lf 8523751535) (lf 131952670539816)) (node (node (lf 12013838499) (lf 7453367393773962166294) (lf 12013838499) (lf 12013838499)) (lf 8781650092566125297862) (lf 1720444884563640414) (lf 8634103147273783115830)) (node (node (lf 128654538793122) (lf 8560262118987189125158) (lf 128654538793122) (lf 128654538793122)) (lf 1558297154224209946) (lf 3490121) (lf 630578717843881992)))) (node (node (node (node (lf 872488965) (lf 7969669054559328321544) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 7969876249829001691198) (lf 4228243495) (lf 4228243495)) (lf 140202699612367) (lf 3408225)) (node (node (lf 12013756563) (lf 6051198665889813790732) (lf 12013756563) (lf 12013756563)) (lf 13624729795) (lf 8121032745) (lf 9150404799263056248856)) (node (node (lf 2214813717) (lf 8191075026037589147668) (lf 2214813717) (lf 2214813717)) (lf 129207314768067) (lf 13577312605488510992432) (lf 1671244)) (node (node (lf 3691323431) (lf 8781650062872800903194) (lf 3691323431) (lf 3691323431)) (lf 1080987069898653840) (lf 3227913) (lf 131955623329876))) (node (node (node (lf 84122371432581) (lf 738665108900970504) (lf 84122371432581) (lf 84122371432581)) (node (lf 100067571941522) (lf 8191327255104513048646) (lf 100067571941522) (lf 100067571941522)) (lf 123710025179345) (lf 3457387)) (node (node (lf 1252030385236410391) (lf 7231799293808627335180) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 125907840311429) (lf 136355549880488) (lf 8412724187497681911832)) (node (node (lf 6375858207) (lf 972858889278455828) (lf 6375858207) (lf 6375858207)) (lf 112713566560397) (lf 1859763) (lf 1835104)) (node (node (lf 26940786663433) (lf 882795691481890852) (lf 26940786663433) (lf 26940786663433)) (lf 119311307415701) (lf 3277089) (lf 139653278580836))) (node (node (node (lf 1302673) (lf 936823494652854280) (lf 1302673) (lf 1302673)) (lf 1107986125593821334) (lf 15772442819) (lf 3219847)) (node (node (lf 48929945346057) (lf 7231862344203410636812) (lf 48929945346057) (lf 48929945346057)) (lf 7047012421) (lf 7315742821) (lf 7822338313941447966760)) (node (node (lf 123705863954585) (lf 738672805482364950) (lf 123705863954585) (lf 123705863954585)) (lf 7449731143) (lf 139654621749430) (lf 139653278580836)) (node (node (lf 128104447402149) (lf 891803990382477350) (lf 128104447402149) (lf 128104447402149)) (lf 123709622493337) (lf 3227961) (lf 9150666053121420951658))) (node (node (node (lf 10805715085) (lf 7969885227341442498568) (lf 10805715085) (lf 10805715085)) (lf 12819292335) (lf 7449944135) (lf 92369177608216)) (node (node (lf 119307280490633) (lf 7969669061156398088212) (lf 119307280490633) (lf 119307280490633)) (lf 7047094281) (lf 132507192090831) (lf 8634085125178692206632)) (node (node (lf 15235080355) (lf 8781541974282720559126) (lf 15235080355) (lf 15235080355)) (lf 7583965261) (lf 140204310388959) (lf 123158993305676)) (node (node (lf 3288686605) (lf 1044928579018031146) (lf 3288686605) (lf 3288686605)) (lf 122610245001371) (lf 3391821) (lf 8781280757807751200776))))) (node (node (node (node (node (lf 286725) (lf 6272559592575707807752) (lf 286725) (lf 286725)) (node (lf 7315267597) (lf 936857579513495600) (lf 7315267597) (lf 7315267597)) (lf 120410617757850) (lf 3391829)) (node (node (lf 936836693155217544) (lf 7969930263337716285448) (lf 936836693155217544) (lf 936836693155217544)) (lf 140200551833775) (lf 13208400242012188327974) (lf 100065759117336)) (node (node (lf 972865490711134344) (lf 7305604288900155785236) (lf 972865490711134344) (lf 972865490711134344)) (lf 12175256455500821782594) (lf 140203773485231) (lf 9371999924124690235432)) (node (node (lf 6778298403) (lf 6125039693076896153626) (lf 6778298403) (lf 6778298403)) (lf 132505178595533) (lf 140204243271870) (lf 9150593979034708475980))) (node (node (node (lf 10000343173) (lf 6051252706886319079432) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 7674737355146901635140) (lf 16040452267) (lf 16040452267)) (lf 9371954918371161129118) (lf 3391845)) (node (node (lf 5704458261) (lf 7231790286609372577804) (lf 5704458261) (lf 5704458261)) (lf 1613893) (lf 7047258153) (lf 8855355973274968883224)) (node (node (lf 156132798791692) (lf 7674584206371291693076) (lf 156132798791692) (lf 156132798791692)) (lf 1053962173398212802) (lf 16175186128) (lf 136353133035596)) (node (node (lf 819750800968704162) (lf 747685502295261216) (lf 819750800968704162) (lf 819750800968704162)) (lf 14295916691) (lf 3260687) (lf 9372026969911710318676))) (node (node (node (lf 92369178402948) (lf 8191093033839028895752) (lf 92369178402948) (lf 92369178402948)) (node (lf 34638307581975) (lf 8560262142076933308496) (lf 34638307581975) (lf 34638307581975)) (lf 123709958062240) (lf 3457393)) (node (node (lf 86871620378770) (lf 6125012663782550487052) (lf 86871620378770) (lf 86871620378770)) (lf 1026937276495052932) (lf 13355938164705535475754) (lf 9371972893730832941080)) (node (node (lf 10671579287) (lf 8560181044298291658772) (lf 10671579287) (lf 10671579287)) (lf 112713499443340) (lf 958549) (lf 2080894)) (node (node (lf 3288670245) (lf 7674728330355460833316) (lf 3288670245) (lf 3288670245)) (lf 1777753) (lf 3260711) (lf 139654083887216))) (node (node (node (lf 1695919) (lf 7231979435594699227144) (lf 1695919) (lf 1695919)) (lf 8120508441) (lf 107598678076773038304280644) (lf 3473789)) (node (node (lf 5972893717) (lf 7969759128750899150860) (lf 5972893717) (lf 5972893717)) (lf 7047159879) (lf 925805) (lf 9150503887250951602216)) (node (node (lf 15100813457) (lf 972859988790083606) (lf 15100813457) (lf 15100813457)) (lf 16040730831) (lf 136905708339416) (lf 8265060179407863906358)) (node (node (lf 1044928033423917192) (lf 8560145025396877279270) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 136354006204568) (lf 3473723) (lf 90167805607972)))) (node (node (node (node (lf 1335429) (lf 5903633718300100444168) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 999917870841004080) (lf 1433647) (lf 1433647)) (lf 53332690034719) (lf 3359067)) (node (node (lf 10134659219) (lf 8191327221019652587528) (lf 10134659219) (lf 10134659219)) (lf 1556640) (lf 8121032805) (lf 119856968712216)) (node (node (lf 6107160603) (lf 6125039689778361270292) (lf 6107160603) (lf 6107160603)) (lf 113813212455107) (lf 1144046262788145326) (lf 116560447045686)) (node (node (lf 125905424130181) (lf 7969714100451206758426) (lf 125905424130181) (lf 125905424130181)) (lf 132505178579089) (lf 3187075) (lf 9150611993433217990732))) (node (node (node (lf 11074117765) (lf 7305631303900850290696) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260774) (lf 8560226106682844512324) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 53332690018385) (lf 3359079)) (node (node (lf 954846693886673028) (lf 7969660049559096819724) (lf 954846693886673028) (lf 954846693886673028)) (lf 6778691653) (lf 132506789388457) (lf 119856968712216)) (node (node (lf 4228128799) (lf 7231889370199221420052) (lf 4228128799) (lf 4228128799)) (lf 42336231399437) (lf 974931) (lf 123159530176596)) (node (node (lf 100067236438178) (lf 747687701318516772) (lf 100067236438178) (lf 100067236438178)) (lf 1744981) (lf 3227927) (lf 125359358771296))) (node (node (node (lf 112709673787525) (lf 7305658325498614562824) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015642742935) (lf 8781695136252470034526) (lf 105015642742935) (lf 105015642742935)) (lf 1859683) (lf 3375481)) (node (node (lf 1253401) (lf 7969687071156861091852) (lf 1253401) (lf 1253401)) (lf 13826056386) (lf 131407411765419) (lf 1376296)) (node (node (lf 14966579351) (lf 8560262109091584475156) (lf 14966579351) (lf 14966579351)) (lf 5436465223) (lf 8121147447) (lf 136354072559706)) (node (node (lf 7046766629) (lf 8191291207615796346916) (lf 7046766629) (lf 7046766629)) (lf 5973385241) (lf 3522861) (lf 9150666047623862812768))) (node (node (node (lf 2214731785) (lf 7305793433487435923464) (lf 2214731785) (lf 2214731785)) (lf 4228210715) (lf 128108474425509) (lf 3383707)) (node (node (lf 5972893705) (lf 8191291194421656813580) (lf 5972893705) (lf 5972893705)) (lf 7047094341) (lf 1957999) (lf 119858042454056)) (node (node (lf 2886000675) (lf 8191210135125922136086) (lf 2886000675) (lf 2886000675)) (lf 14966972615) (lf 25502318700) (lf 123157516910646)) (node (node (lf 876587) (lf 8560226090190170095654) (lf 876587) (lf 876587)) (lf 52232909840411) (lf 3309887) (lf 5903588682303826657288)))) (node (node (node (node (lf 1597603) (lf 7231799291609604079624) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 1071984262045827120) (lf 7449485359) (lf 7449485359)) (lf 123710025195679) (lf 3277151)) (node (node (lf 10403111059) (lf 5534689831825006821388) (lf 10403111059) (lf 10403111059)) (lf 13624713411) (lf 925801) (lf 139648178307096)) (node (node (lf 14631026843) (lf 7305631310497920057364) (lf 14631026843) (lf 14631026843)) (lf 129206375243971) (lf 62129856716849) (lf 136351656640566)) (node (node (lf 125355399856260) (lf 8191210137324945391642) (lf 125355399856260) (lf 125355399856260)) (lf 1080978823360118928) (lf 3482023) (lf 123159530176596))) (node (node (node (lf 13221798021) (lf 8781370829800298774536) (lf 13221798021) (lf 13221798021)) (node (lf 450611) (lf 7969930297422576746566) (lf 450611) (lf 450611)) (lf 1585320401457315920) (lf 3359083)) (node (node (lf 116558434312324) (lf 6051207673089068548108) (lf 116558434312324) (lf 116558434312324)) (lf 125908377182403) (lf 1117024664621449384) (lf 131951596797976)) (node (node (lf 6375596059) (lf 882786895388868628) (lf 6375596059) (lf 6375596059)) (lf 12249124497688531337228) (lf 2023635) (lf 136353669906516)) (node (node (lf 22542605918217) (lf 7231889378995314442276) (lf 22542605918217) (lf 22542605918217)) (lf 119311307530437) (lf 3522845) (lf 128658162139236))) (node (node (node (lf 13691363460) (lf 765686706665242632) (lf 13691363460) (lf 13691363460)) (lf 855784546461073558) (lf 15772459235) (lf 3473785)) (node (node (lf 2214797335) (lf 7305631306099873546252) (lf 2214797335) (lf 2214797335)) (lf 13826056386) (lf 129207784521898) (lf 136350717116456)) (node (node (lf 6509830169) (lf 7969714098252183502870) (lf 6509830169) (lf 6509830169)) (lf 6375989323) (lf 17114800375) (lf 139653010145376)) (node (node (lf 57727649128457) (lf 8781650068370359042084) (lf 57727649128457) (lf 57727649128457)) (lf 66526963769369) (lf 3309873) (lf 9150666049822886068324))) (node (node (node (lf 5436088337) (lf 8191237149027105013768) (lf 5436088337) (lf 5436088337)) (lf 1564735) (lf 127558718603428) (lf 3506559)) (node (node (lf 119307280507017) (lf 5903633724897170210836) (lf 119307280507017) (lf 119307280507017)) (lf 7046995977) (lf 69826572574799) (lf 136350717116456)) (node (node (lf 15235063971) (lf 7674728322658879438870) (lf 15235063971) (lf 15235063971)) (lf 1712209) (lf 1720444884563640382) (lf 8412670172889455689804)) (node (node (lf 15704899755) (lf 8560289140584953397286) (lf 15704899755) (lf 15704899755)) (lf 1558295504352788506) (lf 3195211) (lf 7231754255613330292744)))) (node (node (node (node (lf 1409359877) (lf 8191029983444245594120) (lf 1409359877) (lf 1409359877)) (node (lf 7449468967) (lf 7674737351848366751806) (lf 7449468967) (lf 7449468967)) (lf 140202699612319) (lf 3440993)) (node (node (lf 14161240211) (lf 6124985642184786214924) (lf 14161240211) (lf 14161240211)) (lf 14161600707) (lf 860201) (lf 7822338305145354944536)) (node (node (lf 2214813709) (lf 6272631656766815633428) (lf 2214813709) (lf 2214813709)) (lf 981897982156300482) (lf 13577312604388730732592) (lf 123158993305676)) (node (node (lf 10846928735012546469922) (lf 6125057710773940551712) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1728595) (lf 3260681) (lf 136353669906516))) (node (node (node (lf 92919001391241) (lf 7231862342004387381256) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 8560262136579375169606) (lf 1499191) (lf 1499191)) (lf 123710025179297) (lf 3285391)) (node (node (lf 1252030385236402194) (lf 7453160222693544607756) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 125908377182341) (lf 1117024664621449384) (lf 8855446045267516456984)) (node (node (lf 10805829787) (lf 7453367392674450538516) (lf 10805829787) (lf 10805829787)) (lf 114912724033677) (lf 1728691) (lf 1867876)) (node (node (lf 57727649128487) (lf 972867685371478052) (lf 57727649128487) (lf 57727649128487)) (lf 118761551708356) (lf 3293473) (lf 131957099724906))) (node (node (node (lf 1433745) (lf 972852292208689160) (lf 1433745) (lf 1433745)) (lf 1107989974220062870) (lf 15772442787) (lf 3375485)) (node (node (lf 5972893719) (lf 7969732107153134878732) (lf 5972893719) (lf 5972893719)) (lf 4765294601) (lf 7315742797) (lf 112161460944936)) (node (node (lf 15100813471) (lf 7969732112650693017622) (lf 15100813471) (lf 15100813471)) (lf 7449862223) (lf 2039929) (lf 136355146301546)) (node (node (lf 128104447402121) (lf 972868784883105830) (lf 128104447402121) (lf 128104447402121)) (lf 136903762026649) (lf 3277113) (lf 9372026982006338224234))) (node (node (node (lf 14026940557) (lf 8191246156226359771144) (lf 14026940557) (lf 14026940557)) (lf 12819292319) (lf 7449944103) (lf 8043537104443686584344)) (node (node (lf 119307817394313) (lf 8191029990041315360788) (lf 119307817394313) (lf 119307817394313)) (lf 7047159817) (lf 132507192090799) (lf 8855464068462118993960)) (node (node (lf 12013887651) (lf 7674755344256643710998) (lf 12013887651) (lf 12013887651)) (lf 62128917192781) (lf 140204310388927) (lf 125358016593996)) (node (node (lf 7315267627) (lf 8191327239711350259754) (lf 7315267627) (lf 7315267627)) (lf 120410684874907) (lf 3457357) (lf 5534689829625983565832))))) (node (node (node (node (node (lf 286739) (lf 666607514862911496) (lf 286739) (lf 286739)) (node (lf 1351139265060618252) (lf 1071965570347876400) (lf 1351139265060618252) (lf 1351139265060618252)) (lf 999919527894007962) (lf 3424597)) (node (node (lf 1204243) (lf 8191291192222633558024) (lf 1204243) (lf 1204243)) (lf 140200551833759) (lf 13208400238713250562086) (lf 112160387203096)) (node (node (lf 972865490711117960) (lf 7674539170375017906196) (lf 972865490711117960) (lf 972865490711117960)) (lf 12175328513094859710530) (lf 1144046262788374734) (lf 9150666016837537234984)) (node (node (lf 6778331173) (lf 7231844337501482516506) (lf 6778331173) (lf 6778331173)) (lf 132506252353743) (lf 140204243140798) (lf 9371954907919625748556))) (node (node (node (lf 11074084997) (lf 6125039683181291503624) (lf 11074084997) (lf 11074084997)) (node (lf 12819226791) (lf 7969885260326791331908) (lf 12819226791) (lf 12819226791)) (lf 1144037465621381278) (lf 3424613)) (node (node (lf 117108257235091) (lf 7305577262904345001996) (lf 117108257235091) (lf 117108257235091)) (lf 55531042021443) (lf 8121098345) (lf 116558433779736)) (node (node (lf 1302559) (lf 7969732111551181389844) (lf 1302559) (lf 1302559)) (lf 1679437) (lf 16175136976) (lf 139651667968076)) (node (node (lf 95668787273890) (lf 8191291205416773091360) (lf 95668787273890) (lf 95668787273890)) (lf 14698569923) (lf 3293455) (lf 125358956118106))) (node (node (node (lf 92369178460297) (lf 8560027915313891016712) (lf 92369178460297) (lf 92369178460297)) (node (lf 105015642841255) (lf 8560289163674697580624) (lf 105015642841255) (lf 105015642841255)) (lf 123709957996704) (lf 3482023)) (node (node (lf 100065759912082) (lf 7231817308207136849932) (lf 100065759912082) (lf 100065759912082)) (lf 8412670172895966150788) (lf 13355938164705535279146) (lf 100066832859176)) (node (node (lf 12819095707) (lf 7674755343157132083220) (lf 12819095707) (lf 12819095707)) (lf 114362968211596) (lf 2023543) (lf 123159932829786)) (node (node (lf 26940786647049) (lf 7674737337554715590692) (lf 26940786647049) (lf 26940786647049)) (lf 6510288981) (lf 3309863) (lf 139654620758136))) (node (node (node (lf 113261375897744) (lf 7305766411889671651336) (lf 113261375897744) (lf 113261375897744)) (lf 171527438139416) (lf 107598678076773038304280612) (lf 3506557)) (node (node (lf 2214797321) (lf 8560054939110678544396) (lf 2214797321) (lf 2214797321)) (lf 5973270537) (lf 7315693645) (lf 116559507521576)) (node (node (lf 1008894837821472912) (lf 1044917583901753366) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 13893198023) (lf 16712122600) (lf 8855355989767643299894)) (node (node (lf 127554691580040) (lf 7305793449980110340134) (lf 127554691580040) (lf 127554691580040)) (lf 136354476007576) (lf 3522875) (lf 1044949470611832912)))) (node (node (node (node (lf 1597573) (lf 6051207670890045292552) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 1044953867785797680) (lf 3288719403) (lf 3288719403)) (lf 12913288357932668928030) (lf 3391835)) (node (node (lf 10403094675) (lf 8560262102494514708488) (lf 10403094675) (lf 10403094675)) (lf 5033730115) (lf 860261) (lf 125354526933016)) (node (node (lf 120407194820755) (lf 6272613642368306118676) (lf 120407194820755) (lf 120407194820755)) (lf 120410416455883) (lf 1144045712696787118) (lf 1490998)) (node (node (lf 92370051022980) (lf 8191093043734633545754) (lf 92370051022980) (lf 92370051022980)) (lf 132506252353681) (lf 3195139) (lf 8855491109851092566092))) (node (node (node (lf 13221601413) (lf 7674566185375712411656) (lf 13221601413) (lf 13221601413)) (node (lf 7583703081) (lf 8191327254005001420868) (lf 7583703081) (lf 7583703081)) (lf 53332690018337) (lf 3408231)) (node (node (lf 116558434312338) (lf 8191020978444014092300) (lf 116558434312338) (lf 116558434312338)) (lf 55531042086981) (lf 136904835899561) (lf 123155503644696)) (node (node (lf 6375612447) (lf 7674611227969055965204) (lf 6375612447) (lf 6375612447)) (lf 44535388872717) (lf 811091) (lf 125358553464916)) (node (node (lf 1384489) (lf 7231871364596804927524) (lf 1384489) (lf 1384489)) (lf 12544308436063486623812) (lf 3277079) (lf 131956428636256))) (node (node (node (lf 9664831620) (lf 7674593206973476683784) (lf 9664831620) (lf 9664831620)) (lf 135802505322663) (lf 827491) (lf 3408249)) (node (node (lf 13745439023113) (lf 6051252709085342334988) (lf 13745439023113) (lf 13745439023113)) (lf 13826056386) (lf 130857656139978) (lf 123156577386536)) (node (node (lf 14966841503) (lf 8781695095570539806740) (lf 14966841503) (lf 14966841503)) (lf 6376005711) (lf 1040503) (lf 125359358771296)) (node (node (lf 57727112224777) (lf 8560226089090658467876) (lf 57727112224777) (lf 57727112224777)) (lf 66526426865689) (lf 3178801) (lf 8855491123045232099428))) (node (node (node (lf 3288473609) (lf 7453367386077380771848) (lf 3288473609) (lf 3288473609)) (lf 172627486720042) (lf 125909316706469) (lf 3408255)) (node (node (lf 88520954929301) (lf 8191327223218675843084) (lf 88520954929301) (lf 88520954929301)) (lf 5436383241) (lf 7584211051) (lf 123156577386536)) (node (node (lf 11208532131) (lf 8560145016600784257046) (lf 11208532131) (lf 11208532131)) (lf 16040714439) (lf 2089087) (lf 128655075131446)) (node (node (lf 129204361715875) (lf 8781587019075087368230) (lf 129204361715875) (lf 129204361715875)) (lf 1558297154224275530) (lf 3350935) (lf 6051162634893771505672)))) (node (node (node (node (lf 106663500726404) (lf 7305586267904576503816) (lf 106663500726404) (lf 106663500726404)) (node (lf 3154468903) (lf 7305793463174249873470) (lf 3154468903) (lf 3154468903)) (lf 140202833862863) (lf 3318163)) (node (node (lf 12013723795) (lf 5682263784414951669772) (lf 12013723795) (lf 12013723795)) (lf 14161584323) (lf 7584161833) (lf 7527091320773662916632)) (node (node (lf 14631002258) (lf 7674566191972782178324) (lf 14631002258) (lf 14631002258)) (lf 129207314784459) (lf 62129454063665) (lf 139650191573046)) (node (node (lf 125355601207428) (lf 8191291202118238208026) (lf 125355601207428) (lf 125355601207428)) (lf 8855446076609906966672) (lf 3514795) (lf 125358553464916))) (node (node (node (lf 1122313) (lf 6125057697579801018376) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 8560226107782356140102) (lf 12282388643) (lf 12282388643)) (lf 1585320401457315872) (lf 3391851)) (node (node (lf 10256632915856673923090) (lf 6272568601973985820684) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 125908377247941) (lf 131957033566376) (lf 136349643374616)) (node (node (lf 4228112407) (lf 891794094777827348) (lf 4228112407) (lf 4228112407)) (lf 114912724082885) (lf 2023603) (lf 139652204838996)) (node (node (lf 57727112241189) (lf 7969759141945038684196) (lf 57727112241189) (lf 57727112241189)) (lf 119311307530389) (lf 3178785) (lf 131956697071716))) (node (node (node (lf 385041) (lf 882780298319101960) (lf 385041) (lf 385041)) (lf 1107989974220161190) (lf 15369789635) (lf 3506553)) (node (node (lf 48930482233367) (lf 7674566187574735667212) (lf 48930482233367) (lf 48930482233367)) (lf 5436399685) (lf 1071985919098699946) (lf 139649252048936)) (node (node (lf 10625756950164884619280) (lf 8191075027137100775446) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 7449731147) (lf 16712130743) (lf 131956697071716)) (node (node (lf 7046766601) (lf 8560054953404329705510) (lf 7046766601) (lf 7046766601)) (lf 8120901657) (lf 3178809) (lf 9372026978707803340900))) (node (node (node (lf 5436219409) (lf 8560172030501967134728) (lf 5436219409) (lf 5436219409)) (lf 8523341879) (lf 125909249589412) (lf 92369177608216)) (node (node (lf 88520954912905) (lf 7305586274501646270484) (lf 88520954912905) (lf 88520954912905)) (lf 7047159889) (lf 8523735147) (lf 139649252048936)) (node (node (lf 11476983971) (lf 8781532967083465801750) (lf 11476983971) (lf 11476983971)) (lf 62128917192783) (lf 1720444884563509310) (lf 8634031101774372962380)) (node (node (lf 15704875170) (lf 8781695105466144456742) (lf 15704875170) (lf 15704875170)) (lf 122610245066955) (lf 3342667) (lf 7453115184498247565320)))) (node (node (node (node (lf 2483101701) (lf 8781325793804024987656) (lf 2483101701) (lf 2483101701)) (node (lf 7449600047) (lf 7969885257028256448574) (lf 7449600047) (lf 7449600047)) (lf 1144037465621479630) (lf 3490145)) (node (node (lf 7748434236364146507923) (lf 6272559594774731063308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15235342531) (lf 66528037642341) (lf 112160387203096)) (node (node (lf 1812111373) (lf 738671705970737172) (lf 1812111373) (lf 1812111373)) (lf 1053955576194228418) (lf 132507192074449) (lf 125358016593996)) (node (node (lf 96218610196643) (lf 6272631663363885400096) (lf 96218610196643) (lf 96218610196643)) (lf 6107603027) (lf 3293449) (lf 139652204838996))) (node (node (node (lf 756688309946753156) (lf 7305649318299359805448) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 4228309031) (lf 8781623065464292442182) (lf 4228309031) (lf 4228309031)) (lf 123710025113761) (lf 3375473)) (node (node (lf 100615582834835) (lf 7674521151578461880332) (lf 100615582834835) (lf 100615582834835)) (lf 1026937276964839618) (lf 1925227) (lf 8634103130781108699160)) (node (node (lf 10805829783) (lf 7674728321559367811092) (lf 10805829783) (lf 10805829783)) (lf 114362968260804) (lf 135255098540210) (lf 1917034)) (node (node (lf 2751782921) (lf 999889283538354212) (lf 2751782921) (lf 2751782921)) (lf 118761551708308) (lf 3162407) (lf 136355146301546))) (node (node (node (lf 1695889) (lf 999873890375565320) (lf 1695889) (lf 1695889)) (lf 3691323417) (lf 1053967672365564066) (lf 3391869)) (node (node (lf 18143619751945) (lf 8560027917512914272268) (lf 18143619751945) (lf 18143619751945)) (lf 5973352519) (lf 893035) (lf 8412634124301227360296)) (node (node (lf 10805780625) (lf 7969741119849947774998) (lf 10805780625) (lf 10805780625)) (lf 14027448523) (lf 8121032793) (lf 136355548954736)) (node (node (lf 128104447385737) (lf 999890383049981990) (lf 128104447385737) (lf 128104447385737)) (lf 136904298930329) (lf 3309881) (lf 9372063010803357253738))) (node (node (node (lf 10805715081) (lf 8560181037701221892104) (lf 10805715081) (lf 10805715081)) (lf 17114325175) (lf 7047012391) (lf 8412471985918548705304)) (node (node (lf 720660063086346376) (lf 6051225691885624573972) (lf 720660063086346376) (lf 720660063086346376)) (lf 12101532535098593280008) (lf 140203907735759) (lf 9150611973642008690728)) (node (node (lf 15235113123) (lf 8560226081394077073430) (lf 15235113123) (lf 15235113123)) (lf 7584096337) (lf 140204310257855) (lf 131955086458956)) (node (node (lf 2885984269) (lf 1044939574134423600) (lf 2885984269) (lf 2885984269)) (lf 122060489244874) (lf 3490125) (lf 5682263782215928414216))))) (node (node (node (node (node (lf 1161964990027153412) (lf 7674512142180183867400) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1351139264657915916) (lf 999913472794427440) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 1826911) (lf 3473749)) (node (node (lf 1543675923) (lf 8560226073697495678984) (lf 1543675923) (lf 1543675923)) (lf 1144019320927797406) (lf 1908841) (lf 116558433779736)) (node (node (lf 1269787) (lf 7969687075554907602964) (lf 1269787) (lf 1269787)) (lf 12175328519692063703115) (lf 1144046262788374702) (lf 9372026945722454507560)) (node (node (lf 6778298373) (lf 7305631313796454940698) (lf 6778298373) (lf 6778298373)) (lf 132506252353741) (lf 140203706269886) (lf 8634103159368411021388))) (node (node (node (lf 13221568645) (lf 720650710391455752) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 8560181070686570725444) (lf 16040452263) (lf 16040452263)) (lf 1144036915530023070) (lf 3457381)) (node (node (lf 117108257235077) (lf 7453151215494289850380) (lf 117108257235077) (lf 117108257235077)) (lf 5704884293) (lf 7584161833) (lf 8265096191712208519192)) (node (node (lf 2214846491) (lf 8191093040436098662420) (lf 2214846491) (lf 2214846491)) (lf 44535388921925) (lf 974965) (lf 1736788)) (node (node (lf 100066833784994) (lf 8191327234213792120864) (lf 100066833784994) (lf 100066833784994)) (lf 14698569875) (lf 3326223) (lf 131956025983066))) (node (node (node (lf 1155085) (lf 747672308155727880) (lf 1155085) (lf 1155085)) (node (lf 105015642841239) (lf 8781695128555888640080) (lf 105015642841239) (lf 105015642841239)) (lf 1013431976446263456) (lf 3506547)) (node (node (lf 100066162573463) (lf 7305604284502109274124) (lf 100066162573463) (lf 100066162573463)) (lf 1026937276964839556) (lf 131407411962059) (lf 112161460944936)) (node (node (lf 14966579355) (lf 8191291198819703324692) (lf 14966579355) (lf 14966579355)) (lf 1695823) (lf 8523817079) (lf 128657491050586)) (node (node (lf 57727649128485) (lf 8191246171619522560036) (lf 57727649128485) (lf 57727649128485)) (lf 66526963769429) (lf 3326247) (lf 8855464099248444571744))) (node (node (node (lf 1187857) (lf 7674701293364533772296) (lf 1187857) (lf 1187857)) (lf 171531867439144) (lf 107598678076773038304034852) (lf 3539325)) (node (node (lf 48930482233353) (lf 972854491231944716) (lf 48930482233353) (lf 48930482233353)) (lf 7047012361) (lf 893029) (lf 8412670153098246389800)) (node (node (lf 1335331) (lf 1071939182068629526) (lf 1335331) (lf 1335331)) (lf 14966972619) (lf 16712122584) (lf 116560447045686)) (node (node (lf 127554691563656) (lf 7674728331454972461094) (lf 127554691563656) (lf 127554691563656)) (lf 1117015867454554264) (lf 3162431) (lf 5460866824533992112136)))) (node (node (node (node (lf 1335443) (lf 6124994647185017716744) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 1044957166320730160) (lf 3288719399) (lf 3288719399)) (lf 123710025195727) (lf 3473755)) (node (node (lf 12013707411) (lf 8781623031379431981064) (lf 12013707411) (lf 12013707411)) (lf 5033746499) (lf 7047258153) (lf 131951596797976)) (node (node (lf 10604470418) (lf 720657307461222420) (lf 10604470418) (lf 10604470418)) (lf 129206509478091) (lf 1974385) (lf 125356540198966)) (node (node (lf 125355601207458) (lf 1071941381091885082) (lf 125355601207458) (lf 125355601207458)) (lf 1080987069898670284) (lf 3252619) (lf 9150666036628746534988))) (node (node (node (lf 11074183301) (lf 7969714090555602108424) (lf 11074183301) (lf 11074183301)) (node (lf 11216124826914795094032) (lf 8560262135479863541828) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 53332689952801) (lf 3424615)) (node (node (lf 954846693886673028) (lf 8559955859918876213260) (lf 954846693886673028) (lf 954846693886673028)) (lf 117111747289283) (lf 136905372803241) (lf 125354526933016)) (node (node (lf 2080595991) (lf 7969759133148945661972) (lf 2080595991) (lf 2080595991)) (lf 12249124497688531386436) (lf 13651122103079349665842) (lf 128657088397396)) (node (node (lf 26940786663461) (lf 7969741127546529169444) (lf 26940786663461) (lf 26940786663461)) (lf 12544308436063486623764) (lf 3293463) (lf 136354475212896))) (node (node (node (lf 112159850864772) (lf 7969741112153366380552) (lf 112159850864772) (lf 112159850864772)) (lf 135802505322647) (lf 7181475939) (lf 3424633)) (node (node (lf 1677910037) (lf 6125039685380314759180) (lf 1677910037) (lf 1677910037)) (lf 1630402) (lf 130857656139946) (lf 125355600674856)) (node (node (lf 1318945) (lf 7010456384819777716246) (lf 1318945) (lf 1318945)) (lf 7449747535) (lf 8523800631) (lf 131956428636256)) (node (node (lf 3288670217) (lf 8191327236412815376420) (lf 3288670217) (lf 3288670217)) (lf 8120967257) (lf 3244337) (lf 9150639028225121796196))) (node (node (node (lf 5435957257) (lf 7674728314962298044424) (lf 5435957257) (lf 5435957257)) (lf 172627486720026) (lf 128108474179749) (lf 3441023)) (node (node (lf 88520954929289) (lf 8560262104693537964044) (lf 88520954929289) (lf 88520954929289)) (lf 7047159877) (lf 69826572574827) (lf 125355600674856)) (node (node (lf 11476967587) (lf 7305793441184017317910) (lf 11476967587) (lf 11476967587)) (lf 16040845519) (lf 69826438225983) (lf 9371954895824997842998)) (node (node (lf 11678343330) (lf 8191327237512327004198) (lf 11678343330) (lf 11678343330)) (lf 1558297154224275482) (lf 3547567) (lf 6272523563778688778248)))) (node (node (node (node (lf 1089541) (lf 7674521149379438624776) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 7674728344649111994430) (lf 4228243499) (lf 4228243499)) (lf 140202833862815) (lf 3375457)) (node (node (lf 14161207443) (lf 5903624713299868942348) (lf 14161207443) (lf 14161207443)) (lf 15235326147) (lf 991337) (lf 8855256894083166552088)) (node (node (lf 119857371898002) (lf 7969714097152671875092) (lf 119857371898002) (lf 119857371898002)) (lf 129207314800843) (lf 13577312605488510992464) (lf 116561923440716)) (node (node (lf 1368103) (lf 8191327230915257237530) (lf 1368103) (lf 1368103)) (lf 1080987069898670224) (lf 3178761) (lf 128657088397396))) (node (node (node (lf 9740061028098951421956) (lf 6272631650169745866760) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12282388627) (lf 8781587036667273412678) (lf 12282388627) (lf 12282388627)) (lf 1585320401054597152) (lf 3441003)) (node (node (lf 1252017190694215698) (lf 675616913140924428) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 117111747289221) (lf 136355080077480) (lf 139648178307096)) (node (node (lf 6375596055) (lf 936830091722620948) (lf 6375596055) (lf 6375596055)) (lf 114912724082829) (lf 1859795) (lf 1785946)) (node (node (lf 3288670247) (lf 8560054952304818077732) (lf 3288670247) (lf 3288670247)) (lf 117112149942421) (lf 3244321) (lf 136354743648356))) (node (node (node (lf 1216014783430770704) (lf 891787497708060680) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1107989974220161174) (lf 15369789603) (lf 3187075)) (node (node (lf 1677910025) (lf 7969714092754625363980) (lf 1677910025) (lf 1677910025)) (lf 5973270597) (lf 7584194667) (lf 9150404808059149271080)) (node (node (lf 10805829785) (lf 6272631657866327261206) (lf 10805829785) (lf 10805829785)) (lf 6375989319) (lf 17114783927) (lf 136354743648356)) (node (node (lf 92919941079177) (lf 882796790993518630) (lf 92919941079177) (lf 92919941079177)) (lf 136904298930389) (lf 3211577) (lf 9372063007504822370404))) (node (node (node (lf 9731940489) (lf 7674737322161552801800) (lf 9731940489) (lf 9731940489)) (lf 11732696719070564040734) (lf 127558718357668) (lf 7527028270378879615000)) (node (node (lf 119307817394325) (lf 7674521155976508391444) (lf 119307817394325) (lf 119307817394325)) (lf 5973352457) (lf 140203907735787) (lf 9150566937645734903848)) (node (node (lf 12013854883) (lf 7674737329858134196246) (lf 12013854883) (lf 12013854883)) (lf 6510223437) (lf 1720444884026638398) (lf 8855392030659290234956)) (node (node (lf 3288686629) (lf 972870983906361386) (lf 3288686629) (lf 3288686629)) (lf 122610245066907) (lf 3375437) (lf 7674476113383164837896)))) (node (node (node (node (lf 4630585349) (lf 5903651732698609958920) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 8560226103384309628990) (lf 11745452199) (lf 11745452199)) (lf 1008928926708908190) (lf 3514795)) (node (node (lf 1220629) (lf 666609713886167052) (lf 1220629) (lf 1220629)) (lf 14161633475) (lf 7584161893) (lf 8265060162915189489688)) (node (node (lf 2214764557) (lf 7231862348601457147924) (lf 2214764557) (lf 2214764557)) (lf 1053962173398221003) (lf 132507124957392) (lf 128656551526476)) (node (node (lf 100616656707747) (lf 738678303040503840) (lf 100616656707747) (lf 100616656707747)) (lf 14698586323) (lf 3162383) (lf 8855491114249139077204))) (node (node (node (lf 83572548509828) (lf 7674584199774221926408) (lf 83572548509828) (lf 83572548509828)) (node (lf 4228309015) (lf 8781695123058330501190) (lf 4228309015) (lf 4228309015)) (lf 123709622460577) (lf 3408241)) (node (node (lf 100615985504407) (lf 8559964867118130970636) (lf 100615985504407) (lf 100615985504407)) (lf 954875284410613892) (lf 61030076604459) (lf 8855464059666025971736)) (node (node (lf 12819112095) (lf 7969876226739257507860) (lf 12819112095) (lf 12819112095)) (lf 936861435992506508) (lf 991349) (lf 1966192)) (node (node (lf 7046766631) (lf 1044925280483147812) (lf 7046766631) (lf 7046766631)) (lf 117112082825364) (lf 3211559) (lf 139653681234026))) (node (node (node (lf 1433759) (lf 1044909887320358920) (lf 1433759) (lf 1433759)) (lf 8120623145) (lf 1876069) (lf 3416479)) (node (node (lf 2214797333) (lf 7231871351402665394188) (lf 2214797333) (lf 2214797333)) (lf 7047094343) (lf 7584194661) (lf 8633995053186144632872)) (node (node (lf 123705863905425) (lf 8560036930209727168534) (lf 123705863905425) (lf 123705863905425)) (lf 14027448519) (lf 13872496543863466164312) (lf 139654083887216)) (node (node (lf 92919873962120) (lf 1044926379994775590) (lf 92919873962120) (lf 92919873962120)) (lf 136354476007636) (lf 3359035) (lf 9372063014101892137072))) (node (node (node (lf 14026940553) (lf 8781541966586139164680) (lf 14026940553) (lf 14026940553)) (lf 17114325167) (lf 7449665575) (lf 8633832914803465977880)) (node (node (lf 972865490711134356) (lf 6125012668180596998164) (lf 972865490711134356) (lf 972865490711134356)) (lf 1663051) (lf 140203907735727) (lf 8855491090059883266088)) (node (node (lf 8338730055520019054755) (lf 8781650060673777647638) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 101553901350691461298487312) (lf 140203773386943) (lf 136353133035596)) (node (node (lf 3288637453) (lf 891820483057057840) (lf 3288637453) (lf 3288637453)) (lf 122060489244826) (lf 3342673) (lf 5903624711100845686792))))))
set_option maxRecDepth 524288 in
private def p22752 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4c1a2494f929e04bc4b5494f92a2253c09b899292a304d4098813912a125ae099813112d52dce0a0808116350fde0a18093021d04461fb811096e308fc05a4b6f811a2db609d810e96d7043c089809b07f92cbe22d8b2e853b0a7414d853c961f13f42c045bd82d22c3c2de819a96d30db41694b678a0216025b2c24101692d8e229847096c313dc2684b5f80c60e4253dc14d14f52d7627c806496b7022c0644b3182922cc25acc2cd01852d5e012804096ab05240614b53801200fa5a8cb3f04d92d0e1b78b42969f0dac2104b4d849e091c29e4a7b845229ea5a5c36b05a12d2622984d2968f0dac1694b458bb6170a5a1c57f16752d061208ad6967f177c32d4b3d80260b0259dc2290a152c4e269845308b6064a568c23b01912a360b8819295170db4210407780ee010219dc07b0676013a543c297052a14f2335c03715a22b5a333ca5f0ae11996330861d0865198e04083908cbf022c061465d804a00fa32cc5c102d5195e0688ad68ca301ec026425b80562cb2129c2530a6a096a2aec55d04d11926011803e8c8b083c545463b842208ba31cc219162518ce2438a8c8b8b04a42e2462f85ee2a1a1d8c54307610ebe2a183ae875b150c1d644678a82119a231c54108c511962a084648c4b1944317461f8ca218922fcc65f0cb917be32f85f88bb319242ec459f8cae167a2f2c5ef0bc9172e2f785ca8b6717bc2d9461d8c3e1872308c61f0c21182630f86088bfb187c2fe45f18c3e17c22d8c61f0b6118c632286388c57191431845fb8c8a17ea313c6450c4d185633586328bff19ac31545ed8bda17fa2eec6150bb9184e31d86128bb718ec2ed45b98c7616e2003c659000d15ae333856a8cc319942b5465d8cba15aa32dc65b0ad5191e331856a8b1b19842b5452f8c8e14ba003c58d000d2b5e0448ad696730d7c1684a8f805e2a3a165c29905952cde03f8a6e966b009c53a4b33804201dc01f4b3184522bca597c45900292cb603c804c965704f407780c0961304c41218b08859b00441664b29887e0e5a593c14108760592592c141084d2c8e27b85868bd718542f540038482000a2fac5ed0be92b660438ad89643023400a4b1f817a02720c8c16d03212c760138a668b4701f401f40578b46015a58dc36100c92c1e583815482d708540b545f38cb217ca56dc05715b602da58cc6ff09ea1c1a589c13116252c5e1b08426962b090c0014b1381122c461218aee951706e41178a8b02d5169e2d380568b3f167c02b4aed80ae167c32b8aec961f06cc00e803695a716642e745c581a201ac0dc820f00072b8c30a85c5033600140018ad295c716742d78ae2961b052c0614b0b82de0632584c0890169178632f85e0960f2b742db4b058786110a581c16108912c062b5864d0cbe19722cac5950c112bfe1cc84348c1b197c306464f8ca2193a2d2c5a500ad180e32f860295fb068412a4afb870e148a57cc145050d2bde119827504dd2ab603c8ac28cd319ac3348aac95eb03bc0214af386c60192578c02300852b9603b8ae49523009454845c18c9217022ccc6490b312bbe02b8adb01752bb62e6822e8bbf19ac2ef4aeb80c20a1a574ca5f0ae92b9e29f8aad14bf15ac52f866895030aa45404ae5804201322d0c5a100ad2a161b384268b57035c562458f80462a122c5c06d039e035c02b859f0b42162c2c785970b562b8e01b8001016929be0128a6e95c30d740324adf95b6015a2e9c5d300ad2b7632485aa95b716ac32485a08ba7168c54180b48b2316442e94ad9819e099405a8acf8baa16a632b85a8958b00dc02b8ac50b2d16f656785bc95af04bc05a4ad58cae16f22d6c5ad0c76170a569c0b5006e2b462d48acf8cae165a566c5910b892b2e33686358cbe18d20cac22103e5063e0c7800b032905ae0b5819a9593024c08b4ac780ae1734562c6570b3d2b0e014804c9583016402d8286957f089455ec16d03492aee33886438a32164e2c986429573101c2224ab78a8e15cc52bca570abd2ad6006801303192ace0138a6a95630dcc19e417782ee05e429e45958b2a1952557c03b020504860848120955b151c2ba4aab8aaa159a554c17100292a9e2a78574954b0e2c29146058ca21812551c5530b05182e335860a954314f454fc00f0022117254ec22103dd2a6e15a833c95330c5419e4a978ae2145c334866b0c79186e21983998c9e194430d438f871e01741cc4a958012004415f4a9382de07ba548c1dd00852a3e04780a8951b2a3444182df10f12a36543888705c621da545c5bd0cae17322f3c6570bcd2a2602e806102c92a1e17a82dd10f92a1603e80f5007d2a0e31d85ac950315042338a7f8ad61894328866082e305c40b9853c85970d941654a7d86ce0c8a53dc36f00c929e604883a894ef050420f437f86920dfa53ac07d01f600fa539c5530acd29c61b0839694df07740204a6585262992536c35f08430a44166441d8842018420e4a6b80fe0102534c141087a0d842114a6780fe00fa532c33506ba0c6a531c35f059529861f6856b0c16297e335865a94bb088c0f94a5b82ea07ba262c4db0602131252cc64d0c47197c31145c98ad61724322866294af192c52ac66b0cd1294e1ee85668223026c0884a518f5a0f1c3cc4a4f87420e8c00a4a4d82ea087c0d5476b879e1daa2afc53f0abd1e0e1bc837d0f05) (q (ReplayFast.packedGroup 6 0x1e7e278879e8f2310243c846338aa62c3a317c6330c5d32a601982c2994f0e0c652c3690a4531d663a8102994712a42394ca182de11d264fcc0d0e85327629f85430e652f662788bd899370b0c1a24c9988fa295a64bc5f90c9a303264ac4d70fa5324e12f86829923053c1454c8f8aa616123e7c7d909be1f3a646c5470a961c52645c14b019112062a68480800706f400145fd855217f25ddc0751775310603f86488c8b01b43224bdf86e62f7a58ac2e7162930fe61f8c408c2313bc30840bb826e02ea5b8c13516e118ee038863a86070d241814c8981f6319a631c14718c531560a38c5481db04f40764c0389ae300a03bc2270355008601080768223051c0884a5b843e296a643c02b03250c7e18f831d073e321614983be99070dbc111806499030dec2194c7f84fa309a63ec48f030a139c5dc4c7b82da069a63cc4df08c531de29d825898eb031c5ad810498e701ec0284c7182d206c40cd4c6f805e02c24c5c98b18de138426f878698df262c3e684e50f19262e26b84db09b21e2246bc4e30f3d232e46588d7131520264798819019e202261ec8f301b61fee07187fa97bf0b84627463397be18ca317cbdf110e18bc4464bdf987a2f7a636c1690432066a635c39f07fd31a60a380b294af151c52b857086070a34193830298cf01f40224c6581ca01ac01b4c6386ce0fe42114c6188b20c4c266450782da06aa282c50500c6141a62fc02d009923e640480d711f13176013803e98b713942314c5985aa221262bc39d07592f1e5e3843698ab0fe408b4c53825201c456d4c51875214f2465c11f0232232a627cc4f05da0bcc51a4c4f94460be45134c4d8a6e133a625c53307793126238882d8a6e0efa415c829105a0b544154c4785aa205a58ac2df1629250612185c4890313c4240493f9012250416d893e988b01b40dc820f0b3e2b6c2cb8001006d310e17182ef10d531066208a2505f6289a620c2f105e628ea61fc2db05ce0b945174c3d85ca0b841738a428b7b06cc2de488190fa0b5c43a47f791020cac3fb4bdf97be0bdc17c8a3a97bf28cc17d8a34962b0b64437485f90be21422f8c5f10ca9261e226846291a7086458a48c7918e261c08e88d2918f047c08c88c6903f151c2b847ff862a13323fec28f06051fae0978bde8fd31fa43ff87e702361ff23f4c7e90fd6047440f47e9823e04643f44c3b8aa61592233c4e708cd30e60d781b310b5202e06d880a986f034c3fd4c359016033c3ff48f381ca038406b88f298670a1c1454c318aaa159242fc1af10bd2e566058b948007035c0014c2f8a6e14ec0bf4c2d81e6030a615c027008530a6149831a984f155c2c14089825e022405d4c25826e1692043c135010e033c5b84c23854214f2076c0ed0185308601882c0983f0aec0178474982f058c60b4c1d86d2131c150831c9837191c31884c08c1f18c43074c1992a20d0260bc3890889305634680a30e59304e2a4855e9823113c2314c0f8aae09f42c24c05873e10f421f83ff16de2eb2565c13f1789184626b84090c2214b429584c1159615c2308c40909ae18446024c0d8a8e157a605c4df078a127c1558baa8c6f114c5a486370999302618a83428bfb123422684e508c60cbc2fe8628976711cc23880331765301e27480490bf7191c2fd8332858f137c277844f058e1302602c40907d9300e276845109813006016805297ff117c25a46418c3e19025fec3db0acd2fee2a18b51846609d45a84467830a119a45ec3790a2d22e65fd88bd064e22e25fdc329065625ca5fcc37d17dd2fde5e384348ae729542b9452f8a5e18241d64bf5883e161a5f9c2c1077d2fc6484811b11312fbe32385930a2d178e31885e28c87190c3234bed8c8e297e313846293ab06644ea459594be15ca1d7c595075d2fae08f811911912fa62c9864697cf2e6c1d64be589ee148a580c53f1601235e08e88d68dcf087c0ba81a48db31b9c15486d896a313740f58b5097c705ec0be853c97c305b40ec81a497bf022456d4bdd86a6167a5edc219027216825ecc54d0ae52f5e09f806497ab05040324bd386da0b425e8cbd110be06f44ef4bd183a206dc0e788508cd319a43254bcf86520c9c4514bcd8b26194a06cc8ab01b2224a5e5c08100f222a25e4c02f015d2f1e30e8660978b08840324bc3810e022444a4bc1806600525dfc06300ba2ef60d2800b00812eee289822e95bf050c04980c88ce704a456f80b88c231844339860f0c6213bc26085290ae1257611f895c977311342324bb78bfe18825c0c555170102ce046810e815b02cc00480ac976b0e7c1dd463784462a4a163c4630c3e18da15ec2bd001a0b1a28dc6470b26146a027c07b009d2ece14982be976312a45bd4baf895215a25d6c39f07792eae301862308c614b41d64ba9873e0efa5d3c39f056a0efa2f7c5ef0c312e960f08453044e14325d1c53708e611c40198295057d2e8618a8402973f0ad423a4b9d875e2e6e30486609733114c2664b97862a0ff22d8c5b10cc12e5630c8432972701640874b9188ae115400a4b8f873e0ff25c6c145021d2e2e1c68444971313fc0324b8785460cf25c2c14516d52e0e04c810e970312a42b24b7f84422a4a5bec4ab16f7114c2394b019602157a5bcc64f0c6d2dde1b0838d00c92dd61aa859e932701e4032496b801206324a8c31f0646) (ReplayFast.packedGroup 6 0x379e27b8b989bcb20b423a4bbb84262eea227c4d9089d32f62658cbc9823136460840ed811603b2529c55514a5378e11e8c6c9a0715046814de1952a02aa6efc031057d37762a98a529bb702045794dd982c637426ebc4ab08e537561ec83bc971313f45c44dd3861a0ff26e8c28104fe0192672c3d919c9373e20884448cd319a46064dcd8d0e098c3644d91987e21c46c8888c9b9702f412c4dc9844e14826e3c5330a6a02726e2c2b508e1350615c8d409b87115415984709b83369c2014dbf88ee11cc22a82be9b7b14e429882569b77101c22149b588a62ecc4da4d139a261ea26cfc4571b3d36e656f81009b4313ec2914bc7879e1b32516c02f031927de15983a1077d26d65018da091cf28b450c48e389d20ddc5e348db91b627dc47381fd1375236e46d81f703fe238a46dc8db03f226d26dbc40114630d842124a2d945a15bc5184db599b60c726abc0591aad36ce6be8d7a9b63050c0614d8388a611cc6c18daf806611c26d6c16f03e936ae12e871291f323e407080cf103136a60a180930181045e0a2811692d7003c4b54da7852600526d2c293194a0c6a6d1c32108aa0a4c23a4da19732114c6c28d9f8016004c66c429f853e0c6a6cec1491b37025c0644d99877e0f04299853b0746293c1ec816d16ab09645aa82549b2f03f41f24d4980b235226cac225034934de69b84029b2708a42864a0388a62e64269816f1b09280618c8b9890b3216450082db1405364616c88789b1f35342014d7b8a4a35ec29049d5893627526c6cc8b01f9362e0fa8d851731362612c8d87812e14f25cdc54317351d6e0f5875a9b0b134c27d81ee9b07114c2698b0b08e535e611a8d789b0335f4291433b805a0cea6bfc14b020535f602d805d0a1935ee1b183909af308dc00a4d7786c20e426bac227034935ce1bb84368f231e443c94d7181e22b2c12946eb878a1c9a356c53b04a91aae35586ac881310243754d6f847214f26b6c5590a792f465e881d503a206fc4234d6b8aaa35a2047c08f012214f26b4c23704a91c5638a825f0da925ce1d383fe92df13bc54b43cb8f360f2c35a430b868225441858a7c8d530f241ea86a88d4b0f241ea86a48f2f0f243cb481392e6204c170896e9acf05bc64344c185220b3a227c44f098135960f2865d03c11e9e1ce87a68e2f0aa438b43ef87de196a6b0c3e30885352602e84268a33122427685189a030e241c0806495ff3404387460f829e2bfa1f8c4c10c1e0fc2665c2af077d185627786149983330436a463d880e352230ac49d0a33139c2a085f90cb6332c31f86150a3207dc6b045738ae618f25cac3c517291f3626e87cc9ac710243d346ab88121aaa6b0c44f098532b60c28674972b0df45ca4c0b981632b26afc19909053576551836f191d17be00983a8865f17bc197478789ba1e1a6adc29d05a5356602e84249aaf01841c84d5589d6101c6774d5380c6088c5fa4d51812e0312558c2ff15612e1e11685188e5f0bfc5c346118e2e1ca439783010c210fbe30583ee9a9f0a9c5f34d4d86ce0c726a5c373080e10ca6a4c4eb0b011dd627484dd0ee91c7e26e871e9a8f0e741f74d458016004c15f4d438a562f9a6a0c4ab031611da46bc4dd11ad34fe2718b009a7b115c0c484749a770df4116851a9a730f3c61ec3c90e55202661e88089a6f0d9c2124d359a6a0f141e7879a9a6b1e4c1e487ae9a670e2c1a04d318186094a697c36706d233ba696c45109da130a695c74308121cda694c27305150f4e39c83d30d111c7e274871e9a4f0dbc53b4d2580ba107a662ccc50685348e15a8d2185260c723edc4dd0fb51e3626e878c9a33137468c45638a660ecc2b14d1f89e2124428b4d1d82e2063268dc2a108e1346627187d88fb7138c3ed478d89c613a43c64d1785260c823e6c4e309ce1f3268ac54916011e9620487a49a2710243d74aeb80c62baa688c4ab08e1343e1bb843294b329642af4d0d87862c02685c2f505de0b8c5114c21873e3082684c457031211ca610c3bb175a0a4c6104d07873e00cc682c02f077d328665081f08c37186c6064d0389ce17e2680c2610d19328622b8ca099ff0e745f34cfd8d9e097c3874cfb81461a4a67cc4ab0a4933de0d0825297cf150c5f34cf5870e1112679c55519c533c61c3844099df154c2c04ced895e30ea675c4870a4133a61b984eb0a45339e015805299cb05842214c23853e308a671c4af0ac933861e387aa99b7004c0068cda99bf0da4032478789ce13a43c34cdd8a660ffa66dc2a1052611d423884ab0319336615f847499af0d742224cd594b23032669c3730881334618e8ca586ba3292667c35d06392e6e5cd83b0999b0a641b2831c9997113c26c846594fe119260dc44f09b2306a664c33506ba0eec1d0839f064532ee1ae839698070d742204b7998062de465d4cc78d26098438a4cc586460d741a24c8582a62f1a21ac015015232121ccc4350732157a590c3bb077a0a4c5904cc396de110a057c011001a02ba660c2630d2518a615083228c1318243144cbd86d2088c65e43f38c1e0fca65fc55704a932f60f880130645184639486110e5d32ee2488c12997312942af4cb789e2124455b4ac982862b2265ac345196702041cb46118c221cd2658c44d0912137c5f64caf86fa2f1a656c63f0a2d32ae2a684f10ae1184639886110e55))) (q (ReplayFast.packedGroup 6 0x7c00a8a8711453a4607d807d164d2a461a4807305aa0b7420688a3115622b4013889f0c263acc2d0859f0b8216d42e68a911d5e0df411781b70386226c44c846f1d213ace0928129024e224c44a80f30126030a74fc8ab01e62c32548cb4b114a2a4444c85cd1d3e30ac16a88a29d3f184c0d681db1d3e226c4588de3045e22842878b42881b0b7c45782d51146227c3098ea1112e01cc1a5812d085e16942cf8acd0b6a1034757805d18b9184e105820d041e227444d817503b60692206cea1112e10bc09682d511460b7c457889f004e01cc1a585b50b9a3abc0218a91035a076c74f8899113622c46f1820f045e228402b850f1676184c2b6840c9d63083c1a5807500ba0dbc4568ea1112e04b4217859f0b6a0b544518c5d1d5f032c0aa4e8d80ba3a32756c16d03ae069274cc3571d3222b2755c2d711462acc0ed8ea985c622ba002c005033538b674788b1044e076c3738be11c593a9e0fb88989d1f11fc44d81db1d1e03ec4558ea580fa071c16b88a29d1f01f4747804495eb04f40778af501853a8e23c88b081772f0c11f80ba9d430b8416e82d50fce22ac59a88a29d3f3a3c74ec2e10fcd348619a8d209d3701fc53d4e99869637f44544e978596229274ac2cb114d315662a88949d27296c44e4e9183ae0642747c1db12b311fc44d495380ca2e2458783610a4524ae495887105c228a2495c2d505b6220a353c3c907aa0f3c35348b7923e24ac0fb8932905f3a3c0d4480b901620bc06b8952901703ac40548b3916607f40fb88b6916722cc0fc89589d1f141c0f34945928a24a444e81ff123525164678e2e927b2f3c49e432b9d1e251419588a89d1f0cb419388a69d1b004c1694c3786b6167a162c0330589217e01880b0839b051404e41c7804e01020e0c159088506d642f81b5038230dc42f81b5038220e20dac85f038e07340da8846986f06ec41a4c3589f61482479c8f3186e30d2745c2e105aa21d2627c2eb1465306e1ee841c97e32ecc15e498187ae15a2484c3870a49078e0d581e2920f058414549038a7e2fda47ec41f181d232e4658906919f07f40fc891c919b150460d433380920cca463c48705ce313a429cbf111f9074e4668981023a24220e0c1c103a607344d547f1823a233a3f7c8c712051fb63f788530fda07dc3f8485383f207f441c483787720b0a3f7c7ef106e07fc4294e898026004411c482d856a20b45cf4e8789b617e2742c011074a3a0e2018e3707f9296652c8c109d030d141a082a305fe0b1a583c241160d39fe1b48b3a9cfb101c52b4e7b86fa1cfa73cc4a109221d5273bc0e1039219d2366c6cd030a1d3273ac4df1ce711345f64e7189be13843bd4e6f801e06aa563c4ff0a411aae0d081e4898b1aac35b43f380ea2b1a1f8c3f10602131429683f287e3136c18083f09cdb153c13a85949abf15446af4e6b89521482734ce190a41399e1298d691619399604780149cc7095412c81491b12030a730c39f077a397e2018c6907f92cf60058b3c9cbb00a402949df856a0eea42fc9df10be21124efc9df037206cc4df49df936207144ef4e5b9c0a09f4613828b02ba2e2272cc0310775395e13a823304d93956046809107fd2a5e24484f10a9a2a5a729c387067939461118dda9187047c08c88c28d5b14cc3564e4f8a0a14241b785849c9b088c0f84e4b9c9607440e581bf1355392e72581b10386277a725c9bf036e26c2720cdd10b09316e1548c5a930b12bc2b449638882020422148d18a8617e2462c8c5023a046446848c5918a047c4c249039206229247fc8ff1135245e03f806504f20a2a483c8ab120e046c48b490b9202046c48849039226046c48148ff91fe046c48544a391460b5c45244998932128a37dc1850ead126624c848b09221bea387c1850e1d1c160128d1c8947128c37e849f0e09128e25384a30fa5256e00e8e409033034c07280e91031204640880e701a2258a408ce4b1021203640680e712b5392e06a885a901b210406a880c9c93003c54e4e47811e02a25f1cbe303dd39161b38c28852f0a5c1604e4397c62a72720c1c5006d38fe2dc81549c7b09cc6484e3b87b20412690c35d1a4123d617088f49c73043c714c0091c5109be119826e9c6f051c0874e358296031a61bc0df029e23cc61b4e3384960a2a718c46d1c292b1e1098ac7177538be44f8e2d913238ae0fb889c9c5300441604e278026004411c8a86960f04a45834e258252034c583cb070169388e106822e9c4301fc0224af580122bd270fc175043e068a6d8c0931b61031606380c500b22d4a70ec2931a99386e20883fe9c33089c0d44e178292031a601c40f18060ff270ac0330325384e05183b0893b127426f8e118a822c0429484649c1f152427a85709c1b14dc1ff8403054235325a2c3670635099e11e8de3168a099a4dac4711b0a0cd44da4e0b949e0eea704c4eb156d13e665284f90999381e27c84ce9c0b055c5bcc27b05152ac65588b789c0712ac2904e0186320ff25d2c4ab0a4a14842398363174937fe0198da69bfb01fc6fdc14d163537e610f806482fb07cc0f7817d099931560498c549bef114c2674df589ee14826f9c4f7099d302e1be84df181537c61ed8a7292b703444ad4c9988fe32626f7c2db145537b605983fe9bd729fc62d4de98a7214c412c4485976e12121d7c3af0abd) (q (ReplayFast.packedGroup 6 0x170475e8bda80af05a44568ebd00ad05a60b4814b112505a60a38895029a228403b889b04862c242d680771136234c3f38b370bd5015e46987e7166e226409280570b4a2a0c5668a6d02d2224a536c07711360524450823d18e105a646987e7166e226403b889b024a29b45e1814502d22282536c077113604945b248d380ee226c46988a1029205145de8893112a29b45418b4094db234c450814d115a04fc44b806b14da22945b88125186e015a14cc299114d30de03b8ebb113529b646988a1029a22b40a48893177a01dc44d812506ae311444f48d391a6227a14cc29916d1234e6fc88d3112604f444b806b029622b453688af00ee226c092806100b206e4715815508520e5c03b889b04320494287851d0c7622c461b85cc9c57234c449813d112e01ac0a588ad00ee226c10c81250b6a3af42cf4df99bf2234e7288077113606f403b889b024a234c5dfc06d113d29b603b889b14da11f44524bbd827e052444b80d1112529b61798a6d11452dc61a98e9480ef01dc5b8889700ea04f471687e696b30bcc1738b5896e301dc0a780d311260524145407780ee227a2ccc06100b20e5a03bc0770a2301c403680b7912e01d43f340779d6216a403b85cf0b323a8c3f38075016e0a2a0eac14b028e224c5e18b7080ef2efc5de81d51c5605b40ec8077115e144445840b7824a05240a280b711253ac65df8bbd0b2e3a8c3f381d7113e38ae44c8a4d1c55144610985109d472ef475188af03b2227c44c8ea580da256a751c06105e6228c1738421884222925dfcbbd1d461f9c75281d9115e0bcc45182f905ce2efa752c8991d26227a5accb5911453a4e0fb8e929d4701d45bc4e9181ae1f9a747c26b11392ef6747816d02ea38ba05bcbc3016d171e109889e83ab07540d6805900be2ef20eac05f0fce07544578be10b8d07560ea87e69d1f017c0d24e5181ca225c09e8e2d81ae224a6fcc893027a2f3e072889696570d641aa8eb495eb2f4c45245118a2208ba2f6c23b0355179e0a480c88bbb298c45245c7839222622d7c2e11149168e21082ed11450b8e0ed8479115d02e62d18075112e034c09482e30171168e0e1889e8817002c0d242e38b5e17741324169847e05a40d88219033608762e085a0839701d469440bb847e224a03ac0bb114a01d4457821d166a072a10ec8a30176229403a82d9115d072e17188aa817702ec0d68075115e01f40e58b57113102ee44f8075017603bc2d185c7081608722e3c8af11460d7c17588a8881702240eb8899027a01f4181cdf91c55087657a80bb8112171c4508075115e224c05d88ad1d220dac455821d047e0c0a10ec08900fa050403282271162227c10585c7114217642e785d50bce050409a823f04ee2eec2b688a9087a109205dc0890b8e22844498135017622c410e856f0816175411f85e704ed15762f68a62817702ec2d785dd081702242e388a100ea22bc44f823f081622ac181c0db0ab902ee04485c7114201f4113836d00ca04ec05d408996562f3c455808906062292044c08911352f3e03a88af179e0bbc4514bcf96562f3c4548ea1184b2a2c4524bcf80ea22bc53682e311492efe4548b5994da22922d1c0270b452cae03a88af113611ec458421b88f622ba044c07508fa22ba03ac075114a086c4508089113d01d603e80751136076c571cec70bdb0034020407580fa29bc44c8075114217b40d6823d1bc6170c5418b2b11622da4006803f14ea03bc4558ae311252cae03e8a6f113217b40d680751142378c2e18a83113e08f4595889308162b8c4554b2b80fa29bc44c85ed035a01d44508de30b82173c44f8bbb11520d7c09e80ef16b12b8e45080db026a02e22f6c07d1912071c02088ab114600341748a6311510226716889b0bda22ac0448ea48bdb0224644421b9d1e22c42e3889b113e086c1b18eb1115117ae63888988b8f01f42f58041044a04fc2e345eb844a04fc2f585c783b622bc2e388a51d4222a46ed8ea28bd7002c6ca45c780fa04fc112806506be22a417a88ab166a13ce17588a280eb01d410d440b826a084420587e700da000c06b81cf11362b8c2f5859104ee08bc2b6850f0b160d1c27988b1044e142a205c13500fa03ec7488b350cba00fc02288ad1146226400685c70bd2102a2e3c1ad0b8231b444d8a6303b622a417588ae8817084413b856f16d222c21bfca9311310c0e53a800d16d1022603e8a6f113206b46f185c31506227c11e8e8f11620c0c44e837f027604f4044889486ff088c03e8e5111523ac4032430380fa29bc753421b80fa29bc44c8acb113a07dc44f407580ea226c0ed8bbe80eb0d941af836b068e01f409f8ed31162227c10d807d14de22640b48197114e22b445481b700ea144c61288a3179e2cac0cd85bf0b8e17042f985ed0b420c0c205837e984b22640b4819700fa31740778b2b1126066c5668c249da708a45a9c36d00c92cae11d807d113609044498b2b01de2d4a768c893049622826c3c0951b0d3b3e122824d1ab53b3606580d10182224a765c2e7115d022604488929d9312f40f84ec7977e0b4a0c8c03308de0642762cb3911493b0e08788949d8314740414217842e168275fc22700c93af61ab83531d693aee107889e9d730d8c2bf843908493ade5e5834b06923ad674a88a497832a1c5e04eb392b600dc44c801702da) (ReplayFast.packedGroup 6 0x17b402b8893026e015404280c515dd025e06288a1010a015c4498097026e01545774003913e015c449813700aa021428880030fce01d4099c8970217034c56d40b989963932001c51100ae224c02a8137000502d602b8893016a226c120889f017202d444d80bb114a015c449800502162284099834706963a640328bcb0fce171444b4133913e144402b8893025e01540428aee821702e428880b51136015c44986390176229402b8893000a0d1c1a58065115201fc5e587e71282225a05cc0b9021622c205cc1d7016b031405c8057112604bc02a80b5010a003c0d5823b15dd02d605d88a500ae224c0078005068e0d641a588b11152089c6ed81ab00ca01fc05a87e68177004416980bb0476015c449800f00c606ac098c241113502ee166836b115a015c4498347026e0d7c4548073010a01542e980cb00ba002401f8e90812f02ec02bc057012e22c40498895021708a445082231d1d025e049889500ae025c44d80b9844a228410f8e8e812f015c031801108fe0a3202bc057114a02e41664057812e22c402b8958812f085400280b900ca019c09888a100ae226c0498895012e025402a80110266086418388a702d2174429e84c9050e227411d816b0b7e17042f985a10216171a0b4c005026205a44504307898e05a429e4219826602e40988d93114104ce10a80050172019403381311142024c44a8097012a0154008857b0afe14f445681330432229c1a98bdd07d6169c2e685f50b8e1424287822f113d0a3616988a4842b015c10a889a8433131c4694215836e227a0b4c57b049e0a1a05cc0571136031405c889d0126225404b8169114a0dac1b2836d115a101445388b102660fac25f82150e8d05a60b488a900ae226c23f88b106de1034456416980ba04c4450805711360d7c5988168818b03145df87e6818b01d406288968173015c44d8093112a02e409988ad06de0dac0b4c169116102e61a380571136024c44a80550b4e17d405c88b104320d940b442198126225402a834700ae226c2d385f50172003c0f88215914e22c41a380550b4e17d425e8b99042a0fac456836b02d108561a3801100120c24183828d064a0b0445140b9868e003c1b6836f06d2229445688a707d60a3c05c41318126225402a800f026208542d685eb068e0db41b783690b4e229445688a70bea0fac147826b04320c222f5c215012622540078a6d114e17ac5414a6d802208545368b69114a16b4049889500aa04c404a8097000a01942e885a70bea003c1478a6f150707c47474a6f800a12f418483e914de14f42648e8e94df15e42134a6d842a16b4049889500aa04c40088095012e001403285d10b4e17d400788ad14da229c1f5826b113a07c42e3c4bd06120a3c2e34a6d912a17ac469c3ff064517ae2658e8e8ba317ac2e888ac8bd700145b488a5069622a42f58351114d17ae2f5838b071a353427b84248bd7142428584c70bbb15e429e45d186ae171e5b488a48b5b0014033807300ca0d8c4544219897a07c444e42159162015c0ebc89b002211fc16788a480af024c44a8e6f04962284007826b00ad02e6764830880ab003c1058215035608dc11d85c7116216b44528219042a0154105800f034a06b444f820d0422227445084c90496093429e8893013622542e887e703ae02e444c45d181ae19ac00e889917c23b2a2dbc01d01ae19aa2d6c5ad0b8e22c22d6c01116d11036170840d0fcd0866105800f03e22274106889e842b226c10c88a1042a392444e44a380260b3a181c005019102d644b8067113e00d404180d1025208ec1138005060602d4541859b12b62d6444c842d97c222ba181c085021e2f0a0eac89b02d311fc45240c580e2227a05bc0b70386226205bca6f00b62f840db889a80ef2d2c452836100fe01dc4558439072e02dc44f8b37113201fc00280c50606226a062c51d08fe22c205bc0b706c201fc03b88ab087214841cb40b786c201fc0028077115610e41cb8b89084901de5a588a51d52227c59b889900fe0d845a588a500ea225c0388077156606b40ed889b08fe22c474d851d11420e5c0958de3085210b2044c225051501de5a584a280e701bc03980b6800b0014452806105a1001600288a91d3a01dc44d800511520224449813d112e01cc1a581250292228410c85a10b8207540798169047603120eac0051152072e16e88aa82d301dc44d80590cba011444c81ad18d9022600288a90112225c039834b02d222840a28895186e034c3f54169800a22a417081cb0fcd022600288a9069601dc44d8089027604fc3f38895114201bc31c405783de2272002c89f11a61f9c03a889700e2015c4578077113606ec092806100b205a41cb842903aa032c00285ad114205542db85d9047a124413445ad819610a403a889700e201dc44d8149028a224c5e18b06885b38fc2e141d580b201dc44d8057115e234c3f3803f001a11f42ee41698a1e001603b889b11a61f9c02b88af037600140f08168800b01d444b807100ee226c107812500b21974065822f0b9e174456e85c10b7205540ea88ad085a22ac07988930482001405a41d5829a0754450416980ae22bc46987e700b22acc02088a3001a0b642ee405791a61f9c03a889700ee226c44f820f00e2234c3f38b37113201d444b80771136015c06988930292052c53688a1115a)))) (q (q (ReplayFast.packedGroup 6 0x6e417688a305222da40854127816e3b12068cb2b11622bd405bc0b71152022404b889a818b03c4061409788fe11f404d88b08113015c3f38097115216bc04b88a90112018c060c0570b461f9a04bc089043e227444f8ea7012e22bc0b680570fce000c17988a30066005414882e71149025e7628089043e025c044821f0182064471740c180ae1f9c16d88a28113227c02b87e7000a02244548ae1114e031445281cf0181031604488a9000a0d7c03240c1811222a400280c1163622b2060c0891152227c02b87e70006001417382e5115e026c45588b1018a03440968137112e224c07880c0818b0a3c1a882130a22015c3f385a70bea2dd42e6859717c222644ad8bcf042610fc117850f09da0e3c19283048113015c3f3808905f222ba044c089114a02de02b8e9c8113227c28880570fce000c0028be116962264456801d038a0d3405b88b10946084c0d5823b01a2162c0448ac4816f00145a940898196030c44940759d9a225a039c1770349015e03a88a500e622bc02b847d113500f6013803c80af02244588057044e1b9c7568e2e80eb01cc4578089116201d403f88a906da0b4c14884f280eb0224458836d000a019403a8897011222c411488a10256227c03988af044e226c0dd820b0a22015c09c88a90a2a18ec2e6859f06920a62044c073115e11e4452847b1136015c044805b1d1a0692044c073115e015c23c88a508f62b8c44d40778426168202bc89f016e22c402b88a900fe001403b835f00ca01d4062808911350316039821a816f015c454807f000a01dc1af806504522284111889d000609ac761407780ae22a4452807f00e622bc002847d08f2226c458822715e5015e0d68075112e01dc44d8057112604a406980c5016e2292062c073115e14542888075112e049c0aa85bb0b22388c31d80c51139049e03a8897085e2d2c45640b780e60b7c457405780ae01cc45780f3016d042e1f988b080ef01cc4578003000a01dc4498c2d016f0bd4455407780e622bc03b82df114901de03a88970252083c03988af0a2a14440d68aed06923a52039c075112e042c449812900ee22a403980b7035a076c0ee889f113622640698613048231c42e185c1159a16e42e78133045e0dd42d240b780ee22a40398075112e042c4498129113e184c05b88b1024e22945b482cb001a2d2c4538043115a2f7421785b51d5d049e03a88970216224c0698075112e042c4498077115201cc44f8613069619cc16a823b1146071c02d81a9026102de03b88a9024e22940e588a500ee02dc454412780ee22a41a7889f0c2601cc03a88970216224c09480d3169622b421781330b3e16d203bc89f090e026c458810b112601d444b80d300ee22b41ad8b37113204a42888613024e04e40ed889b04820874638413980fe1572093c6130a22121c04d88b10216224c03a889701a601dc456835b114a049c005847f1136076c339823b034d04ce2888154824f121c04d88b100fe01040ed81d48217000c00280c3027222a403a8133114a225c54888a70216225c096812718aa22b209cc133114a03cc4558487013622c475581d48267000c00280c900ea225c5a588ad025a042c454835f122d042e44f810b0c2601d444b80730266229402b80cb1696055445685b505962f7445341338006001416e8c2d1155042e03a8897000610bc2188e9f115902de164889f016e22944ac8075112e084c1a5807305c62eec2c8810b01e6224c09485a482170114021805b0815034609b81391da103160ba8a9d114102ee2298474816b020428e83631651026e44f88af06e6026c02d8bcb00fe225c3f380b51136031444e80d1017503662718bee81a3083c0728511047616f41bf40bb913e225c3f3889b0176224c0018302818b227c1b988af01362f2c44b807f0fce02d444d80bb1126000c0028ad1113e13ac1b987e10c8a07ec5f740bb8482171205ac89f00b62f8474988988137227c1b18005013622ac0328223113a07dc44c8b370fce0bc41728c251145026e28e8363072e227c2888005087210fc45688971d7a04b404d889b036e019411482231142227411e8659042d026e0028ebe812f07647174057800600140614055912e227c64888970fce0d1c00280550afe10940028b77168501561138229113625044504003800a004402b88930176229405a88950132026c001834706b20d5c1a8834b116222b445388a907f20c8c18d84c70a7a15e45348c63112e10e468088ab044e08a406a889b113e228403b89410fcd000e02b889300aa02140028003115a031409988b106de019404b88a9179601fc44b889f0fce03446294097818a000c456809700ae224c02a808501b2225c094810a81b302ec75088a4818b036444d80571126015404280c5026622c411488a1026a2c42099c1d701b305a402a889f0a22015c4498225114204d4042813300ea1f9c0b4889f0a22015c4498225114204d402d8003115a01540428adb01962c9c06c4169800622b402b889300aa02140078005012e05a4458836f0356019411d8aef025204d444b88a10afe058c212416982d205ac3f380bb0b5d05ae05d88a5001e0b8c0d24169800622b404b8057112600144548b7306c2225c032812900fe1f9c0688057112601540428ada812f0014033807300ca0d844544003801e000c44d8097044a) (q (ReplayFast.packedGroup 6 0x1f7625685648fb3127c605474786fa32121f7c3ef0a562c02394c59b1d491b761b4831a8db333ec39a46b798f608aa339ca9510bd06460c8868a8cb31a4405187328caf2cfc57b43c591a218642a182a706ee0f145cd8437023e17ea320cb831542043a31dc5430d9118e65998c2b1c420d12309c47501763832307ce291d0517d659983448bdb29340d582271bed17ae1e487308bc730741fe45d3828a2e0a2e8c07f03bd173e04a85e68b9b0294053801489e70204279440d8a9a10322e4c14d1d71171e16f8e8a8b8b0c4474245c389be2a5a2e0c1611c7516d602f85b486a30d443fe40c5827a03122dfc1731c6114be2a1852e8b7b0d5c3f545bb846e36222dcc53f192d16d613f8d5287971a941e545b1805e2aa22d7c0a9015a00c45da45ad82ae0a2a2d5c02f002a2f240c985a78566382a2d2c02d05260ce416045a3828a2f122d0c53318ed04b6096892b05ca0b7416b886e825b04b42d082f105d221da2d0ca2305ee21aa096c12d1449167e2988539052d089611281a88b3b033c4aa45978bf20df430c8bef0c7a10ca2c8c60f0abd162e20c8b0e8aef13c41af4137828204da109c4e1042515ce2a18b9c8ae3030c52980c88abb068428443ef82120fba28ac1bb05811446271858c89e70d8c02b44c78a82123422684e514fe316a261c02d165912fe1d081bb199512f60b1828a825b04b451944a392c60e4c22044318a7608d40878dc0885b0b0c0168340885713c427a87d888431f7c27687dc881b114427a848288172dac20043eb86fe01941e3c41b1c810dfe20c8b66841301242e4820886eb13a42fc436b8f3a0f3435b436589a61334111850a86bf15cc28b412b89e204aa057c3b9015d0d6e21f866286b300c441b4047808e22cc45a435592d631ba1a9c031077237821a5cb0d191d0d2612b8259044a01ca1a3c22503550cbe278832e866f10ac655432f957615da194c39f062a397c1df409788a6026c05d8c0902de00ac04b4115821e04540a383fc861321bc194886c860f22e44b8430386060c1c36e40af806202bc1614047808e22cc4ab81ff12c10c1e15386d8860b07fc0fc89b286070aac36c42e783fe07e44d442e380f20142166c4f718fd03be07782528593200c40281f7100103ae0f580ea853b0574557426d8986178c136429988e22d8c22a8cc4824316c40904297853a0b3a148ce7b0e710a3e24b828d892612343e9425186ee0cbc6b94249802607bc0fa822318c1090e2a984b6843f0c545b0421d878e2c0210dc45b0135086610c821b104e06cc4d1421b838a06bc4124219933e208c0dc899a842f03e46204215804a010a109c37b0a2d08362548bb100662d8a0fec4f70b0507c627d8b5c83af0adc1df41d58a562e720e5c53f0c8506ee008800d0151068e05187308323028c3944175844e337a0b5c36717a9013e02788e911ba07dc472416982d223dc070881682d3033c06b880682ab29947228440827304e44aa80d7106104e607280d3103504de5448424826714cc29d8256826336c41f2855504ad04be445888f0ade21a2096c92b05da21e2095c4df0912113428b864108c504a65cc82970999049e40c880a82170e7c2a38bad077e0f0c1518a5881d7135c69640db89da124c28b40d183d6395a05bc14d0849026e18a84d2812f013402d807b153207c2044cd130ae101de29c853104a901d647c80db01d61fea02bc22917ad01560388076809f013c4fc81fd137d013e0ff81f9136d001619b804f001a333a001c5050a160da4269400180ae1f9c00280010112227c0418213000622c445282e7013500160448bcb00ae1f9c44f85af0007000410888a1041a2274107889b011201747678a4c800302240008eb70002015c04480830006229c0028e968007025c449805706aa0d4c0014005812e224c044805706960d641ab88a91796000e45880551159000602b87e70002073c44f4001812e224c02b87e701ae000404b8893025e225400280031719000603a889b012e224c044806700ae1f9c5628001003a174c44c823b024d01d602b87e7012e224c06b80750112025c4498129112e2f2c09b88ad00ae1f9c17688a31d422d3c4524075913e025c4498057188a1f9a002c89f01a2015c3f38005038a06e403a889902da226a002c08900ce015c3f380971126228409a85a115ba167c2cb80d100ba0014451810b1136090c05b82e10841042e06880570fce042c00e8899024f05b4044805b0355042e04b8893114204d402b87e70112019c2d5400580ae1f9c00f800480eb022402d80570fce06b40dc81a311350016044806700ae1f9c001800505da00dc5e5807481a3034445040b7812e224c04480570fce000c0028bcb016d034604b8893026a015c3f3823b0b16227a060c16d178102de44b86571d85025e044806700b6015c3f38003000a0324061823b0196227c04b889b0496094412488a10422073c759859b0b3a176c2c88269045e3a4c44c84910859025e05b88a500ae1f9c04b82e1115102de00180050112015c05b80c51672020a05bc003000a030c0448057016e2f2c08240b780ae0dcc0018005018602240ae80828113015c3f38003000a02dc452812711520224060836b115a04b409b88971126031417b88aa8183049c45480b701822292044c1271152034405b88a5113e022444d80570fce) (ReplayFast.packedGroup 6 0x1f0a296c5430c8e189c15584630a5a2f9a31ec7d90c7a2e5254dc82d056a27dc662802b009a017403d832315351abe1ea86ae98230044087444f8c4618d42278c1098830e7c5f08293080530de2e28d7883ab07545804c2d87b226ca613c2270b0530964168b9f014a029c5c84c1f84ea2f62293c64f0a4d307622884f51abd302e1e4872697db174c29e4be1873e363c6354bdf880e33c25eec3770e41223e1be88b48f030df43c046fd892e1bf22e9c5350ba5122626f848890f30e1c1a24295852a21e200ec01d111d2c8622a8b208b9f091c2e74bdb8742332a293c5410b19078e25581e2886308dc21841d58a4e075206dc4d701b5099e0d8826697af00a466246b187aa1ac23b3c3c90ecd2bb6557831d00c202cc57645d38a76174c70d4bd585560aa434d4bcf80c22aea5e6cd0108892f2e2ad83c3077a0f2a3cec3c90f39122e24587d4979331d40a481028f33057407e46b38f320f343594bc382c2041244fc36106c6227a4c1c1050116040a3d2c7a50f5523fe41781e49187106c5c747f191fe230c3f889828f2b33843ca4bc183ce07946e48506977f056c5ac477189ba139c3b84b159aae376a463cdd11b25178e29885e28ba710442e9858490d7231c58a886b05d621da470c1eb009223825dec6c504c219d25ddca7b05152ec62928d7b1aae380c1b1805b050e2b325d5c38d14f52ca62368b288bc714dc20885e311a52bbe5778524968f2da45a38580973b37dc5a48501063502ae04780aa970b14e41a44b75850613fc6134b7187462d9e0c5818900292d765278b5c96cb09e412948ad88e222b403bc5310a7214dc1a4808b0186017c0a480768dff137437f439580b6018c1ca4b5d8b9a37525acc41308892d4e3558064969f056407e4b41810607c259fc25316731b9c6ba84ce80ef115c0d28076965713a438c4a9784f62a5a594c3b30a792c9e00a8b9116430ac42384b1f9566149258dcb0706892c466ba8520961f370c15a88ad08e22c2622b85cc960f0e2c1c1806495ef2a7c04749a98aae0a144d44af5871a1492579c0490d412bbe5b9828a95c72b8c3d54aed98d60d9c5574ae38f4a2ba256ec0ed04a52b6e0be84d095a303fc081802314d52b36331828a958b0f645814abb975238e46354aaf873e397a554c05900ba108a553c0591ab11a3634682630d9d2a861cf853c952f02fc1294a9194fa2c82541c3d50cf10abe54183bd07760abc2e64a838742293c2e682b7078129fe26e873c94fb39641de4a6d873e29b253ccc0f06de31fa104c4e9041129be11b8dca94db341c5464a699af214f21bdc37b180d297e18c84cc94b30f0c6dd426f971e3484222410784ea29542ef8aa7080e09bc0838c6a82230e7c672816107b20444224840318420c546644a338ed616e232bc1090cad288e2a08bec93f3051463549e79ba20a2a4f1c3e5175923460fe88d10b0126fe13e828a936f393c2c149b3873e2eb470d841119851fde72a85ae8feb1fcc129432d813a075c00a432783ae35e2184c3090fee0c9c19687f49353105c2c249a38b0a349c2c1497b9af209624b8cc5d03bd25b67448d5a92c3058c032495f89ee0c5410f87ff02fa14c411081fc89e7155c279495b98e6148a251c41109e6128c2998c0284270ab426f8bab0c3218fc6408d55042525661f1844892af352c291472f801a29f2227c72f089d2346468822102fa0a7c72148d196c223446f945ef801e17ba14fc533053e226c5b34955896a30ea4a0c50119dd24b615d8c1f077d24ae0298c0100520efa48bc053180200ac05d4915862a2d0c26848f997460ff247bc315170a1002472c8951c02005246ecb2f0a7923562a983d709e7104427988d388221602468c4591689233e2c185310ffd230618a8b9708020e9c08748bd8822110a216c42d1531204615783ba894b32e42528bcd11511fce6c380c286130c243f9480f81520ef2406c2db13cd18262bd828a8433320431e8212835f182463c40e7891e261a06ac2191022039c06a880d035e203a45dc4e5089a37aa45cc44d14bd20e60db88389053034c414423f847e08f44af4817902e278a45ac4d709da145a459c7ff0a6e2e5a0e2c1c5109d1226226848908c522c62a08cb0915f0aa460346fd8936123437e45c78b8e221c6f78a3490fb1334269822317c5171e5ef85c710f922b615a8c48915701f407d81c7078122a627088bc914f023c1db85b090a7115c0b6847283a7074c429411d914e047408d8914914f000408c88d4914b1cb4451c2a70e39074e0e9811f023223021f9cd2b0e710d3e1a783f291430124000489f8b020a1a16cc2d9189d22765178a3b05aa290a44dc3f506ce0a7a038c0711c49226652783be912f14f444ac3a7074a0052183c8b9060e22ec196897a9127160c213488f83923192445c4490282110243cc3b714f113ce2c2844309e61102436cc6f10be11d241bc55517f9209e2568c30904b0f54359481b871a148a40cc45908b6173240bc24112d9202e0118e648fbf148c2c0807f1aed068e0d1868e8faf24a44988513125910ae467800081bb1f7c24487d680d7103c200401b803601ac06e8036884310ac210480787a61ad41e887ae8223044463483bc90070d0462f833c8f17139c274878a8ffb155c20885848ff7277c29b8b9e8fd708dc58f47e789ee16023f0c4b916f5))) (q (ReplayFast.packedGroup 6 0x114c248827f0512077c6218a671bfa3392621c449088a0ecc50a8be2892312445cc828b187f056c0b18b0c927b2a546a2893d057d289607e83f7191631aa461c39f08a6230c512840317062a820afcd4919e905660ac815f03e1040627486c681930414080813d01913086274877c8f430d5c541806302f6000a1b2c3150ffe0d943d083631005287605d84531a8a2a546108503143a07bc4274a25944a2e6261cc3b31ad91a0613882330e2104a66a281288cff19fc07586808eeb0f243ba4c278a3a29945cc420583860812610cdf7173207bc0318c2896532ca45d4417f972205fc44b4bf38c7e2e1a5e7cd750bde05da5d3cba70a7916262c481f4885f10bc28d42858aae017c14289b6974f05fc5274b9380a601440048b92969301646924b3185c631cc2244b2f86c60d842c34b0d8a06140403242198c3218fc10c48bb89c613a43bb43f182120fc2242c5510332123c2428c7c8ecb13a43b24465830a1192156c2ad11752a6e5d38a9a95fb01243bf4af589ce13a43bd46e189c613a43704add80422cb40824ad380be07ba558c061021d21ae2da8a9290b30f84555432b90b20cac43547cf9a020d0226cc7cf09b232524b9c41b021a25ca545ca1708e91d1e15c847487a30f443a3478186f21e02543ce5f063a35340308dec90af215c47a4a83910e018c1ab4a5f833e06844434a4b949a077a521c53708b22fca514c4d3099a140c5494a278aae095c586858492172e741498b48918b23144858000868f06ac1a38c26944b15e45c7489394ba06542c1458983de2a7402f80630a06224c2c44a1d801a002c281850103de0c6c26944d1899e134422c831a9437044c0a281470b091e3e27484e30f1d18a666280290ca2013419e805d0c51132e5d6839f07ca3a0c2088e1b0996043c0a28586943310ac48d4a17950e314250ac579168a1332248c31b1c8a12424ffc9a9171127964b4804c93c3101c70749db83e2133a4ecc0f104a5275e0ec852084932cbc1248014938b2cbc52f80148507155c1418afc93771514580493b889624ea45acab11169120e226848293570dbc1b24979880e334a468c4f711a125d66108e6092d335f440d46c187aa1b02480c5411ce522ce1658b4b171d21a65978aa090c7101c27588b289ab167c26a481d86de109a066c047019a1fb240ac97512f20b6c40e460f902a183a2f8c2cb1202004c2f842f195ea1972172c2e505e221a2172ca1510c60b9450c48659afe31d2177c2ef08850bc617882d710c916666c6844486870d141a1859900fe2b824aeccbb068522761fb8b5b02960ffa40acd171c3a2f3c18f47bf810601923cfc1ab03c113b63d684ed17b21efa174c2e909ea1e7a189c4590493092418947a180b6017428545f188b223d2174c7a309da1e8216fc5f10abd0b763c583c905bd0b6616c8d0b05d228ac16e8a2685b30b6444e42df89ce257216cc2d914520b7c51242e985d20b5c51a47f9902a1fe24aec4e90ee524f618c88951d0524ee26988410999122e01d8d7a81bb122c06e4913889a119217cc1f105f1035e3f680d7008d24466108aae88cb1504232490185a62da4165806315b51b0636083cf0d7123d66c284cc8253369c6c2812891070044441486990d20b6c50e488990c2035c4b344918a02161a044c54d0111122e248848a90ff21fc0f2488783de000a441c3191d0521fe0ec8add051515de2a6857686270c4c26948779a6e0ffa3c4ce7109ce13a43c4487580061f323e9c4e309ce1f4a437ca4b1053344c3e24701951618ba1b8c97710510c0623784b685f70dc4032421d8a9608720dec7e9037a1fc217ac2db13890bbe1b08392836706cc3f442eb86021c020e6c5250a420e2c1c182291662073403241c585d6071417d82ef05ea21ba3eccd91187e310c3ec46a390ea1a8c16d82ed143521d650b886305c22852179ca7b0a45046e3f787e905b6231400082f3023624021abcc2906c90d361ab834d10ed0cae17682e113fd0bde195893d12750bce48882db12250bae0e282eb05e20ba444342eb90ea0bdc51541c5838a0bcc17582ed11190bce44182f3148506ce0e981b30fe1219e2788b188d77061410446a390ca0b54433469f8d461aec1bc869e89ab0b2c26a487b85962f4c5cc48579c0e0c6a415ce1f1c3237da40ac2411027204c47a8814905320ac41480d3102b311c40a48558ff206dc4f2885710b20b5442a4873907a0a2a438ca830de51a8e1bb837d0d45216e3d6837d0ef1213e05d8da7169113565e984d48007000c267484d90e6316443d4841844607ba17ccb2f099d07165178a2905f221c20dcc1c5187221040dc89ba838b276c0e289ae815700c4055484b82c62e22117c20f045d212642481b7037a216a424c84f039e276a41fc83f048208f44b4483f92ba2782117c06d037208bc5698036901b275c16d89d88ff320343fc483d80b6017c0b2483b839e07240de89aa904320f441f82d510751fe6426884905aa212a034c7f9103a2084444887f112201a42de49e5837a203640682ed05c22792406c80d13d121ae42a82d510ad171e43585c692ef035c47a8812905320a440948f585da0b6c4bb488181c2035c47a47d9987e22021afc4ef06bd1eb63ec87ac8def2d2c5e98cee8dc7385c71a858486031b8c18086f6988b1ad40a987ae972b0ddc3c747d99ac6) (q (ReplayFast.packedGroup 6 0xba22fdcb4311361332080c0eb0e05036e29b8b84812b156c04a81011186036c13e8a790bf634d460783c305160a7453b45fb812a040446180db0bf631fc275827d092e1e3429f8907092220941bc8bee8bf726a46078c7f16ea0f0c3cf8b7708910a767308bad176a0a4c57640db91861aa41e988c30d52040429f849109d20a745d288250bf218fc1bc80db0d61144e0ad8b78853b1aa44618101078612440248b31092e156c29f829d104a141425c847711d223c41518513180d0a7635488c3012a040414e83c309220124274853f0f86398403b88f505461dd41b985fa8eeb1104291836f16491aa6461809502020a7446d84ca89df0f3c3d8436b873e1d94550429d8202230c3ba855b14ce34d45d2809511860f0c08084970a7e0a74354836b0d66151c2778bef12f2199a14ec1610892110c1b0839300fe0a7471981de94cf156c4618d35012a040446183c305fa0584224844315a20d841fb80bd11163834436861315662f0a532c13d04a5292e2018e1d07fd28c66a48444943b180c5d449c584a608d40d248f588920e14445407788ea01dc6f248db9c0a05841ec8ce5158a0d84427888b1c3a2ed2461c101092e14fc2a4855f0c9a1c7c2fc4425884a28c41b78522909f0f646728ac51cc22c5a3f0c3e51cc11f0e6528db48e4b03bc0ef467384fa31fc4398e4e850714c429c827d050626da18bc3f706910b7e0ef8e3301f9040616f84cb020103be077828a8203125c0808b7d0253081c68a410188a602ec5bd855b020212e40948da509a61b9c613852309f2025415982bb1af20b7c6c2800f0ce60c5c73183e50152312a18bce05062d19ce04a8b7b0ab602ec25c82cd0252309c29184eb092e0a2c13985d08253025405d845305be040415d82b31af219cc5be8aa1073e155c52f81df025201647028c5c825321dc1fb810f04a6003c13c81288d3b052c63546738ab602ec08082b3012a0aec6bc839f08a62a842ab82df0ce6278c054808d1caa21dc09b8b788ce7114c5bd855b017604041598095057635e425c84f91542155c16f84971c0a0c5c212828b118609cc29184eb0ba32adc3a1410185be156c69a81010ba22df405d8d4508a6287454145d181762a546a285d1004e213c42089c48ba3245c2ad810105be0f7c0ef8a5b11b513ce5a6810286af296c35641018ab60b7c69a81008253225c2ab8886820302ec33982df152a35142298b7b012a125c2ad84b916720b34094802709f20d5c1f381b91982151c0808b0086af2a5c18b83df02090c5e331815d11e90b7e22980bb16f6025416f83c3062e1f845be8357073e13cc6018a5f0bba11242e8839289230f5434e42fd8792373216fc4530176025418b82b3057635e45258b7d06ae0e7c550855714be17745be8453012a02ec15d82b31af22a842ab8a5f0a8a0a8c24b81df16f20a2c01a827304f2221c007810f18d6101c334872505be0bf41bc87c286af2df405d82b308a60d5c13e849086af297c1ab81df00ba31741ec8b0306c23392525c31701762dec04a87e18ab612e448b84531496309c6d084f90fc2056c4b04a4b89f21f840ad8c0502c623d60f885228fc32de4145827900ca0e345628c2b01050c5e22980bb012a1f845be83168fc302542ad87e1122e114c05d8b7b1b3e2ce454a88f5025232940138a2504f20a2454e827b1bee3b040324a258516094c0b0815b01850c5e18b827d0ffa287218bcd4514be0c5c54140d181a21d4a4d9c5b503e5081e2718c20812b02543864205840a081a04ac09504be1b2a49ec4f71bed1dae5e3825f0ed5242e12f87089187355c22980bb16f613e4613851d072231ac6fb805b021e003c0f748bb82121cda445c44310970a2c0a684268f3f056c425474f8a461124445871182c607c210ec7310e9e08743884095812a12ac5d28ac71a121e7a44ec3cf0e9d025604a873e90fb0f3c3a24095812a1c6439e853f1d0e18fc1bc80da8f431e34340c4971a29193e1ec860383762bb2251c2890b0d025622980bb16fa125c2ad80950ab2128c34087a11a6a304c326864f0c062a546a282a30a7e08e429e839b075a22ec2c647a188a60e7c550876500be2f8c0014765970621da340cb7d012a128c22980bb092e1a046a28a828d03114c265855b06ae018c0018a4d00c215642a48aeb17c60ecc6cd883f1602138c3b244a38176128c6a285ed062e02ec2518d45012a2df42298a828947156c04a855916fa02ec22984a3073e21f434085dd0e9237dc73f828a8e93390c145468182ee17b2251c2b308a60d5c3d08c3903d22e645328b45088107a61b1836f088102565be855b012a0f0c0f48d35094628720f4c09503d2132e1e7873883d302ec1e18b7d0946242c5268a66812b02ec0f480951a8a17b418bc93d004e077a04ac1e90176156c15d839f11860c5c26580951bee293434085dd0e92292a2eec5dd03be163c1de468193c602a400781ef153a21ca04ac8c3062e0e7c15d84530d0202542f0c1570bc1177659a81de812b1d2444e80fd144a0fdc04a85dd18d522761cf83b9113a040a3a4c03b13cd1a064f180a9011e15e472a45e182ba2c32265c39f0176114c2ad89b3185a174c20883b90a7a132c61f8608899737dc2c38e49099507a65be80bb092e242c0f485490abe2c0432685e109c61a04084874894cf02ec15d82b31216) (ReplayFast.packedGroup 6 0x113e60584478e1a152c35d4337862a3982194c3150fc10b1e6e8890683c30f645628cc91cc1034627380d103c20b1c2dc85410cae21f2163c1e109ce28ca102c3730a4507860f080d10a820ca413084e7040a0b1a194c1e109ce0ca4102c20519c90ca6385868285bb149c606421d89ce11920f0c21d0ab6078469a8c0c843b03442a08bc7088e087427382c702c209d416e42c78cae1a2a10ec767178d042e1c385230e9e13ac28d83c31a522ada068c0d10976117c16384e706521cf410e839f0216397c2dc83c3176a332444e85a51d01087639e84e70c2a0872194c4e709760c5438880d109ce15042dc85f914a20cdc61e42c781a2139c194873d089e0e7c0858e5f05fe16e41e1873f176a0a8c163444f981616e2194c4e709760c542dc83c31cc21a940b082050885034625d80d1170a0ca42a0844f09f62d4439e44fb88be1dc4360444f870e2bec0b08b0309d611141e18e7c81a30ca42a0844f09f61cf453f85470ada15ac58085e5079e034227dc329089e117c3b88a32889f12ec2b6855b08be0e1c57d8bbf09d625a4401830d02ea364c483828b09f60f2c606864d089e1cf227dc39f0ab229b40ef85dd0be90ca625d856d09f6139c2a3855b0a82191c5808627065234d238dcab710c619a2388ce6106520f0c66a44fb870e2bec5df851b09f630ca367cc171c810ca61cf831506523a0c151800f1276118a2e5c3e5101d10b618a842c873338f41cc451b82b61c4225dc719094212ea0f4c1e9158d139659e8e1489771394081818115010e4e4c18c6e840b101c1c941c1873e178c5f641038d9e0704081871b040a025438e87550f12125c25d42058206025428d86cf0e361c7402484e9092e14fc2b585cb040a07ac39e82cd0eb2132c2dc471b8382025436786ee8a37070404a86cf19f912ee04a855b0a7e12ec1c783790a36070c4e643378cda18fc19b8d1e8d831dac2dc437598fa1b2a0e0c0950d9e040c36380950a92070473c8b248383025436086cf020607042a4853f0abe0dd432646c182060254367855b0d821c6c24b809511ea1704607840704fa040c04a86cf059a0a2c3c3814f12061d3238dc6cf012a2bfa367c6cf079e040c263871a8d9f12842a486bb89ce149c2af45c1892e170435d80950f711aee35d80950b821dea35dc103012a170435d86c7879e1eaa35dc4e90b711a1607480e3024517062e0810309951706250868483c3340c32641c1890e1a6c6bd410383c2070408182ef84fa241a081c0950382078435d82ef02c22b1467283d906c2174408185c1017e244421342ef812a1aec3c484970d9e302c64f85b905de1d7a35dc1e10382125c04a8e05120e09f436386bb0e3a13a436746bb98161a1627386d483c302540f087f50d1a14fc412868f0cea1a1411686ba8feb07840e0890b0fe925861418064921709f425e89a90aae09f463f8283161a26da0f0c1c103c21fd23cfc79f0515209613186ca8feb125c04a87f50e751abe35785b88feb139c36a83d587aa1a2236ac5b90e851b3e39687b10e390a0e13e855718fe140c0d082830fe91b1e5628ce507b20e144ba842683c309f44d48a7916ea258414541c183c2070404a8e788d0f242c36343938a7e151c57482ad84e6241a0f0c1e1170a0ab40e080950f122b14672836107b205841c98865096701fc4f3439399ca101c0b0855b0966152429f828b04e608945748e4b0da90ab60e081e1012a2e140b0855b096614fc14582ad044a392c36742ad82c20a2c1128e4b0d920ab436342ef89be149a0f0c1c1012a156c17781e10d0e2b14672836109621a6c1c9470b84c21c32343caff104a12441548b7c888f09841e6870a85df07841e181c1012a156c25882bd07aa0f24343869b05de058416c8b4b088d0bbe0b083c305dd2c963c48b0083c302540e088f4809f0784526804e95cf0aac38b4a59801629d247ac7891a291a6e01d81e68ba301fc1c94515801e07d20e0c49703810b765738a590b71070616e81c103d31e7c5c5828a83830b740e081e9120e2b145d58ce483d3070447482dd012a331c57f84e70b720f0c0f48515073e23d40ad8163164a07c42208a5d0a3a013a0e0c54905ba13ac04a869b120e09cc1148287029a07041e185d08d3714fc6638aff09ce2f1c1e18667080e1a6c2204bbd83620c0a5c2cbbd04c6324a16ec2dd158f2e14457c587051610f429142dd812a22bc0b0890704e62f541e18443080e053416e8ac711e90b762ad83c905ba2b9c39a4bd5812a1d0c57a85b88d370dcc34d48af812a2bfc29f852306e6300c45784908d370f241ea853f17aa301c34d4c03998e025457f8bc789ce16e25c5c4fd0afe37446ec8b8a8a2b0ef453e851507752e1640d8523070a3742242c44d0909220e1cf888290230ad470543a1874220424dac51d136922b615a88ac865b2f6c1964b7d8a8239d2455c27d197d163e2c788aa8fef1fdc5d64b31827631aa584c15d05152b1e1cf8523157610e448883bc957731ac0598aba94cf139c60a4a1d9822333a4bcccdd0b0123c611682088c1f0e7c301860f143923a66008c7305c639740288ba9146122a627888a886eb0dd438e48db879e343a461c07f1af51f0e7448c228f630f2415386b08eeb14f458483bc8e072ed45d485cd07c91ac629f85f90c9a350c2af41918762315c0c846a98792))))) (q (q (q (ReplayFast.packedGroup 6 0xfc050438180ba0c3c1c0880286a3030c2138c1706a20192146c28d0859113e14784b112950fa61eb8aaa877b0a2c5bc82791a021114518861482430e7c5cb8ba102420cdc21d8db10a6236f43a4891486a309e467b43258326139400780a917510c7e679853714be0be2188c0c504ad0be62aa85370a76398a154cdb10d3a0b72146c439172d021e0438a530493001c3a0419b82c20bbc2138907088a09e4680406b881e335c0354087800e021c0cd819f99e61e6c69a84e7091a14b20cdc007010e1c9c0cd8c31090e067a107c2ab1161067e15584e71201066e69a845f051e1f4c296416789e22fba095c8a90ef104464e089c305c22082043c45f0222021a053c28f1201021e00380870256381472d828d014e0c9c13c81a10e4a03bc43f40a79c0a029c0528819049213e40cf8167007603bc5e282f882cf09240cf84e7063d007e00f8c648257021c0538007019606b411d82690baa2b542eb85f3077a0aa4095855718fe09f453c8c0f0aba09541428c37083d04ae41b850508420c9441b81ad08be08ec14784b102560fa44598a3f06a2290418885cd02ce067c4fa819b041e284a1dec087014a029c00382a9089e0c4c1248d790779113e41b849d02550ef60cf88aa855320dc00382a8863f077c2c881e48553117c3e9828f08c1021e003845f010e0aa414682af9c0a396c1578113064e09e40d0831e864f2c1c6c082de863f1ab4145868307790b7e5838065194e200a157ce05084a0e7c5d482dd171e075c087830d066a003c29181931afa364c0ba87248553001c41b845f010e136415782a9051e12c428284210b5e2ea41518900855f021c157855718fe09f453c8c0f0aba0954356831f152e2e0c201841e855f001c41b845f0bb9075608782dc810f001c0438e05051a075401d81f10a46148458381db166e09e439241d59c0a0b3421288c102260abc0ea815d05120c9c0f883bd13ae1ab20eace05059a10944608113055e20dc22f828b01fa0b7c127802b03aa113c1cd82ff105215042738a610f510c9e144868285bf38141458279160e2d0429142af83be0b7c0cf82890d060aba146c837098d021e043828d055309f453c8c0f0d1609f42ab8bdb064e2eb2146c837000e021c09580bf873e2e5c18a8aa714e2200a043c837000e032c0d6823b04d217542d4845f071e170c2318c7f04fa0a342588949143e1dfc04382a912fa28ac05f84e50d362c32231c38f000e117c2e18463051e12c4414841d1489118e003845f04c6118a2eec505071e0a3c2588421148e170e3c18b950f95131e263877e8b5f10744374591830214a624389128a4f2e5c3ff809b17422a9c0a38c82893b20641b244618a82191c313890108c22ee2231cba905461234480446188c2316c39142dd873e21da131c78919e61e2a0eac1d7151904ae41487610eba1d441be85c282432e5c18a844681c70df4095400789ce038c13180070d49038e00380e301d3209434440e383aa098c1e180070a82117c16e846301d2038c090873688c7001c34442dd873e2ed45d687f71cc229f42d7800f0326040c19a844902c605ac0d085dc84c70b7413186cb03aa001c24b81e10da90fb65d482ff155d0b7624b82dd0daa001c65681d518fe09f424e879f0b490b7624b82dd000e075434981e198fe09f453c89a9097a27fc4b041d589ce001c1f686a707da001c0f084970d12118c39580a303a9118e607827d080e0fbe24b85490b220a2a1f6c00707a6179460784070a4e125c2a083ed07de1d121f6cc0f080e125c2a086651c222c042c6865b06e60604294852b0c3e182c081846305460cf417f83ed0e6d179600383d3092e179432bc5b90ea5179624b80070a4e17942a0815307e62fda2f2c5b90d25149e003855b03c2155c13e8c0f0836278c32f8257046e0a961f285ae83c30a9400383d2814306840ef400789ce028400381e10a4e302c05084970b720bbc3a1452782c22b1467283d906c22b4405f89bf084d0786050845f000e063c08181e11816028413282a5892e1b520f0c3d9066e0782003c4e701420a9400383c3030f0bbc0b0844316060d840c3439985de1e72003c0a105de001a1c9c161092e241c702827304f2340455c8668854b117c050811102c20a941e184431606104c48382791a0237f4081839317850a960508265000f125c2dc800684cb09f43fe40078142117c08881ad0196125c11d8006822305845628ce507b20d8408889bf030f058444540a189ce132c24b86d51cb6117c0508557092e1504708873f0b2e1b32050c4e70141060e1cc8668814302842938d388143125c2dc85e50d75001e708873504ca1ac40c381830bae0a9400380a103a9179624b87431cb631fc13e8a79181e106c145815d161a15742f287248a4f132c29386570d771d0c347c27d14f2303c345ca7705151a0e07b80f117b6094c099819f03ae1fac00a465788be1d0c2ab827d14da040c2e283270e4a067c1574615950a200a193c28b01ee03c4099832704ad17d60108b5700fe0d122f2c1811c21169634782630da1149e24b85b889f70fcc20e8a39193227ba25dc05f00c21432250c00f046a067c5aa4465804e0b0a227c19302de2c4a223c9ab09990e2620c8dd2858f05c42d8823918450346250870d088e113c0688743099612ec130868919ca2b1420a8389058d) (q (ReplayFast.packedGroup 6 0x9141258177001605e455083b50766313402188f30a3a0aa465689cb10860b844e341db9556001c0cfc83d0512054a0bbc177010d054e2aa813d034a29942d7413d801e08d41884137826e20ec41c8834826f070c0d881c9108d04d615e88c5177a1fc208fce770fd902fe618800717fd029e0078235144d02263668153121e07dc4864087834a3654439401d84fa0d2c6de84d2800f00740038cf30e810076124801d15560f5c6188487010e0784003854108be022436c81a314ce340c278854d0b1a18b42ca861f014d022655583d7078630c4243845f017e1f342968088817f2aac1e18c31090e117c05f80a104c614b205fcaab07ae02b42aa84a11862121c22f85130142098c48980bf153a296c2d740bf88be0af40c08717116d02860f0831f0a2615542508aab07ae0c4c1c0828d084e0d4460b800900ca064c05040a79772099c24140898e7a1464398401d803a001c0cf801d000e021c42c8659015a117c69a83e7089d01b618a8b97080214cc29d8db111ee095a00ec45f0112155400e806d04fa09ec09a80a7003a0224679806d04fa021c13d8555094230c422f813d017e2ccc0ed816905f237a408f81bb1015047e20e83bf054604dc08f80d381a6037c2ce40d391f6034c48c411f871e1a7c4758947023e269205fc45f010e33cc13e827b083a0e3c28282790aaa05a405f8e5d0376020c167832105f505a63f98a9f018504f6144806c814f01b413d827d011200742aa845f014e04d61cf864105b904961348acf15ad029e00e808900da117c0438cf315561554250827b0226029c25f845d04f230c43f98125017e0ee40478bd7015102fe04380be824b15546798b3303b60d0c01385bb002902fe4798688814f12fc13d8279151232cc4c98323067e04d415b83b3015e35e4196406d803a02242aa8cf3010e0a0c0438089003a117c05f860f0112117c043801d017e0a2c20e8cf3071e021c2aa84a103ea2aac61881ad000e08ec54482e305a2029c092813d0276094c0ec81db00d9029e0438555094207d454482e319e60e3c168841d155630c40d6800708be08ec2d7811303b2076c09a894f00db01b41a98285014e0dc2036c41d071e141412c806d06e205a4440834f10b904d60628a9f0fe502fe2aa84a1097e117405f836b0bba0a2a05fccf3051620f45448cb3064602fc02c8802817f264c60c401d8112155404384a1155633cc0d6800708be08ec00e856d18fe09f460786f70a0607bc34788830bae29b409883eb071e019c145807d00f202fc32f83531b7a1a8c1958813011e084409a82770bd217642468268817f0e3c22f8ba91c520b041a5810f002e251402387ed019a19ac34f8991026a2b6200ec0890aaa021c2508c3119e6007418f80bf065209e413d8289110e112c1fa865f1bd2076c1f9841d02721a221fac0891862121c1df82a309ce288a194c0870942121c2a0828b107a221c6de80ed077e0a8c2738e72826f22c43d6401d811215540438cf308be04dc13d8329003a2a2413c845886e30e3c134869f0bb6281c4e5872911090a1623184c484b30e3c23084c4803b021c09b827b08be1554194811304f212845558c3119e606b4003823b0be62a7418f888700ba135429c8285077e197c12c81d903b60072142cc5d05090ca61b582dd0166043c0048a42803b10741c782a9027209a434f85db134a272c442859b00390aa61b884c4850b10741c78e2906a6030c479869f098a26944ca8119128d09ae142836a826f33cc09b81a105162a242db8458826f33cc2d782530552142a053c977109902260538087000e117c04484c7026e155c13e8a79181e2dd4145814116e605944c983451a66306415b843107ea172c54f8aa0826f04dc13c827b064d04de40383e5051620f409b832703e61fdc09d882904d503766d985208113029c04380070112155c13e82828113117c26c8541084217e43368089073e278c72f82ff119a1ef2044c42101121f12053c087000e1a0c19480a704f603741668b79028204f409d825314b620a41f2880704d727ec4cb826b14410376053827b0652117c06e8557181e0c4c3e98407029604cc12b8d79056e075c53e802907860d141b985410cca1d4206ec45f1052107414784b107ca201c52440a78652029c16680dd04f20a243458aa910520f944038c45134d0376166828b107a2a240b2899308462a946998cbd10520f9440389fb141607e447640a78652029c139827d0a82117c3e985f90cda20a430587c4814f0ca42f28329014e117c3e9882901b9029e22f87d30546029a285c06100be11662858adb0636004c22c88868d1701940f88ca515b51a0e00384c68c1715342ba45f396762b6c18d8293002600340dd88988bcb29e447e40dd81ba297c35682530cbe0efa06ec5410bf219b422f85371b7a197c1df82a312020374655875c8bbb04dc59845d78836303a223c447171d16de15485b704a517561f289748b6f36f452f45af9ad634c22d4c15b082635822c8c4bd061a01940d0828b04a61ab451283f7001e00241ff804d032610f44b88344861b103c186840a850b14dc6f48db110ed0a0e4db8285050501b644889d312fe2664508806d0b6d12761cf82a907ca1fdc53e8aa7026e00fc0934131873e2e8420d8b83026112360618461015e118e4bb87ec88c305a444087ec8143) (ReplayFast.packedGroup 6 0x138c044cbe9170d01a61cf8bb514fa0acc6bc877480ab167c2608470803f05b459c401d873e114c5508883125a35e200dc4e30345001600e800519e62e040c74005803a067c00f89bf003a067c00f8c310036063c237846b156a2aac2aa8bfd00aa2afc13c8a93000601a455f8273156a38144b5810f18de00140804069804a03cc4bd4005859e03f45a683a910aa36dc00281bc80ab0a2c00fc01b15561554078801f18fe09f409e8d7504a5007e5558555003625ac5b68c31191203c40ae814f156a0b3c0c7846f1c0a2ff406583c3090e156c11d828904b609ac0998257010e042428288770462018c1058c1918360c8c00f80550656073c184884d00d21e142b786a280ab1e341468bf71a761eb200fc6db02ee0494183401b955615545fe80cb078630c4243855b000e08ec0d6882703b2077413481db152e29bc2ec85db021e31bc2cd81b1051603f45bf827304fa09e4123829702e62d3443a80030736034c05785f9074a18fc3368ca90112054400f802b0ca2006c3ea888f0fa1006e0ed85f90cda0224069854d02fe15d42ca801b01ca0d3402a401f8fd2007c462417382e616fc643811a83632aac2aa83c3000e053c0788de904a61684139827d04f2390c43a80d2833f067c618801d0362063c237846b15560f842aa828b157e398c17c8a8f077d067e0cf81b19862007441381d910b2155425082f9034b064c70a8d04832f074c0d887f082ff15cc14241778f1a18ec32d85df04e207ac36f88e30df10406133863b0c8e18c4080854d10ce1652098cd45110d03b610881c903862172072c42f0f69034e32d8a55011232bc3da40af83b609243ac40898f922f643e3401d800e00745c0873a80ef0224072401d955601dc63f827d14f2007405780d30a12089c06bc9d90515034e057827d18fe178414540af84fa31fc2aa86730a06021c1a5800f034a35a200ec07714f209f463f801d0d1e175c145872502ba2c342ae401d80ee303c5a585550ce631fc2818827035a29e4607827d155630c42aa855b000e08ec25088590d1e07bc4df85d707d60e7c098814f016a264c03e801d077e2dbc076825701a6204c11b848d0f02049457988c8803b209c2ad826304fa2aac1e18007054602bc714801d06960bfc23086b904a21a82069c0d70d7d01de5558c310aaa05dc03b8bfd1c0a12d413b825504e6034c23a853708ae036c6ca83f701e621dc09b863b04ce1bd42a6865b15d2165452a84ec81a705dc03b825504f209dc0ca827318622aac25a8e050aaa2ff41e18487054611a4069810f05060aa443b839b02fe1f6c1468be70bf21ba41748bf30f450406080870682ff0a8c14682b711ae1e341d682b90c0e18040bf862b14aa065c2068bd90f750ade5f382858a9a0ba42ca428398622aac25a8469054615545fe83c3142e09641414255955638142aa828504aa0aa629d876484ab095c12a80f11c650a362a18726850b0a2c2aa8bfd155609dc61884b5078603c406d825708ea096415182838f1a0a141418742850b150c3084283850633fc39b42838a9a0ba43c8866684ef30c425a855517fa02ec229826b04f2221c06982351a8a0d94545426b98622aac25a84530aaa0a2c078813d167d01de0bb80770489099e27186fe84b30ac415c8d7880ef2aac1f08077155630c4234824b8aaa0aec1d982b314d1067e0cf8aaa8493153457141db8a861cb203cc079183105de4138139800e1cea05fc1b7141d00a62938ba10a7214c418b40078492155401480bf02ee04e42b383d714a6001c22f81910e4e001c22f818f03b60af434480ad0556028c48f81c31265076e003845f070e2bec0368bbf1afa18e416f8227026d05de00380290aaa294c2b383d70aca121c1e186c90556139c364867501460ec445c860680db17140368439085904e60bb81db0aaa159c2b28487078604e415583ad0c0e189c23341db8aaa00a42b383d70e4d06462aa8a5313522dd413e82cd02d2021a0bbc02902ee15542b2856714a6121c1eb83c305560644303862709ce261a0bbc5550ace0f5c00386e482730e7439b411989be165a061cb55157e2af412b805f018504264ae838e8053001c014810909ce14a46184109955615545fe83c31862121c0c284e70a5a1b22069c555001e06942dd40878aaa271412b4029810e2aac0ed80bf07c2001c555828b04fa01140ca8b7908be063c2aa842502d2036c1b58113005204dc0bb83b511e6131465682108053117c0c780d300520422022c0451c423602014c45f031e046404780a90052035a084c4c50cf604244c6411991e60462069ccad07e6034c5788138848b12d46184211937a073c42141ff857a0c0c4dc830511b107d6056811f000210ac0ff892881cb24740e7880080f32cb41718079001a0c8c4014089838607244024087817e0b3461881db15560f842aa800716f20a2c13c868b00ba021c17c826b1c86022449584d10a3a020c5788c2b077d022605f82cd03b62de42aa8aab07c2021c135811305160be472182790d161094287800708be08ec1898639160e020c0258d7911ba0d240458119031e07d406f80e5011220020fac18f03ea267c4ce88230c8a266a0fac08901c20fcc418411988be063c2628cad1342249c08c898c810f02fc1668c310be2076c5bc828b084a2aac1f0800708be063c2aa86e7010e))) (q (ReplayFast.packedGroup 6 0x2e042aa80a100da144c145863904e609e46808445080e092420780650106012c61b80c301be01ac0d1801b0db208b419740c392d6030a06fc005014201140368a5307d202b45c08513051618e413982791a0211145a58249168604040ca813d03461b642788bd90cda18d433f80df01c220ca09ec2c902a6057c0fb813c82bf2484170892282a71f5c58c8930827b24dc170893480db2aac2aa843f051201b409e818d0066096c1a2406d955610fc0ad8c3114a61554144806d0b5e054c09e83450dce35d403182b904b211a46fb8897183104d65558c89015a155414485af0dce01b421581f5123501b62618b2d08ea002406280da80d718e403b4045800a028400380450eae0644122404581420804003806b0eae00141f48a530aaa063c0038c15015a01b409a8513008a05a40ff4135800a144c00283e914a6001c60a80ad00da15540c7828b04f21a2c40d815f021e15c406d81ff00860084005842b16722a7409a891a83ff23cc03b867c82bf063c00780091aea2a740218053026e07d40ff406d9556294c0ad843f0512148c2d7822702a501ae0508201000e1edc00283e9070e057c036823719ea38dc0358d490616200c39789e480d72bec0358d93051509266a48614846f2aac5298555070e056c14485230b5e04f46ba406d87d2294c555806d070208c467a8513084d08c61c382038a36148a0afc00900220b0c43c8e5313ca2cb4026831502bd080600384b518621d5a0fdc74b0e461cf43ad83f083ab2d2c16582cf05360ff20cfc38516a5028600280a10a26067c0e484ab1c0633e41c2838d03e201946c981a1120e35920cfc0a119e6067a0e9c0a90cbe003c06b418395ca339c0f340a1800a02840c18a53030e327417781d30f1e1f043e2854d09e2070a0e9ca5305de066c21087c51a3232742a681c3855a16520cdc2ef08a60e041b28a5f152e066a0c3c16107b22b1467280f3030e103c1cf80690ba214c42798906830700140508a53033d028605088270e8104ae24988a881d70ad469e81e108a602ec44380d70316017c32f8d988143001407587d304c602843e640eb8256001c07587b7000a07840038c311556121c1e187b903b630543da86470b26060c4518b9a830722a43b940eb800e04ac0ed80050f6e001c05087b50c8e18c407587b28257001400383e90f6d0426271875e81bb157c32985931169035e52f8b65110d001639c8005181e101c13e824d079e0fba05cc4ab1a1235045934029862a3a0a002c24d092e0f3c2a48005003b2cac58040058172035c06e824d003a00a424b83cf0a92157c326853f021200141ef824d08a604ac1248cc0817309341e78497017205ce29f85490abe042432640b9849a007406e8029079e001420e83df07e6070c3654029800a037400e824d017200a404a896b1a0e05cc70281d482e70f940548bac80530e7c4ef8029046e0f9205cc24d092e0f3c06b80dd0a92007458080b90e3e093404a8ab5059e00142298231003e060a05cc24d0a920f3c24b8b0114fe037415a801d01ae00141268497079e15242af864b14aa114c43d8b630176007c2fa818303a61bd420480b902e5060e66083e509f50376003801d049a035c1e78497000a152425b80dd07be060c0fd82bd114a28ba0fdc3df03f5060e20e8d2b149103761268497079e15242af86550c3a192c52a864d003a001c0c780d70a7e040c06e839f0052042653f85f881bb1ee43d28433017333a440f401d81ae00140c184ab1a12380c67c8363003a072c2868d7d1b26068435580ef1ac900765d2818b19f2194400e84ab1b86380c68480b90212037422988568307035c12680050a9209440c183df092e0f3c0fd8af5160107ee0038497160207ec7028425118213743d941fb815a305449c820103f6080c492892f1ace0002128c24d092e0f3c2a4855f0c96295406b8251000a09542ea8e05084a2aea12ac24d000a001c12a8e0505ba109446080b3055d09561f28337093a1fdc35e89e10d85094612681838a920f3c24b80070f721e940c140d781ae1cfa0a8c4dd0f7500760a8801c849b00143a0424988a600a404b809b01a60c541d382b910be1b9c1118add152e091e5838340846f2a6c70280b305b9070e22981ad0386007c4f781b71415070e4e781c3141508c62298ab51406007c18d8a9700c60174108ca9313b5074e23581ad0c6e007c1878a9710aa212428e838b160e37dc13c8d710515073e27483c48397114c4da40b994ba132405c8d8a803b12ac70180dd19f235ec1b1801d159a01fc12681e4839312ac5ba827d15de303a0cfc0070f6d042615a829881af035c253819f021208b427184cb0cae31fc27581ca8363309404a417f873e05fa095c4970e36149c04d827306ad035e08486ed0212067c0d8800509c6152424b80d71a6a2c0206bc50f0392035c24b85490a7e17e4580863f078613bc079812a8393125c29f868f0bf219b4326863f0a7e143c2a4855f078613bc07981671152216c65541b1800e1eaa0cfc109000a1eba06bc55718fe09f453c801d02a20a742ae80d70ce505fe6838d1c82ef138c2cb41738812186a0a8c2b51a7a171438141338fca2fba084c00509c604243a041259a5232da084c3cf0d010406229836481e70e843fd8b7113bd039627185b881a7114c3ff408989c612542788088815f) (q (ReplayFast.packedGroup 6 0x8fc40b40df83721bca06bc6fb0da5031613a826c812701f40e3406f80de017466d831a80df0234037846b09562ad4190831b00c60184108406f9b4602ec04684a91852017425581c7012a01ba046c525019e0d7406d845316c62dec06b8c29011a0e345f88c35073e31ac570813b01be110c1eb80c4811b036c5b18b7b06ba30a406b845317e2198c1c8839f18d601fc070816d1bfe2a4404680930bda092c6cb40e18002036c5b1835d08a62dec6148bf1073e035c63580df072201fc331806d1aae033c2ac88ff18d62b7c07083b907b623cc5e8867881c331ac1cf8a91001e043a06fc53d02e202646ff40db999e348468d40d781ae036c61a8b7681b70d7456640d786ba2d8c61484131aad033e0678b2306ce2f9427b88af1599035625580d508ea2acc29140d5966e148a067c0cf05260a8423a847109560352067c0cf0639035655a8db5019f35341b48586818b00042ac40bd96d2298c28f40a192da0b4a04fc5ef02e1022e09f8141191d021606a81b880f3323c5518417161901de5a48d7680db016c5af4069844a38645514051905a0252024c00f0012064a022c2291bed007646287ef05aa04744c4811d17d6241200dcd951aea2a8a003c3d90b4e2d72002c3d901e50006000801b000a001c00e80451816006c0028001092e241c03682731c12206a022c0070002396c3a1404392d201b200ec01d1589001e000800505de00140008139000e006c24b80691816010c10386d48087010c084801b000a0e4c00040438d02006a003c005000204e40038cf9003b0e340364007800a0004177801b027215240c381610a7e001c04a801d07861e742f584e300861aa40e140438312114c06b888714be02f413c80ef18de041200ec549092e0212003c0050002006c09c8549030e058424b819b000e0f0c1cc85eb0f2e112422184e306e6101c4b74007800a000409c819b05de006c0b086810fb604940a84001800a00040f08c7f04fa01dc6074001803600040038cc1092e14fc00e849109d201242b585b30d0a1a2200ec5470039001e003801b00021a340228cc1092e156c0028afb09d6010c17e83e317be295a021c04300a10116000801b008a16942718cc10a8e125c580853f020606042ad849111e221c2022c0070036000434685a509c6330424b855b008a0bf42dc4001800a006c000851300f2170409c84ab19f20bc41c6819e80f3001400085130036125c003838719f21d64085832700c609e42c88079051501c6056894b147627c464c86d88003006c050809f000a006c05080710002170424b854901160a743c68d0c8117062c0c4889508a6111c52f888701ae10d402d808b1aca11bc6cc40018b82339c24b80070eb21e242a380c50e5a02b460a800116020f3457940c59a0e0c92038c01b014201c404fc4970ab60f2c0944085840e2c02038c005003602842e081390312062c6738181092e14fc214823b149e1524062878d16020f0c5e58491077615ac04f85ab0412012423785b3010a022c45f807102450316229850b1506074c1df40a1800a006c2ad80a1027203142d4830d02021414067828b04f234044ac40cf82c60a2403281a1144a145411540c5800a006c0508139092e03cc090873f0a920f0c15a80dd0e79028605083ab0036125c06287a70a921acc0d183ae818b125c1e480c38a9234fa050c0a1000a03140618730818b0014050801b092e156c2a480c3079634fa061c2b501d612fc6628a9b155a0ef2050c01b000e1d540038759000e125c27186ae810f0c546c140778aae029c6ba8e6680db0584289890704f201b2037c1370de501ae5a6890680d338140b08ac519ca0f641b0842700d22b44127890680a3144c145827900a223a4036838d010601ac5788c2b175101b6032838505e61112035c38d1461014614582790a260ad416f83bd012e25a2022c4b91159010e0b18387056a0d141188ac31535006e3a080050142006c1f48a530aaa26a41328c7f04fa2f3c2d7401b800a294c1f480ad008a0284035806d00a2006c145896b042a339c13d8abf021e06f200dca5307d230c42438b810a260a2c02181370036365400580528087294c2aa8c2b008611d4004857101b50146036800514a60fa405680a100a20a2c4b5821504f615c4479867480a301ac050804517021b84036800514a60fa40568c31090e144c145827304f201441b98e2118e601bc0ca81f51432068c2bb86d880df114c09880ba80a309cc37080ad088a101c5a1807700a201bc0108c2b085602ec650815280a30144032842b06ce2e640be815280ef18ec36c854d15d101be0418d4918022e4c309406d80d600145298aab1862121c0228b8107d21554050815b19120b8c21d843f00da006c55a896b08d611bc06182cf018a2db4144853b046a021c2d783ff167235d4031820b12a201dc0d186d9045a13c4504888912ce263c5028a1110c201bc2de4077815a0bdc390822d0655006e056813700ee1b9c0d1801b0db2047c11684f10fc6190a036caab087e0b8c6188c8902b6294c1f480ad090e2e042aa863b0dc201b455a896b08d611bc06182cf018a0a2411a80870b5e2ce411386e701be068c36c816709e220541bc80cf0ced037e0a9800103f20caa036c2e31556322414485af0dce04d43f680e10cf101ae0028a5307d202b46188487008a) (ReplayFast.packedGroup 6 0x101c2088c0b092e000438a8d290cd1001e0058057012a00ac2558ab5000e020c1aa855b00621114221840b08022cdc1f18143169d001e02b8031000e35346678444805702140418007092e015c04a855b001611c422a8e0d0bc6028c5b3810d0a4a148405e802b08722ddc0948407044e241c1e580708147001c0058057012a02142388e0d0a6e00c44b58e831c6e036c222408580ae0254236846f0106001c0058a9517462ecc08a8a4a8107015c005839f000e020c1dd864f077d020e02b80950016020c2378057000e0a7421c85248107002c018800704dd01be23780a28017002c003873c8017002c02b80830956121c03780010d0e152426d8b0080df01bc0188b048107002c035c4a90e8100b65888c310279002e0518057010a0f645d1800b006200b42398471152a31bc07e890700d6179a021c5850b9e14f2016c08507b2015c0168dbf08ae002c003818d17820724021402d801200b423b802f0106002c01880fd006700042f3402d810a0f7402b8033012a00b422a83d91bbe115c005803101fa2b240f38b11008102366d78472810b01bc01884428017002c011c031000e14842928385071a231c145400b80de00c40058b370889002e2548085095629ac01180090016008402b8095006200040d3828b0de6045c0cb408580de00c4222406f80de12ac2908cf9071a29ec041c031051501be04284a900de020c0038057080e07ea042c08501be00c4046851f029610e456880a2810b037c003808481bf2b1c018800702520a2a046cb170a4901be02b80950062001c6d6808d082a105c06f806f1035037e5c48dd100ca31fc35b408d800e0234042c4bb1039020e2758057000e148c40d8385010a02546d68083011b148c1c2803110950216003803109d6206c29084a90a460e140424083882e020c6e886b716ed02161458dd10e7a13d43b04083882e2dd45bb4057870e148c0188cf500ae01be2bf828a80af00c41c38cf5000e148c4b48bba8063015c25581610062009a02bc161014500c62548031087e15a2018c4a90a4900ae06d88f8804f05f40af4007800e0e1c1018007070e148c013802b06820c542298b9f121212a45f28cf5089213e46a4842714f616b41f1402b800e114c0138b9f121212a41c384750672112426985231082003c1f18cf9004221b40008598804f001c484838717ca33d42378a9910f200ac6a4804c800f114c27c8007004e00ac0128057006201bc6d08b590f7d01be0188453000e009c01984710a3a37dc5bf828a8063009c00380571a0e114c0198471041a00c4012802f09f20b44101851d087e10f46fb816116fe0f2c09786d9127d015e00380270316015a018c027127a13dc5cc8b7f019d009e003820d0016114c6eb809508ea2ce401382bb00de148c018815907960f8c06f403188a6001c1068dd7012a002c59c8475004e01bc0168031001a020c02080ef088901be003845308ea00b40188027041a02540058dd7167211cc004851d1bee01bc0208ad3021d01be2298475000e009c106800b1bae2ce40b0813702d101060d986f2800f001c04684ab008201f45358be500b236841458001050d015e22984f9033d001e00380570872148c21d891701062eea02bc08d00ae147428d844480af0234255845309f22e642918057184e0c6c55a847480af37dc04684ab1616001c2298a0119b20f646358db11bee11d404684a909f22e6440d8057164612ac373808511ca0264037408588a611d46fb86e702f601be1298c3880af168c5bf84751b4a0a4c63582be800f114c27c8007010a01bc4b18acb00ae37da037c08d09560214220851d1bee1b9c5cc800700de37dc5008c05057e06e2042c007087a1d3a003c08d0886112428e8007029a0682003c08d0956112428e8df70dce2e641c684430952114c27c80cf03460c64209806503da06e423782bf012a001c5d686f30cbe021435a41b988a62c2c23a41a38a3a37dc2298c27084e11d402f8a928343114c27c8df710362f12046cb7b0c6e1484292838d03e2114c61a8471011a2fc46d28dfb13f1067e5018ab50635066e15a84b683271c3c362417d819605f20c8c28b0a4a148414082290af601fc4a941518aca14c405180011782149427c807f02a20e420c3c0a30e71061600080d115fd060605180011aae11c40638353163a23cc544835a8147028c344417d80022e146d5816980022e1436940a380021c34130874100021c344c080ad0ad20f0c61d81090e861c9c051854302d21cfc24984f1129a05f45e983b112860b5406c417d8c0a14420b4c981015a00045e089091666228438c415f80022e1434841538a462a8c55283831ba105466718985095e2f0429983e1007e19240eb41418aca15a42988dc507c1004e009800d032504fe2f380fe825f0b9409788e705b628e42b78a3c818b114427a80c4827b141c11389d6827736a471a8d5107fd04e60c286ca818b13740f58233018904d64f58a4708fe28d2098c9ed08fa28da077c14701de07c45cc412986de15fc6c940a9887a35da048c0ad015202441dd40ab8a7214d41dc80aa824b00040688cfc824700447148ba9063504866178894823f21b407e411d82120412085c70103890426365825d0d110416000870c8203097c3a040ef87f22d1204ec5370a720272075c54103b50336066894481c3)))) (q (q (ReplayFast.packedGroup 6 0x24a046c4a90aca14cc2988ca308e2023455a896b031a2c2c15f821b1d06348429240bf87b6024a057c1ad015e024c03d40af820a02bc0a283db07861cdc39d8727055611342a8839d046614ba057c14507ba0f6c05f8561090e0f0c25487390e7e1c9c1488543028e101c1f9858109d602ba0a3c7370866186430688bb1a8d03b600384b8817f05141ee8c3b18360fcc0d68001017e089463d81a7051629640764145835a01ea0a1c22501c102fe0a181bf017d050e4f981d113b902fe05f89f2814737440514141828a051c647413d872235dc319401b84fa006a053ccf901c1006e2a98585014e006c7334139956a25ac0a1410b892e302c580410180021daa070c07100f503564838b090b5a2e245fa8b2f0a4502d639182eb11c21cf2038c11f0d12357464780711bba16b420f407b820a04043654071851601ec09c815d02ae02d407080710dee12e205acc8914e604f425c84b70a622e2406a407182720a2c0ab815d00f601c4008800101c212e425a8093154601a422f8b0d078602d4085813708de2152085c553090e1bc431d82670b2e0542070c1390516055c0ae807b00e200440008b891546160c2c383df096e14cc298810b08ea148c6bb83351cbe36e4201407b827201c41458c3b02ba00441ef810b1a6a075407085310b0a106403d410b80022d5c4b583550191038623986fd024a035c4e8407b987604e4145815d00e200441ef858300ae32cc08581c705b101c609c828b002200046f8858f02ba050403885850b06015c20c8e1919662f440bf810b01e203840d886f280e30a2c09c8df10282055c0ae858f073e00040a68071161a15e470c83ff07fa2b7c5b7807b01c1053609c8df103aa14c4145814102ae05742c780110b0e1064032852119660532070c0010dfa04940c780e1036a1b5a0a6c001029a1bf409280d7031e21144e682e113910536046847318f62c2c115414182ae05741cf8011027a090c25c8b890a46161c6bb819b13be03dc1df413d8b06015c25c41398516004408f8001004e19e463380930aa62a8c1f08e1902fe04da08dc1110ff2064a07fc0110a6614dc1d3839f0b0a21b41ef811b01fd04ce08f8688809b2a943ff804d0a6e0024014412b96da0a2a03ec07f00fa2f940ac411f820a09843a0812b0272338c2a980cb023e031639e80c50e8504ae09c812b0852041413087410196024c09e84ad0fba30ec2988141040e1cfc0c0837d0e8613c42498132827b1cfc39d84df0a820f44095413981960472095c12b0d96041413087410196061c256873b020a09843a080cb030e12bc39f844d0196061c08282610e821ce404983d70786121c39382ab035e384a095c25d020903762a780dc8223044441082ed05e9042626786dd09a5038e226848f0439028e5c48aa2812715a405184a90e76113425786cb15561c340cc8a730e86121c2b38531031e04e41ba8085090a188439e85ff1abe13ac2678a4d135e0b5c09b80931359028e555870d027a0424344873f0ad2121c2b3853304ea307c051866f0ce21cec3128593095a04ac3658719183a277c39e8727029a038a084ca730e861cfc0848275014504262b48109095a1cea084c0cb0211024e04981c702b32b0414541518dda12b43d5414d82c2159c2988a7306ca0e044454143863a3a0a09eca730e85038e39f84f10e72038c36585430ad2121c05740e38ad22614256873f0e760aac071413b9816132c1ea8ce5158a0d840b083c30276050c09e84b318e9050e2658c0b07aa33940a685ac82770f5460584cb02c20f0c09d8b79027b33945628b17109e332414e413b89960bbc1ea412f897e18a2093cb890a45048e697831c812302441e040a3893e028c5ec411f895e054206fc7fb0129036e09380da8153018406f4081810202a208dc14b1b35045e29b85fa821b14c450a40ef89d20cca06fc063113d037626b835e817b0f745298449088621945358ad10012322a051c44d09be13c4336866f0ce2188c31285930912120416a8516810b123c63e8bb71839020e271866080f7348c5d4402396ce12e2008c4110106008c0ad8dd902c6102c0328c8f0b0a161c27f85030a66386c5b78b6d00220c7403d844102c210a41f18a9b0962061a03dc0830822008c0ad840b1bb2161c0b180650a0616142998e1b16da004418e800916de151427f8175191e303c0b0813b087e301469083cb007e20fc03a86970d321db424b80dc8047020c2088c0f117a373c03d8cef11a625e42c385330502374413f83fd021e02cc60b838d00fe003c0118a9d1bee028c09183e280f7373c0428411182e178c02c807f0ba622f460780bd00f60f64483857b0a7a0e9c6cd811e80f702142088c17117a01ec1f18609038101ee2088c0f1b9e021409d80bd00b2102c0ea8c170bc601ec03f85d30aa623543ee853d015a01a41d383fb11e6046c6a28dff01b704dc33a40bd8822021402c840b00b6373c1c681d5182e178c03d807f0ba622f460780a3017a02b401882bd0a7a0fec08d40bd88222aea051c3dd096223fc0d4818f020606d4369408593ce020e20880610106373c1ae840a81070184208840b06d2128a038c41906d22e3a035cb9f0129015e27e83c7171100c62a983e2804728745b54007800e01ac011402b963a197423b400b873e2e8a003c02b0956020c0058031000e) (q (ReplayFast.packedGroup 6 0x442ad83df005101ee2ad807a8053026409980770ab6114c04b80950146026c0698001044617844208029001e03fc058813e812f01b405280110ab611bc04b838f0972077443d812c814b01dc04c845316f628a418a809d96f6114c5d98a28813301dc03fca7f0a92042a03ec0c30e7d00a60f781f3001e00a203bc0110ab601f403b83e501bd01de03e839f002201dc5d68bb513be0acc23688a70c061fdc2bc857d1bee0a2c41e8a9280ef01dc03ec39f036201f42378ba9176a03dc0528e5f05160a0413e80b318d615f4163407d8022002c587838f03620e7c03f829d013201f45d480f91cbe33342e34099873e2ad44b5813915622f8203fc1b116c6220c03f81b1031201f42e68bac80ff341c1cf8d1d161637dc2bd80e080fb06c41dc82b308de002c0c48b6712e601fc00085ed00fa079459a828a80ff0ee415a83c3092e1e346208b8313762ca203bc55b00220f92016c11f0cf100ae25480070a4a01dc5d7802d00fe085c0158d7b0aca03ec299853501720734145402d80ee12a468481e5005a079a03bc4a90a4230c470c85650a6211c458f8bd10d9500360068ab51b862c846df4073826211ec23c89e880ab0f0c4088d3480a71c4c0cc86d280830f7c61283e4807b024c2b0817f07c100660298041007a002c003805518760f7c317833b004e032c01983df1a6a143c039888d13e223bc00c822f141901ce24b86f280a711dc55a84710a622d1c020800b000e1f6461d83de80832c7c238853108ee11c429b8704807b214c588402f8a3a01dc2c0400b805e0ad401e800b000e230c292400b807a002c2a9807b0aae2f02005c06d005e00f400582b50576014c159800700822f8466883f7022a2bb405f8893053a2e3c00780990a4235ec292846d09fe172403f809504ae06ac0f18e4b019a19e45fe86d28083029c140827d000e017c01e80a90a4a01fc5e0802f057600f40058007056a02d402f80a704fa0a0405480b70a4a01fc50d80531a3a01cc2398095172202743718bfd008102de292807f050209f41dc8b5b178220bc5e48d1d01b502a60328b890152147a053c02f000e0ad42c28077014d02d6290852509fe2c52005c2b3056a14dc29d856300160e8c14a83b308e62d9c06088ab163e0324013403d805e0aec0368007095612a4234830100d602dc05a85330a760e7c1d9805f13662e9c0d48c0f14f217945a48a771c0a052c01e88090d6902d603680bd005e0ad468b84ab09520aec0298469060201ac00389b3016902f6017846909560ad4159806d017e334405e8b8e817f0ad41598be11542162c04c8d23022902de0178469095612a4180806b056a0aec02982b300da001c1db8a871366345c05a402f80da001c05b8bb5073e2ea472f8cdb15da0e2401784a907ca1c0c61280f702e202fc1a28ac3154a15ec58440bf8716279a017c06d016e2ea41cf8e5f19b62bb45da8007161e371423b83e50a621f740178d1c816f02fc13e80b7018a147423b84fd1ba211c429b807f08ae0efc5e08a2c818b14942548cf900f502fe05f800713460a2a05fc0b70a6215ec68880e0817b15f407040b79cd6380c03d40b5806602d2036c00708a624f427b806d1c0602dc23a8b0b1526341c2da40b780da379c49e82bb056a033c54e800f02f62e346d28c6b0afa21a2036cde709ee24f4229800700da11d40b78a93153a16d406980ce80db001c6f3893d17ca0cd40368d4503dd017e02f806304fe13fc5fa40af82121e32051c7470129023655a896b0751021e10a8c2b08e902165fc879280fb114c0c48a9d050237dc58685e10afe15ec01d80fd1b3a010a026c36f0afe02da01ac0ed096d00ce0828035035a00040198e1f1c32069c0bc84cf018900d60d68001028600ce026810504ba06b40198689006a02fc25c4035820a0974344803502c206b405e807a806b01f40d680350e7200cc02684b90dd6121c04985610e4e150c0bb407d809a1cfa01ac105006a09cc0198487009a01f43a1873d0e7e0a4406e407d810a01f401a804d00020c545608aeb072e200a03ec04d0e7e1ce403e804d040e1d0c01a82730066121c2bb4085820a0974057868880fb01341be8bdc806b0514145804d0e7e041412e8689029e024c1ee873907860df421b861714aa06b40708743183e0412019c105006a06fc0db823d13fa392c0d6896b006a06fc0db8105048200cc4b2403580fa00d45e8407d820a0974344800100fa021402d805902ba30ca042c49b035a21445ab8e4a80fb013439f810504ba1a24057849b10a206b40708281002209fc39c837d13d601fc5708dfd08150136000804d035a0384140810504ba1a24043818f010a02fc05780690aa6162c0518137004201fc03e80390a4604a420587c319363342042c087035a12dc046404d811a041412e8689010e06b425b80bf01d61cec02684e70c8e189c073404d810e0234082825d0d1202bc0d684b7017e1cec1518ae7009a1cf415580850e6901366048a990a3a0132046c1ad000239a404381ad031e392a043c10504ba1a2404384a90289021e05781ad010e02fc0464087820a097c0d68001010e1d84070827f035237d43ad819513a9021e082825f015e001c39c80870e662c3c3918afd06ee13a408385f701de0cc415183ec810f001c39c810504be06b40e78723010e2fec39e414787ba) (ReplayFast.packedGroup 6 0x4421d801319da1f744c580191be203ac39c8caf0e7d006600685530126004421d801319da006400d4013802609fc0704013802600ac2a9800d00370a244db40198116016c0b24013806600b4008808101262d2c6f880fb01e20af4000818f00d2046a008c289191d00360068011003212b400984af01260f0c08f84870e72006c3448df10e761cfc10987268037047c34480930786154c6f880eb0e3a006c31e877c803704643bb401980121d02009c5530126058c21d89411c8100460998011001a000468485ed03ca00442f08df702c22d8c5bd8b3501ea02745d6886a802330ec6fa828f001a04cc0c18161000237d400880130032079447f816d00c60e5470a82d30b8d0066009802509ca0e3c16780a480230004027400d8012003400880191bea1264070827d044a063c06b805313610066008800d096d00460458011161a057408e4011954633bc13f8b7317ca2554006c011001a0a24551400d801a004404585530bc2140c280899308a6021c049828918760f843f9801b134620ac01e839f154211d409b8be30156033433c4011801a01b41c784530012170c25c8b7b08e2007c26080110bc2009a008c073026900360ad8163161a001c00882890b06161c03c810d0972003200ac51d0091003e1b4803a8013002404d8019005200040078455002a11b403f86291535005600a807e801f006404d800900f6003c03f806b153603cc0c4808f076a35ba00ac06b184a014415a812e8013000404d8453001201ac605803080130024014800f013e026c004845300da00640c4855b09723712004c0190626026c03684530ab6002400a8dc50746008a00ac0190136114c514830f001e0054367809b0052003c2c48df70afe105c25e8b0c802b00a400c809b001e114c00a818b0ab600d2004c09b0032003c01485891bee140c004857f0516268c12d843b00f90026007809b0032114c29e8239001228a4187855b1c82305c01ac055006302cc04d4019801e026c0148095000200642298a29053e1f0c0b885891739006604d8019000e00d200cc09b00620064005803582761e82018c02901360254435800f08a628a45ce80010f850066007853f092e00643c680010bf2186401884eb0b02101c01a8793079e236c2cb8776806b125c1e487b11602152c38440318f1a125c29f8031160214ac2a580351a9e1c2201ac0850ed100c629f8a510792021200cc0190002026c25580b500ed006604d8095001e00a401a8031000200642358014806300a404d809510d62ad45ce8497001e1e34000853f0e721a1c39f8101006100d6014809b012a21ac55a8b9d092e003c29f800b0f1a000409d87390d0e1cfc018c5f9043100564b5809f011a35ba007c099005214cc00780350062026c04a8531145200fc00a80070ab62ecc25c828b031215ec54e8df6807f0f640aa83ba8063005404d800f007e06ec4fb8030807f026c01a800f000e15142988029007e2e74057849702762c0201fc09b006a02540148a931b5a05bc420827f014d00c6145857d0062110a00ac00f02c2155c0ad80c702c6026c01a80950082062c01f8015037627dc01880750d11005604d8035012a010400781610aae056c0b185450a620b3c00a828900de02540c5803f018e001c238809103b20f0c21f843b0b0e13ac08f873f094a1fe434a4015813600d404a80410316062400781610aae056c0638029015a044c6e380148083003c0b080e8806b026c00785570a8a14c429980290082056c0b181610512044c0638035056a0ac415c84c3015a00fc0188dc7002a01f40748189033a077a03ec16302b634043e7816b088100d606380070ab6125c238847504b60d1459b843f006a0eec0ec83cb015a20fc03a8d3f0d2d0106007828b04fe0a042be8bcc801f14c404d80290ab6026403e827f050215ec0898b991bee2a4c0f7809500d602ec020800f1a6a21b419c8289119501f604d809900da00a414580b7012a21ac6fb85e1092e0f4c03e40b78516026c04c806d0a6202dc23a8a2904b60c3c65a40b78ab6026c04c82b51a6a02ce03680b1892e01f2054c49702e5029e0868586814b171c53a82d88137000404bc0d10e7501de0c88bc080771f0c19140298ab60044014809b083600ec03b809709ee15e40268b891612278c57b82a4812f00a40088c7f01a21b1c01d8ceb005231fc06880110e9a026c2a4855f0caa18744ab803a80ef01dc01d84970052029427b8787012d0296014803b092e004404d840718fe03442a487950e9a157c32a861d040a10ca03bc03b12be0262024c583154a374201dc029024a026c20d841900520044053810300ee004c02480a50f1200ec6e88065161a31fc2c180d10a6614c426781ed034a1e5473c8d14807700ec0ae828b137e15f42f381170b6203f2053c09b00ee029c052c13b005239e42a480a50abd029e20c841b062a029c0ae8dd1161a233a053c28b04fe15fc56d40a58052193429f87cd0bf1026e60780290132026c2c2837f05022304081818f009229b46e88c6f021e061401d815d07fe366c07e409b8132029c2c3855b005214c42998b970206026c008801316d202a463580a48153012409540a7813214c42bd84cf013214cc5cb8b7f0205029616283df09620e3c16c409b96462dfc6f9409994fe125c04bc13b1a2901de0c2802980ee))) (q (ReplayFast.packedGroup 5 0x460028726801f001439f820f0e4d00360058cf3001612bc5e040058016024c1ed8132800700cc36540018002002c2a980030126338c1ed811c8007002c2a9800303d2017c002805d00c2254a002c00b0aa6001400f800d000607a402f802b009213dc007801101aa0a046e88247067a012c71382c28023002c2a98ce3023900361c18014800b002c2a985650006002c2a98a1b19c60044015800d012607a43ef80050a3a047401082bd01f20072008c00b00560af4006855319c601a400181e911a2159401786f70a4600e414585e70afe05246cd8a9f0085000e00585530ace002c2a98565001600ac257818f00d2009401485530022008c01386f7002607a401882bd07c2032c01a806712b61f7c09b8303005a04dc6cd8121002e1fb402380370b36176c0018241101a0b9c46f403583d2002c0118029006900e60c7811a8063002c01485530022008c013802b006100d609e8126804b00a400580110046009c2a9802b004a00c61cf802d8c82100a012c00b0aa61594005802b03d2154c0088023004e0f84676818f00d213fc014858b00ca0af437b80130a3a0094088819301c21fe40268d9b15be1012012c0690072048401283fc8053002c0088023004e050420d8400804f154c3e181228047002c011838b0aa6015c0a940238026004400585530b1600ac0f485230a4a13fc2578069031e015c02c80231326012c1458121009a19041ff40238a46002c2a9805700b2149404985c5005612bc0c7806909fe004c00881e916360d64011864107fe00962bf8070804701641cf8d9b02420f8401c8798803f30ec00540138022002c2a988928023002c2a984f70fce07f40088df30ffe133411080128023002c2a981fd0a6e390c0058df5095e00ac0c7855316c20bfc10f801109ee07a45f287df06e604dc37785fd0db5004e44d8be2802329346f9853108b60d1a001c00304d1002e3a080038002000a004c37b0e31001e53983dd026500161b680a08007025c03d8003000e00141e18d3901e60022002c07b012e000c2558133000a2c3c004c00b000e12ac5d8400580f6025c0018497000a004c39e40058012323426e8b008007000c054813b0007025c229801f000a0254004813302c20a2c0018b7f0089001600f807b012e114c008855b004601ac00282b50312226400485591c8d008e0048743092e302c072873e803f125c39f801f0a961ce41e78d3e803f1cfc24b807b012e14fc05883c3079e34e4079876300120de427081670edd000e5498002803713c473640138956004a00cc0330de1004e2298473031214840e58cf88023062c051400d81260f0c2a9800d029e) (q (ReplayFast.packedGroup 3 0x1c9c39f80070a860022006c00b028e0034257848a800f00040028727054e1c62000c0050e4e002c00785430022154c00987dd002a002c003873900020df400c40158a86002c04980070e7200041e18015080e10cc30e80830e7d00560058c3b090e154c000858109d6036400c40138016024c0038c3b090e1ce42a98001078605dc3aa40118016003c00880130a861d0c39f80890d95004e00780130e86002c2a1800f0e76209c39f870d09c6006a009c00b002300ac39d400f8016024c002845f001e000400882ab0266004c00684af19e603e457280fb0a4a1484145838304522be46c9831308ca2312009c0e30d95) (ReplayFast.packedGroup 0 0x2c00080050266051c39c8003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22752 : (runProg 6 (evenMask 217) (s22752,get4 s22752 0) p22752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h46 h64 h88 h94 h96 h100 h107 h115
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u3 := (R (R (R (R Z4277 u26 26) u43 43) u90 90) u107 107)
  have u67 := (R (R (R (R Z4278 u26 26) u43 43) u90 90) u107 107)
  have u5 := (R (R (R (R Z4279 u26 26) u43 43) u90 90) u107 107)
  have u69 := (R (R (R (R Z4280 u26 26) u43 43) u90 90) u107 107)
  have u14 := (R (R (R (R (R Z4943 u26 26) u43 43) u78 78) u90 90) u107 107)
  have u22 := (R (R (R (R (R Z5199 u26 26) u43 43) u86 86) u90 90) u107 107)
  have u29 := (R (R (R (R (R Z5331 u26 26) u43 43) u90 90) u93 93) u107 107)
  have u36 := (R (R (R (R (R Z5354 u26 26) u43 43) u90 90) u100 100) u107 107)
  have u51 := (R (R (R (R (R Z5385 u26 26) u43 43) u90 90) u107 107) u115 115)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s22752 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6734,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1089 22),(R Z7707 u88 88),(R u22 Z1089 22),(R u22 Z1089 22)⟩,(R (R Z2345 u110 110) u125 125),Z3707⟩,⟨⟨(R u71 Z369 71),Z6869,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u96 Z1589 96),(R u51 Z2634 51),Z4765⟩,⟨⟨(R Z596 u92 92),Z7060,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1879,Z2865,Z5188⟩,⟨⟨Z864,Z7293,Z864,Z864⟩,Z2058,(R (R Z3258 u125 125) u128 128),Z5732⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6778,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),Z7791,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2450 u107 107),Z3775⟩,⟨⟨(R u14 Z447 14),Z6892,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u65 Z1704 65),(R u36 Z2680 36),Z4853⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z7088,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,(R Z1922 u69 69),(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R Z5370 u26 26) u90 90)⟩,⟨⟨Z948,Z7408,Z948,Z948⟩,(R u121 Z2117 121),Z3385,Z5785⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z6802,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u28 Z1349 28),Z7842,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2501 u110 110) u128 128),Z3828⟩,⟨⟨(R Z540 u67 67),Z6918,(R Z540 u67 67),(R Z540 u67 67)⟩,(R Z1761 u100 100),(R Z2740 u61 61),Z4892⟩,⟨⟨(R u71 Z740 71),Z7154,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1974 u110 110) u118 118),(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z5388 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨Z980,Z7539,Z980,Z980⟩,(R (R Z2188 u110 110) u122 122),Z3501,(R (R Z5814 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6838 u88 88),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 Z1404 28),Z2570,Z3876⟩,⟨⟨(R u28 Z560 28),Z6976,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u36 Z1825 36),(R u62 Z2786 62),Z5145⟩,⟨⟨(R u96 Z803 96),(R Z7227 u88 88),(R u96 Z803 96),(R u96 Z803 96)⟩,(R u71 Z2012 71),Z3105,(R (R Z5417 u26 26) u90 90)⟩,⟨⟨(R (R Z1018 u88 88) u92 92),Z7601,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,(R (R Z2290 u100 100) u107 107),Z3591,Z6029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6744,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z7726 u88 88),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,Z2404,Z3713⟩,⟨⟨(R u1 Z398 1),Z6877,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u96 (R u94 Z1635 94) 96),(R u51 Z2667 51),(R (R (R (R Z4790 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u29 (R u14 Z609 14) 29),Z7068,(R u29 (R u14 Z609 14) 29),(R u29 (R u14 Z609 14) 29)⟩,(R Z1897 u5 5),(R Z2874 u115 115),(R (R Z5316 u26 26) u90 90)⟩,⟨⟨Z894,Z7302,Z894,Z894⟩,Z2071,(R Z3263 u125 125),Z5740⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6785,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),Z7808,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2454,Z3782⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z6896,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u36 Z1724 36),Z2703,Z4864⟩,⟨⟨(R u7 Z710 7),(R Z7107 u88 88),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1928,(R u57 Z2939 57),(R (R Z5374 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u115 115),Z7489,(R (R Z968 u67 67) u115 115),(R (R Z968 u67 67) u115 115)⟩,(R Z2131 u107 107),Z3422,(R (R Z5794 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z6810,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1381,Z7849,Z1381,Z1381⟩,(R (R Z2506 u110 110) u128 128),Z3854⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6927,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1765,Z2758,(R (R Z5078 u26 26) u90 90)⟩,⟨⟨(R u71 Z748 71),Z7165,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1981 7),(R u57 (R u51 Z3020 51) 57),(R (R Z5394 u26 26) u90 90)⟩,⟨⟨(R u28 Z984 28),Z7550,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u36 Z2256 36),Z3531,Z5842⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6852,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R u28 Z1419 28) u32 32),Z2589,Z3880⟩,⟨⟨(R u28 Z565 28),(R Z6990 u88 88),(R u28 Z565 28),(R u28 Z565 28)⟩,(R u36 Z1829 36),(R u62 (R u22 Z2792 22) 62),Z5156⟩,⟨⟨(R u1 Z814 1),Z7261,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2019 71),(R (R (R Z3123 u92 92) u122 122) u128 128),Z5470⟩,⟨⟨Z1023,Z7613,Z1023,Z1023⟩,Z2295,Z3609,Z6715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6753 u88 88),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R Z7731 u88 88),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2430,Z3739⟩,⟨⟨(R u65 Z422 65),Z6882,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1689 65),(R u51 Z2671 51),(R (R Z4797 u26 26) u90 90)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z7074,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1902,Z2885,(R (R Z5324 u26 26) u90 90)⟩,⟨⟨(R Z913 u86 86),Z7365,(R Z913 u86 86),(R Z913 u86 86)⟩,(R Z2078 u100 100),Z3326,(R (R Z5753 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6790,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,Z7814,Z1235,Z1235⟩,Z2472,Z3789⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z6900,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,Z1744,(R (R Z2713 u100 100) u115 115),(R (R Z4872 u43 43) u107 107)⟩,⟨⟨(R u7 Z719 7),Z7117,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1948 u46 46),(R u121 Z2955 121),(R (R Z5379 u26 26) u90 90)⟩,⟨⟨(R u28 Z972 28),Z7499,(R u28 Z972 28),(R u28 Z972 28)⟩,(R Z2162 u46 46),Z3456,(R (R Z5801 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z6816,(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,Z1387,(R u57 (R u51 Z2518 51) 57),Z3861⟩,⟨⟨Z551,Z6938,Z551,Z551⟩,(R (R (R (R Z1816 u67 67) u100 100) u107 107) u115 115),(R (R Z2769 u118 118) u125 125),(R (R Z5085 u26 26) u90 90)⟩,⟨⟨(R u14 Z762 14),Z7185,(R u14 Z762 14),(R u14 Z762 14)⟩,(R u7 Z1990 7),(R u57 (R u51 Z3033 51) 57),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨(R u28 Z988 28),Z7562,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u36 Z2260 36),Z3548,Z5859⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6859,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R Z2607 u118 118) u122 122),Z3884⟩,⟨⟨Z579,Z7036,Z579,Z579⟩,(R u36 Z1833 36),(R u51 Z2830 51),(R (R Z5162 u43 43) u107 107)⟩,⟨⟨(R u65 Z845 65),Z7266,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2024,(R (R Z3232 u61 61) u64 64),Z5495⟩,⟨⟨(R (R Z1072 u69 69) u86 86),Z7628,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,(R (R Z2319 u46 46) u61 61),Z3658,(R Z6720 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),Z7772,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2441,Z3759⟩,⟨⟨(R u65 Z430 65),Z6887,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1698 65),(R u51 Z2675 51),Z4811⟩,⟨⟨(R u14 Z653 14),Z7079,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1914,(R Z2900 u64 64),(R (R (R (R Z5364 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u51 Z926 51),Z7396,(R u51 Z926 51),(R u51 Z926 51)⟩,(R Z2082 u100 100),Z3353,(R (R Z5758 u43 43) u107 107)⟩⟩,⟨⟨⟨Z178,(R Z6795 u88 88),Z178,Z178⟩,⟨(R (R Z1282 u90 90) u93 93),Z7827,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2485,Z3806⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z6909,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,Z1757,(R (R Z2717 u100 100) u115 115),Z4883⟩,⟨⟨(R u7 Z725 7),(R Z7124 u88 88),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1957,(R u121 Z2962 121),(R (R (R (R Z5383 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨Z976,(R Z7514 u88 88),Z976,Z976⟩,Z2177,Z3472,(R (R Z5806 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6834 u88 88),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1391 u92 92),(R u121 Z2550 121),Z3868⟩,⟨⟨Z555,Z6951,Z555,Z555⟩,(R u36 Z1821 36),(R u62 Z2777 62),Z5138⟩,⟨⟨Z791,(R Z7204 u88 88),Z791,Z791⟩,(R u7 Z1996 7),(R (R Z3069 u107 107) u115 115),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨Z1000,(R Z7581 u88 88),Z1000,Z1000⟩,Z2281,Z3583,Z5869⟩⟩,⟨⟨⟨(R u71 Z362 71),Z6865,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u96 Z1584 96),(R u51 Z2619 51),(R (R Z4759 u43 43) u107 107)⟩,⟨⟨Z587,Z7049,Z587,Z587⟩,(R u36 Z1837 36),Z2854,Z5174⟩,⟨⟨(R u65 Z853 65),Z7277,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u36 Z2042 36),Z3254,(R (R Z5718 u43 43) u107 107)⟩,⟨⟨(R u22 Z1079 22),(R Z7641 u88 88),(R u22 Z1079 22),(R u22 Z1079 22)⟩,Z2336,Z3672,Z6730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6736,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u22 Z1092 22),(R Z7713 u88 88),(R u22 Z1092 22),(R u22 Z1092 22)⟩,(R (R Z2346 u110 110) u125 125),Z3708⟩,⟨⟨(R Z386 u88 88),Z6874,(R Z386 u88 88),(R Z386 u88 88)⟩,Z1597,(R u51 Z2635 51),(R (R Z4784 u26 26) u90 90)⟩,⟨⟨(R Z597 u92 92),Z7061,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1893 u5 5),Z2866,Z5189⟩,⟨⟨(R u22 Z871 22),Z7294,(R u22 Z871 22),(R u22 Z871 22)⟩,Z2059,(R (R Z3259 u125 125) u128 128),Z5736⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6779,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1171 71),Z7798,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2451,Z3776⟩,⟨⟨(R u14 Z453 14),Z6893,(R u14 Z453 14),(R u14 Z453 14)⟩,Z1712,(R u36 Z2682 36),Z4856⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z7090,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,(R Z1923 u69 69),(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R Z5371 u26 26) u90 90)⟩,⟨⟨(R Z964 u67 67),(R Z7412 u88 88),(R Z964 u67 67),(R Z964 u67 67)⟩,(R u121 Z2119 121),Z3386,Z5787⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z6803,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z1358,Z7844,Z1358,Z1358⟩,(R (R Z2503 u110 110) u128 128),Z3829⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z6919,(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,(R Z1762 u100 100),(R Z2741 u61 61),Z4893⟩,⟨⟨(R u71 Z742 71),Z7156,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1975 u110 110) u118 118),(R u62 (R u57 Z2971 57) 62),(R (R (R (R Z5389 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u28 Z981 28),Z7541,(R u28 Z981 28),(R u28 Z981 28)⟩,Z2242,Z3503,(R (R Z5815 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6848,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u28 Z1414 28),Z2581,Z3877⟩,⟨⟨(R u28 Z562 28),Z6978,(R u28 Z562 28),(R u28 Z562 28)⟩,(R u36 Z1826 36),(R u62 (R u22 Z2787 22) 62),Z5146⟩,⟨⟨(R u96 Z804 96),(R Z7244 u88 88),(R u96 Z804 96),(R u96 Z804 96)⟩,(R u71 Z2013 71),(R (R Z3118 u122 122) u128 128),Z5457⟩,⟨⟨(R Z1019 u88 88),Z7603,(R Z1019 u88 88),(R Z1019 u88 88)⟩,(R (R Z2292 u100 100) u107 107),Z3594,(R Z6357 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6749,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z7727 u88 88),Z1129,Z1129⟩,Z2405,Z3733⟩,⟨⟨(R u65 Z415 65),Z6878,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R u51 Z2668 51),(R (R Z4791 u26 26) u90 90)⟩,⟨⟨(R u29 Z615 29),Z7069,(R u29 Z615 29),(R u29 Z615 29)⟩,Z1898,(R Z2876 u115 115),(R (R Z5317 u26 26) u90 90)⟩,⟨⟨Z906,Z7303,Z906,Z906⟩,Z2072,Z3318,Z5741⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6786,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1177 u88 88),Z7810,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2459,Z3784⟩,⟨⟨(R Z488 u78 78),Z6897,(R Z488 u78 78),(R Z488 u78 78)⟩,(R u36 Z1726 36),Z2705,(R (R Z4868 u43 43) u107 107)⟩,⟨⟨(R u7 Z713 7),Z7110,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1931,(R u57 Z2940 57),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨(R (R Z969 u67 67) u115 115),(R Z7490 u88 88),(R (R Z969 u67 67) u115 115),(R (R Z969 u67 67) u115 115)⟩,Z2136,Z3425,(R (R Z5796 u43 43) u107 107)⟩⟩,⟨⟨⟨Z286,Z6811,Z286,Z286⟩,⟨Z1384,Z7852,Z1384,Z1384⟩,Z2507,Z3858⟩,⟨⟨Z546,Z6928,Z546,Z546⟩,(R (R (R Z1813 u67 67) u100 100) u107 107),Z2761,(R (R (R (R Z5079 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u71 Z749 71),Z7168,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1984 7),(R u57 Z3022 57),(R (R Z5395 u26 26) u90 90)⟩,⟨⟨(R u28 Z985 28),Z7558,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u36 Z2257 36),Z3534,Z5850⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6856,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u29 Z1461 29),Z2590,Z3881⟩,⟨⟨(R u28 Z566 28),Z7028,(R u28 Z566 28),(R u28 Z566 28)⟩,(R u36 Z1830 36),Z2825,(R (R Z5157 u43 43) u107 107)⟩,⟨⟨(R u1 Z823 1),Z7262,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2021 71),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z5474 u43 43) u107 107)⟩,⟨⟨(R u29 (R u22 Z1032 22) 29),Z7625,(R u29 (R u22 Z1032 22) 29),(R u29 (R u22 Z1032 22) 29)⟩,Z2310,Z3611,Z6716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R Z7732 u88 88),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2431,Z3754⟩,⟨⟨(R u65 Z424 65),Z6884,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1692 65),(R u51 (R u36 Z2672 36) 51),(R (R Z4798 u26 26) u90 90)⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z7075,(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,Z1903,Z2888,(R (R Z5325 u26 26) u90 90)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z7367,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R Z2079 u100 100),Z3335,(R (R Z5754 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6792,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z7823,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,(R (R Z2475 u46 46) u64 64),Z3801⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z6903,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,Z1746,(R Z2714 u115 115),(R (R Z4873 u43 43) u107 107)⟩,⟨⟨(R u7 Z720 7),(R Z7120 u88 88),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1950 u46 46),(R u121 Z2956 121),(R (R Z5380 u26 26) u90 90)⟩,⟨⟨Z973,Z7504,Z973,Z973⟩,Z2164,Z3458,(R (R Z5803 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R Z6818 u88 88),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R Z1388 u92 92),(R u121 Z2538 121),Z3862⟩,⟨⟨(R u28 Z552 28),Z6939,(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R Z2770 u118 118) u125 125),(R (R Z5086 u26 26) u90 90)⟩,⟨⟨(R u14 Z771 14),Z7198,(R u14 Z771 14),(R u14 Z771 14)⟩,(R u7 Z1992 7),(R u121 Z3045 121),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨Z989,Z7565,Z989,Z989⟩,Z2261,Z3550,Z5860⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6860,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1553,(R (R Z2608 u118 118) u122 122),Z3885⟩,⟨⟨Z581,Z7038,Z581,Z581⟩,(R u36 Z1834 36),Z2833,(R (R Z5163 u43 43) u107 107)⟩,⟨⟨(R u65 Z847 65),Z7267,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2030,(R (R Z3233 u61 61) u64 64),Z5711⟩,⟨⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z7630,(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,(R (R Z2320 u46 46) u61 61),Z3663,Z6723⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1148 7),Z7777,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2443,Z3760⟩,⟨⟨(R u65 Z431 65),Z6888,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1700 65),(R u51 (R u36 Z2676 36) 51),Z4849⟩,⟨⟨(R u14 Z654 14),Z7083,(R u14 Z654 14),(R u14 Z654 14)⟩,(R Z1919 u69 69),(R Z2904 u64 64),(R (R Z5366 u26 26) u90 90)⟩,⟨⟨(R Z938 u3 3),Z7398,(R Z938 u3 3),(R Z938 u3 3)⟩,Z2083,Z3355,(R (R Z5759 u43 43) u107 107)⟩⟩,⟨⟨⟨Z184,Z6798,Z184,Z184⟩,⟨Z1341,Z7828,Z1341,Z1341⟩,Z2487,Z3823⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z6911,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,Z1758,(R Z2718 u100 100),Z4886⟩,⟨⟨(R u71 Z733 71),Z7146,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1963,(R u121 Z2963 121),(R (R (R (R Z5384 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨Z977,(R Z7518 u88 88),Z977,Z977⟩,(R (R Z2183 u110 110) u122 122),Z3473,(R (R Z5811 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6835 u88 88),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1392 u92 92),(R u121 Z2551 121),Z3873⟩,⟨⟨(R u28 Z556 28),Z6955,(R u28 Z556 28),(R u28 Z556 28)⟩,(R u36 Z1822 36),(R u62 Z2780 62),(R (R Z5139 u43 43) u107 107)⟩,⟨⟨(R u96 Z794 96),Z7211,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u7 Z1997 7),Z3071,(R (R Z5413 u26 26) u90 90)⟩,⟨⟨Z1006,(R Z7584 u88 88),Z1006,Z1006⟩,Z2284,Z3585,Z5870⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6866,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u96 Z1585 96),(R u51 Z2620 51),Z4760⟩,⟨⟨Z590,Z7050,Z590,Z590⟩,(R u36 Z1838 36),Z2855,Z5180⟩,⟨⟨(R u65 Z854 65),Z7278,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2044,Z3255,(R (R Z5719 u43 43) u107 107)⟩,⟨⟨(R u22 Z1080 22),Z7682,(R u22 Z1080 22),(R u22 Z1080 22)⟩,Z2339,Z3675,Z6731⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6737 u88 88),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z7717 u88 88),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,(R Z2347 u125 125),Z3710⟩,⟨⟨Z387,Z6875,Z387,Z387⟩,Z1598,(R u51 Z2637 51),(R (R Z4788 u26 26) u90 90)⟩,⟨⟨(R Z598 u92 92),Z7063,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1894 u5 5),(R Z2872 u115 115),Z5190⟩,⟨⟨(R u22 Z877 22),Z7299,(R u22 Z877 22),(R u22 Z877 22)⟩,Z2064,(R (R Z3260 u125 125) u128 128),Z5737⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6780,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1172 71),Z7799,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2452 u107 107),Z3778⟩,⟨⟨Z470,Z6894,Z470,Z470⟩,Z1720,(R u36 Z2683 36),(R (R Z4859 u43 43) u107 107)⟩,⟨⟨Z705,Z7091,Z705,Z705⟩,Z1924,(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R Z5372 u26 26) u90 90)⟩,⟨⟨(R (R Z966 u67 67) u115 115),Z7480,(R (R Z966 u67 67) u115 115),(R (R Z966 u67 67) u115 115)⟩,(R u121 Z2126 121),Z3388,(R (R Z5790 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z6804,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1378,Z7846,Z1378,Z1378⟩,(R (R Z2504 u110 110) u128 128),Z3830⟩,⟨⟨(R (R Z543 u67 67) u107 107),Z6924,(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,Z1763,(R Z2743 u61 61),(R (R Z5073 u26 26) u90 90)⟩,⟨⟨(R u71 Z745 71),Z7158,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1976 u110 110) u118 118),Z3018,(R (R Z5390 u26 26) u90 90)⟩,⟨⟨Z982,Z7547,Z982,Z982⟩,(R u36 Z2253 36),Z3505,(R (R Z5816 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6849,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R u28 (R Z1415 u26 26) 28) u32 32),Z2582,Z3878⟩,⟨⟨(R u28 Z563 28),Z6980,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u36 Z1827 36),(R u62 Z2789 62),(R (R Z5148 u43 43) u107 107)⟩,⟨⟨(R Z806 u78 78),(R Z7246 u88 88),(R Z806 u78 78),(R Z806 u78 78)⟩,(R u71 Z2016 71),(R (R (R Z3119 u92 92) u122 122) u128 128),Z5461⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z7605,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,(R (R Z2293 u100 100) u107 107),Z3596,Z6681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),(R Z7728 u88 88),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2426 u43 43),Z3735⟩,⟨⟨(R u65 Z418 65),Z6879,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u1 Z1666 1),(R u51 (R u36 Z2669 36) 51),(R (R Z4793 u26 26) u90 90)⟩,⟨⟨Z638,Z7070,Z638,Z638⟩,Z1899,(R Z2877 u115 115),(R (R (R (R Z5318 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z7317,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,Z2076,Z3319,Z5747⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6788,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1195 22),Z7812,(R u22 Z1195 22),(R u22 Z1195 22)⟩,Z2461,Z3786⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z6898,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,Z1729,Z2707,(R (R Z4869 u43 43) u107 107)⟩,⟨⟨(R u7 Z714 7),Z7113,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1937,(R u57 Z2945 57),(R (R Z5376 u26 26) u90 90)⟩,⟨⟨Z970,Z7493,Z970,Z970⟩,(R Z2157 u46 46),Z3427,(R (R Z5799 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z6813,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,Z1385,(R u57 (R u51 Z2509 51) 57),Z3859⟩,⟨⟨Z548,Z6932,Z548,Z548⟩,(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R Z2766 u118 118) u125 125),(R (R Z5081 u26 26) u90 90)⟩,⟨⟨(R u71 Z751 71),Z7172,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1986 7),(R u57 (R u51 Z3029 51) 57),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨Z986,Z7559,Z986,Z986⟩,Z2258,Z3545,Z5857⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6857,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R u29 Z1469 29) u30 30) u61 61),Z2596,Z3882⟩,⟨⟨Z573,Z7031,Z573,Z573⟩,(R u36 Z1831 36),(R u51 Z2826 51),(R (R Z5158 u43 43) u107 107)⟩,⟨⟨(R u65 Z840 65),Z7263,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2022 71),Z3211,(R (R Z5477 u43 43) u107 107)⟩,⟨⟨Z1062,Z7626,Z1062,Z1062⟩,(R (R Z2316 u46 46) u61 61),Z3613,Z6717⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6757,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1141 7),Z7769,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2435,Z3756⟩,⟨⟨(R u65 Z427 65),Z6885,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1694 65),(R u51 Z2673 51),Z4802⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),Z7077,(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,Z1905,Z2897,(R (R Z5326 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z7389,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,Z2080,Z3337,(R (R Z5755 u43 43) u107 107)⟩⟩,⟨⟨⟨Z141,Z6793,Z141,Z141⟩,⟨(R u121 Z1276 121),Z7825,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2477 u46 46) u64 64),Z3803⟩,⟨⟨(R Z514 u3 3),Z6905,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1755,(R (R Z2715 u100 100) u115 115),(R (R Z4874 u43 43) u107 107)⟩,⟨⟨(R u7 Z722 7),(R Z7121 u88 88),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1951,(R u121 Z2957 121),(R (R Z5381 u26 26) u90 90)⟩,⟨⟨Z974,Z7508,Z974,Z974⟩,Z2166,Z3469,(R (R Z5804 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z6831 u88 88),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1389 u92 92),(R u121 Z2541 121),Z3863⟩,⟨⟨Z553,Z6941,Z553,Z553⟩,(R u36 Z1819 36),(R Z2771 u125 125),(R (R Z5087 u26 26) u90 90)⟩,⟨⟨(R Z783 u32 32),Z7199,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u7 Z1993 7),(R u121 Z3048 121),(R (R Z5405 u26 26) u90 90)⟩,⟨⟨(R u28 Z990 28),Z7576,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u36 Z2262 36),Z3581,Z5861⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6861,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u29 Z1566 29),(R (R Z2611 u118 118) u122 122),(R (R Z4752 u26 26) u90 90)⟩,⟨⟨Z583,Z7046,Z583,Z583⟩,(R u36 Z1835 36),(R u51 Z2836 51),(R (R Z5164 u43 43) u107 107)⟩,⟨⟨(R u65 Z849 65),Z7271,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2038,(R (R Z3234 u61 61) u64 64),Z5713⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u93 93),Z7632,(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,Z2332,Z3670,Z6725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1149 7),Z7778,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2448 u107 107),Z3762⟩,⟨⟨Z436,Z6889,Z436,Z436⟩,(R u65 Z1701 65),Z2677,(R (R Z4850 u43 43) u107 107)⟩,⟨⟨(R u14 Z657 14),(R Z7084 u88 88),(R u14 Z657 14),(R u14 Z657 14)⟩,(R Z1920 u69 69),Z2910,(R (R Z5367 u26 26) u90 90)⟩,⟨⟨Z944,Z7399,Z944,Z944⟩,(R u57 Z2089 57),Z3357,(R (R Z5760 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6799,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u28 Z1346 28),Z7829,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2489,Z3826⟩,⟨⟨Z522,Z6912,Z522,Z522⟩,(R Z1759 u100 100),Z2719,Z4890⟩,⟨⟨(R u71 Z736 71),Z7147,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1971 u110 110) u118 118),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R (R Z5386 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u28 Z978 28),(R Z7519 u88 88),(R u28 Z978 28),(R u28 Z978 28)⟩,(R (R Z2185 u110 110) u122 122),Z3498,(R (R Z5812 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6836 u88 88),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u28 Z1402 28),(R Z2556 u115 115),Z3874⟩,⟨⟨Z557,Z6957,Z557,Z557⟩,(R u36 Z1823 36),(R u62 (R u22 Z2781 22) 62),Z5142⟩,⟨⟨(R u96 Z801 96),Z7223,(R u96 Z801 96),(R u96 Z801 96)⟩,(R u71 Z2007 71),(R u28 Z3091 28),(R (R Z5415 u26 26) u90 90)⟩,⟨⟨Z1012,(R Z7585 u88 88),Z1012,Z1012⟩,Z2287,Z3586,Z5871⟩⟩,⟨⟨⟨(R u71 Z365 71),Z6867,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u96 Z1586 96),(R u51 Z2623 51),Z4762⟩,⟨⟨(R Z593 u92 92),Z7054,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u36 Z1844 36),Z2859,Z5181⟩,⟨⟨(R u65 Z856 65),Z7285,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u36 Z2047 36),Z3256,(R (R Z5722 u43 43) u107 107)⟩,⟨⟨(R u22 Z1082 22),(R Z7703 u88 88),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R (R Z2342 u110 110) u125 125),Z3677,Z6732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6743,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z7724 u88 88),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,Z2401,Z3712⟩,⟨⟨(R u1 Z389 1),Z6876,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1605 u93 93),Z2666,(R (R Z4789 u26 26) u90 90)⟩,⟨⟨Z599,Z7064,Z599,Z599⟩,(R Z1895 u5 5),(R Z2873 u115 115),Z5191⟩,⟨⟨(R u22 Z883 22),Z7300,(R u22 Z883 22),(R u22 Z883 22)⟩,Z2070,(R (R Z3261 u125 125) u128 128),Z5739⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6782 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1174 71),Z7801,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2453 u107 107),Z3780⟩,⟨⟨Z481,Z6895,Z481,Z481⟩,(R u36 Z1723 36),(R u36 Z2685 36),Z4861⟩,⟨⟨(R u7 Z707 7),Z7092,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1925,(R u57 Z2933 57),(R (R (R (R Z5373 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R (R Z967 u67 67) u115 115),Z7483,(R (R Z967 u67 67) u115 115),(R (R Z967 u67 67) u115 115)⟩,(R u121 Z2128 121),Z3390,(R (R Z5793 u43 43) u107 107)⟩⟩,⟨⟨⟨Z247,(R Z6807 u88 88),Z247,Z247⟩,⟨Z1379,Z7848,Z1379,Z1379⟩,(R Z2505 u128 128),Z3840⟩,⟨⟨(R (R Z544 u67 67) u107 107),Z6925,(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,(R Z1764 u100 100),Z2757,(R (R Z5077 u26 26) u90 90)⟩,⟨⟨(R u71 Z746 71),Z7164,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1977,(R u57 Z3019 57),(R (R Z5393 u26 26) u90 90)⟩,⟨⟨Z983,Z7549,Z983,Z983⟩,Z2254,Z3506,Z5840⟩⟩,⟨⟨⟨Z334,Z6851,Z334,Z334⟩,(R (R u28 (R Z1416 u26 26) 28) u32 32),Z2586,Z3879⟩,⟨⟨Z564,(R Z6988 u88 88),Z564,Z564⟩,(R u36 Z1828 36),(R u62 (R u22 Z2790 22) 62),Z5151⟩,⟨⟨Z811,(R Z7247 u88 88),Z811,Z811⟩,(R u71 Z2018 71),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z5464 u43 43) u107 107)⟩,⟨⟨(R (R Z1022 u88 88) u92 92),Z7607,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,(R Z2294 u100 100),Z3606,Z6713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6751,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R Z7730 u88 88),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2429,Z3738⟩,⟨⟨(R u65 Z421 65),Z6880,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u1 Z1672 1),(R u51 Z2670 51),(R (R Z4796 u26 26) u90 90)⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R Z7071 u88 88),(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,Z1900,Z2878,(R (R Z5321 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z7352 u88 88),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,(R Z2077 u100 100),Z3322,Z5750⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1207 u32 32),Z7813,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2463,Z3787⟩,⟨⟨(R Z490 u90 90),Z6899,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1743,Z2710,(R (R Z4870 u43 43) u107 107)⟩,⟨⟨(R u7 Z716 7),Z7114,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1945 u46 46),(R (R u57 Z2948 57) u61 61),(R (R Z5378 u26 26) u90 90)⟩,⟨⟨Z971,Z7497,Z971,Z971⟩,(R Z2159 u46 46),Z3428,(R (R Z5800 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z6814,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1386,(R u57 Z2512 57),Z3860⟩,⟨⟨(R u28 Z549 28),Z6933,(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R (R (R Z1815 u67 67) u100 100) u107 107) u115 115),(R (R Z2767 u118 118) u125 125),(R (R Z5082 u26 26) u90 90)⟩,⟨⟨Z758,Z7179,Z758,Z758⟩,(R u7 Z1987 7),(R u57 Z3031 57),(R (R Z5400 u26 26) u90 90)⟩,⟨⟨(R u28 Z987 28),Z7561,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u36 Z2259 36),Z3547,Z5858⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6858,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R u29 Z1470 29) u30 30) u61 61),Z2602,Z3883⟩,⟨⟨Z577,Z7032,Z577,Z577⟩,(R u36 Z1832 36),Z2827,(R (R Z5159 u43 43) u107 107)⟩,⟨⟨(R u65 Z843 65),Z7265,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2023 71),Z3231,Z5493⟩,⟨⟨(R (R (R Z1070 u69 69) u86 86) u93 93),Z7627,(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,(R (R Z2318 u46 46) u61 61),Z3620,Z6719⟩⟩⟩,⟨⟨⟨⟨Z35,Z6759,Z35,Z35⟩,⟨(R u7 Z1143 7),Z7771,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2437,Z3758⟩,⟨⟨(R u65 Z428 65),Z6886,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1695 65),(R u51 (R u36 Z2674 36) 51),Z4810⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z7078,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1911,(R Z2899 u64 64),(R (R Z5363 u26 26) u90 90)⟩,⟨⟨Z917,Z7392,Z917,Z917⟩,(R Z2081 u100 100),Z3351,(R (R Z5757 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z6794,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u121 Z1277 121),Z7826,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2480 u46 46) u64 64),Z3805⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z6906 u88 88),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,Z1756,(R (R Z2716 u100 100) u115 115),(R (R Z4875 u43 43) u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z7123 u88 88),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1954,(R u121 Z2961 121),(R (R (R (R Z5382 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u28 Z975 28),Z7510,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2171,Z3471,(R (R Z5805 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6832 u88 88),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1390 u92 92),(R u121 Z2542 121),Z3866⟩,⟨⟨(R u28 Z554 28),Z6942,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u36 Z1820 36),(R u62 Z2774 62),Z5100⟩,⟨⟨(R u96 Z790 96),Z7203,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u7 Z1995 7),(R u121 Z3057 121),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨Z999,(R Z7580 u88 88),Z999,Z999⟩,Z2280,Z3582,Z5862⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6864,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1578 u32 32),(R (R Z2612 u118 118) u122 122),Z4757⟩,⟨⟨Z585,Z7048,Z585,Z585⟩,(R u36 Z1836 36),Z2853,Z5170⟩,⟨⟨(R u65 Z851 65),Z7273,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u36 Z2041 36),(R (R Z3235 u61 61) u64 64),Z5714⟩,⟨⟨(R u22 Z1077 22),(R Z7639 u88 88),(R u22 Z1077 22),(R u22 Z1077 22)⟩,Z2334,Z3671,Z6726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1167 71),Z7789,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2449 u107 107),Z3763⟩,⟨⟨Z440,(R Z6890 u88 88),Z440,Z440⟩,(R u65 Z1703 65),(R u36 Z2678 36),Z4852⟩,⟨⟨(R u14 Z663 14),Z7087,(R u14 Z663 14),(R u14 Z663 14)⟩,(R Z1921 u69 69),(R (R Z2925 u118 118) u128 128),(R (R Z5369 u26 26) u90 90)⟩,⟨⟨Z945,(R Z7400 u88 88),Z945,Z945⟩,(R u121 Z2115 121),Z3382,Z5783⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z6801,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u28 Z1347 28),Z7832,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2498,Z3827⟩,⟨⟨Z525,Z6915,Z525,Z525⟩,(R Z1760 u100 100),Z2735,Z4891⟩,⟨⟨(R u71 Z739 71),Z7148,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1973 u118 118),(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z5387 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u28 Z979 28),(R Z7520 u88 88),(R u28 Z979 28),(R u28 Z979 28)⟩,(R (R Z2187 u110 110) u122 122),Z3500,(R (R Z5813 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6837 u88 88),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1403 28),Z2560,Z3875⟩,⟨⟨(R u28 Z558 28),Z6963,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u36 Z1824 36),(R u62 Z2783 62),Z5144⟩,⟨⟨Z802,Z7225,Z802,Z802⟩,(R u71 Z2010 71),(R Z3092 u64 64),(R (R Z5416 u26 26) u90 90)⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R Z7586 u88 88),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,(R (R Z2289 u100 100) u107 107),Z3589,Z5872⟩⟩,⟨⟨⟨(R u71 Z367 71),Z6868,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u96 Z1588 96),(R u51 Z2632 51),Z4764⟩,⟨⟨(R Z595 u92 92),Z7055,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1871,Z2860,Z5187⟩,⟨⟨Z859,Z7291,Z859,Z859⟩,Z2054,Z3257,(R (R Z5723 u43 43) u107 107)⟩,⟨⟨(R u22 Z1088 22),(R Z7705 u88 88),(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R (R Z2344 u110 110) u125 125),Z3696,Z6733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22752 ok22752)
