import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s36420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119856096296967) (lf 7453232285785140805654) (lf 57349)) (node (lf 1351717) (lf 112155286896668) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 116553870278714) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361574202983892762670) (lf 6494019600652427411464) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1138699) (lf 116557292929076) (lf 7305739400187512029210) (lf 1138699)) (node (lf 4228243499) (lf 100059450884140) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1144034160575987784) (lf 14295916739) (lf 14295916739)) (node (lf 140204310388927) (lf 6051225687487578062860) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1204243) (lf 116553870278663) (lf 7453313358275015016484) (lf 1204243)) (node (lf 1515577) (lf 954863182198259764) (lf 1515577) (lf 1515577)) (node (lf 122610245066907) (lf 1117015860944044118) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 5903633724897170210836) (lf 3162411) (lf 3162411))) (node (node (lf 32437539397651) (lf 1117015860944044043) (lf 7453313364872084783152) (lf 32437539397651)) (node (lf 55531042054213) (lf 1117018059967332404) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 7010429355525432049672) (lf 15772442787) (lf 15772442787)) (node (lf 3424597) (lf 7969759133148945661972) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 116557561364508) (lf 7305739397988488773654) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1144026463994478620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936861435992506508) (lf 123151745466426) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040730801) (lf 7231979435594699227144) (lf 16040730801) (lf 16040730801))) (node (node (lf 81000833945388945089052676) (lf 128652189450292) (lf 6493992592248802672672) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 128649974464556) (lf 1450033) (lf 1450033)) (node (lf 118761551708308) (lf 9150539935839179931724) (lf 118761551708308) (lf 118761551708308)) (node (lf 3318163) (lf 6493974566855176880140) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 136348770959432) (lf 6494019617145101828134) (lf 1220629)) (node (lf 1414164371814563866) (lf 128649974464564) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364451407) (lf 9150612001129799385178) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506485) (lf 6272586620770541846548) (lf 3506485) (lf 3506485))) (node (node (lf 1279039888305635340) (lf 1117021358502264843) (lf 8781532985775163473976) (lf 1279039888305635340)) (node (lf 8412670172895966150788) (lf 1144014369366425654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65427854647335) (lf 7231799291609604079624) (lf 65427854647335) (lf 65427854647335)) (node (lf 3277151) (lf 7969849205141493235732) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 139647037456412) (lf 8191246163922941165590) (lf 2483200005)) (node (lf 3825606665) (lf 1008926169741606940) (lf 3825606665) (lf 3825606665)) (node (lf 14027448519) (lf 1117019159478976570) (lf 14027448519) (lf 14027448519)) (node (lf 135255098540210) (lf 7969903241739952013320) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1302667) (lf 1008906381418037302) (lf 7453313356075991760928) (lf 1302667)) (node (lf 1387137825643986964) (lf 116554004594732) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973401685) (lf 9371981929517390020684) (lf 5973401685) (lf 5973401685)) (node (lf 3293455) (lf 7969732107153134878732) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279781031942) (lf 1008922874092453972) (lf 8191183122324250886182) (lf 84023517546408279781031942)) (node (lf 140200551833759) (lf 1035940071326974004) (lf 140200551833759) (lf 140200551833759)) (node (lf 1144037465621381278) (lf 9371999954911015813216) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178821) (lf 7231844334202947633172) (lf 3178821) (lf 3178821))) (node (node (lf 12819112095) (lf 136347495268380) (lf 7969885257028256448574) (lf 12819112095)) (node (lf 44535120453701) (lf 8265096208204882935862) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 7969687068957837836296) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441003) (lf 5903651740395191353366) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 126450682658827) (lf 7969714100451206758426) (lf 319495)) (node (lf 128654538793098) (lf 1117021358502264860) (lf 128654538793098) (lf 128654538793098)) (node (lf 12396644407632502259728) (lf 1035944469373550664) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783927) (lf 7453151215494289850380) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473609) (lf 9328836666) (lf 7453232293481722200100) (lf 3288473609)) (node (lf 135802505339063) (lf 1026943867054456876) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901705) (lf 9150593983432754987092) (lf 8120901705) (lf 8120901705)) (node (lf 3490077) (lf 7010591487311040937996) (lf 3490077) (lf 3490077))) (node (node (lf 2214764553) (lf 136348770959446) (lf 8191327237512327004198) (lf 2214764553)) (node (lf 5033746499) (lf 128649974693940) (lf 5033746499) (lf 5033746499)) (node (lf 123709555343520) (lf 6493884492663606050824) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293515) (lf 6272640663966070390804) (lf 3293515) (lf 3293515))) (node (node (lf 1335331) (lf 100060390408220) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 9371927874227233570870) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164155175485482) (lf 6789140484234552836104) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3252619) (lf 7305631311597431685142) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 9060122652) (lf 6789167513528898502678) (lf 155659)) (node (lf 55528894341157) (lf 123151745351708) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 125351037042746) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 6789194527430081380360) (lf 16040943791) (lf 16040943791))) (node (node (lf 614411) (lf 5771788299) (lf 8191183115727181119514) (lf 614411)) (node (lf 7449600047) (lf 981884780365135916) (lf 7449600047) (lf 7449600047)) (node (lf 981901281160872082) (lf 1117015860944044104) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140204243271870) (lf 6789095450437302304780) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3422740499) (lf 9060401224) (lf 8781478931584518651940) (lf 3422740499)) (node (lf 466999) (lf 1026920777309929524) (lf 466999) (lf 466999)) (node (lf 122060489244826) (lf 1117018059967332438) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375405) (lf 6493929535256949604372) (lf 3375405) (lf 3375405))) (node (node (lf 85232590957989897477251082) (lf 1035953265466703883) (lf 7674737344151785357360) (lf 85232590957989897477251082)) (node (lf 97926681079912863791333380) (lf 1144040757645852724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848542244) (lf 7674512142180183867400) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359063) (lf 7453277320681902964756) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 119852807454731) (lf 8191183113528157863958) (lf 1335435)) (node (lf 1035927981061849222) (lf 1026937269984591900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 1026940568519524410) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 7969849198544423469064) (lf 974931) (lf 974931))) (node (node (lf 79174300680324) (lf 139647037456436) (lf 8191093047033168429088) (lf 79174300680324)) (node (lf 1450159) (lf 116553870278700) (lf 1450159) (lf 1450159)) (node (lf 52232775721031) (lf 1035940071327055948) (lf 52232775721031) (lf 52232775721031)) (node (lf 3547567) (lf 7305631306099873546252) (lf 3547567) (lf 3547567))) (node (node (lf 5704687637) (lf 112159514869836) (lf 7453250308979743342630) (lf 5704687637)) (node (lf 69823216705591) (lf 116553870278708) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424395685918) (lf 9371981937213971415130) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522871) (lf 7231817312605183361044) (lf 3522871) (lf 3522871))) (node (node (lf 2214846491) (lf 1144050653854679160) (lf 8191246182614638837816) (lf 2214846491)) (node (lf 47834058006599) (lf 981884780365283382) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400242012120989734) (lf 7969669054559328321544) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391845) (lf 7674728321559367811092) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 3892674571) (lf 8781559988681230073878) (lf 11074084997)) (node (lf 1333096279248764936) (lf 1117012562409111580) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 14966972619) (lf 112155958018120) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 8781623031379431981064) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 1035927978913873974) (lf 7453340377673756033056) (lf 1433735)) (node (lf 34638441930775) (lf 1035944469373550636) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882121) (lf 981901273039814740) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293463) (lf 7231871351402665394188) (lf 3293463) (lf 3293463))) (node (node (lf 100066162565254) (lf 1117009264881107028) (lf 8781505954281794551846) (lf 100066162565254)) (node (lf 1564833) (lf 116554004594740) (lf 1564833) (lf 1564833)) (node (lf 6510338129) (lf 9372063007504822370404) (lf 6510338129) (lf 6510338129)) (node (lf 3211591) (lf 7969714097152671875092) (lf 3211591) (lf 3211591))) (node (node (lf 14966579355) (lf 4832264220) (lf 7969885260326791331908) (lf 14966579355)) (node (lf 44535120453641) (lf 9371900852629469298742) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 6493974564656153624584) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162479) (lf 7231817313704694988822) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1368199) (lf 136347495268363) (lf 7305649328194964455450) (lf 1368199)) (node (lf 24741897609229) (lf 3892740140) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 119852807929928) (lf 15101206733) (lf 15101206733)) (node (lf 8121147481) (lf 8781316788803793485836) (lf 8121147481) (lf 8121147481))) (node (node (lf 5436219409) (lf 125351036928011) (lf 6789167521225479897124) (lf 5436219409)) (node (lf 105015642841255) (lf 1144037459110920236) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354476007636) (lf 9150621005030519259220) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244321) (lf 7674674273965792755724) (lf 3244321) (lf 3244321))) (node (node (lf 5972860937) (lf 1008926169741606923) (lf 7969786166841337839658) (lf 5972860937)) (node (lf 13624713411) (lf 1026940568519524404) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 7305541231908302716936) (lf 7181492323) (lf 7181492323)) (node (lf 3440973) (lf 7305658332095684329492) (lf 3440973) (lf 3440973))) (node (node (lf 3422871587) (lf 981884780365135900) (lf 3422871587) (lf 3422871587)) (node (lf 113813212455107) (lf 9150593966940080570422) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207851638955) (lf 7674584199774221926408) (lf 129207851638955) (lf 129207851638955)) (node (lf 3449251) (lf 8191075027137100775446) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 100064886702108) (lf 6789194535126662774806) (lf 548883)) (node (lf 125355399856260) (lf 136347495497756) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920104460) (lf 139646433034298) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 17114718383) (lf 7010591485112017682440) (lf 17114718383) (lf 17114718383))) (node (node (lf 1663115) (lf 123154362794036) (lf 7969885237237047148570) (lf 1663115)) (node (lf 16040468655) (lf 1144014369366392876) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522515988) (lf 1117018059967332424) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1040505) (lf 7453178237092054122508) (lf 1040505) (lf 1040505))) (node (node (lf 12013707411) (lf 123154362794056) (lf 7674728330355460833316) (lf 12013707411)) (node (lf 8120639541) (lf 1144014369366392884) (lf 8120639541) (lf 8120639541)) (node (lf 53332690034775) (lf 1144040757645852758) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 7305586274501646270484) (lf 3522861) (lf 3522861))) (node (node (lf 119857371897994) (lf 1117018059967332363) (lf 8191327243009885143088) (lf 119857371897994)) (node (lf 125908377247941) (lf 100060390441014) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789637) (lf 5682272789415183171592) (lf 15369789637) (lf 15369789637)) (node (lf 3490135) (lf 7231952420594004721684) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 123154631229468) (lf 8781505945485701529622) (lf 1597603)) (node (lf 3825524773) (lf 1144030862041055260) (lf 3825524773) (lf 3825524773)) (node (lf 7449747535) (lf 1035951066443415610) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 7969876220142187741192) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 100064618414134) (lf 7969741125347505913888) (lf 253969)) (node (lf 3959857203) (lf 125351037042732) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 9150566957436944203852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 6125057699778824273932) (lf 3244301) (lf 3244301))) (node (node (lf 14228299922) (lf 1035940071326973963) (lf 7969786164642314584102) (lf 14228299922)) (node (lf 11732696719070564040734) (lf 125351037042740) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862863) (lf 8486529217773582450784) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473723) (lf 7969687075554907602964) (lf 3473723) (lf 3473723))) (node (node (lf 2080595991) (lf 100059182366748) (lf 8191264197013148352568) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 1053942375476953142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 6051225685288554807304) (lf 16577847527) (lf 16577847527)) (node (lf 3539301) (lf 7969885233938512265236) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 116557561364524) (lf 6125039693076896153626) (lf 13221601413)) (node (lf 32438613270563) (lf 1053965465221333020) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040845519) (lf 1035940071326974024) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 6051198665889813790732) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 1116992772475125814) (lf 8191264183819008819232) (lf 1695919)) (node (lf 65424633159703) (lf 123151745466412) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 1053958868151484500) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522841) (lf 7305676342096147333132) (lf 3522841) (lf 3522841))) (node (node (lf 3825393685) (lf 119856096297046) (lf 7453376409769309945894) (lf 3825393685)) (node (lf 1515697) (lf 1035944469373550644) (lf 1515697) (lf 1515697)) (node (lf 6510223393) (lf 9372063010803357253738) (lf 6510223393) (lf 6510223393)) (node (lf 3342663) (lf 6272631656766815633428) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 119852807651356) (lf 8781623064364780814404) (lf 1318945)) (node (lf 48933166948361) (lf 1035927976699150390) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040037) (lf 7305631303900850290696) (lf 2040037) (lf 2040037)) (node (lf 3309935) (lf 7969687076654419230742) (lf 3309935) (lf 3309935)))) (node (node (node (lf 139273) (lf 100059182432267) (lf 6789149501329412243482) (lf 139273)) (node (lf 1351104630041640972) (lf 5771788332) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008921229322190992) (lf 128649974693960) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130745) (lf 6124994649384040972300) (lf 16712130745) (lf 16712130745))) (node (node (lf 14026940557) (lf 128649974464523) (lf 6789194542823244169252) (lf 14026940557)) (node (lf 135802505322647) (lf 1117019159478976556) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 1008926169741606998) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 7231979437793722482700) (lf 3227941) (lf 3227941))) (node (node (lf 5973155873) (lf 1053962168901124186) (lf 7969822195638356869162) (lf 5973155873)) (node (lf 14161600707) (lf 1144034160575987764) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 5534689829625983565832) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 8191102047635353419796) (lf 3178833) (lf 3178833))) (node (node (lf 12013838499) (lf 1053942375476805660) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 9371972910223507357750) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207784521898) (lf 6494001586253917896712) (lf 129207784521898) (lf 129207784521898)) (node (lf 3187075) (lf 6789140491931134230550) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 9328721948) (lf 7674638250666331865110) (lf 1138821)) (node (lf 1368103) (lf 981896874993221660) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 1008922871206674490) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773452463) (lf 7674674271766769500168) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 24740957888517) (lf 126450682724363) (lf 8191264180520473935898) (lf 24740957888517)) (node (lf 12819226791) (lf 5771837484) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 1144040757645852744) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162371) (lf 8781343810401557757964) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 126452897726536) (lf 7969885242734605287460) (lf 14161207443)) (node (lf 16644513974) (lf 5771837492) (lf 16644513974) (lf 16644513974)) (node (lf 53332690001951) (lf 8412724223781565628506) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375413) (lf 8191029990041315360788) (lf 3375413) (lf 3375413))) (node (node (lf 18143888236557) (lf 1117019160485757030) (lf 7453367412465659838520) (lf 18143888236557)) (node (lf 1026937276964839618) (lf 1008906378532044854) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 6272568599774962565128) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 7969822183543728963604) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 136347495137287) (lf 7969876227838769135638) (lf 4630585349)) (node (lf 3825524745) (lf 126450683002908) (lf 3825524745) (lf 3825524745)) (node (lf 6375989319) (lf 1035953265466703930) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 7969885227341442498568) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 100064618528822) (lf 7453277327278972731424) (lf 1187975)) (node (lf 100067571941522) (lf 139646433034284) (lf 100067571941522) (lf 100067571941522)) (node (lf 1777753) (lf 9371954907919625748556) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 7010501415318493364236) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 1117004867103031372) (lf 7305739406784581795878) (lf 1237015)) (node (lf 17114325175) (lf 139646433034292) (lf 17114325175) (lf 17114325175)) (node (lf 1144037465621479630) (lf 8634112177562782056544) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277119) (lf 6272613642368306118676) (lf 3277119) (lf 3277119))) (node (node (lf 6375596055) (lf 5771722780) (lf 8191327247407931654200) (lf 6375596055)) (node (lf 1035941177349128326) (lf 9150503894947532996662) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 7010456377123196321800) (lf 16577781927) (lf 16577781927)) (node (lf 3457383) (lf 8781559987581718446100) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7231862348606289805445) (lf 119856096297004) (lf 7231844337501482516506) (lf 7231862348606289805445)) (node (lf 90068884532267570048622602) (lf 1144039658134208540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750363153) (lf 116554004594760) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114800375) (lf 6789068428839538032652) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 9328721978) (lf 6494001601647080685604) (lf 2214731789)) (node (lf 101717107957927) (lf 139646433148972) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 9371927890719907987540) (lf 8120901717) (lf 8120901717)) (node (lf 3293467) (lf 6789194529629104635916) (lf 3293467) (lf 3293467))) (node (node (lf 5972959255) (lf 126452897726550) (lf 7969903258232626429990) (lf 5972959255)) (node (lf 104465954111648) (lf 119852807929908) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709622460577) (lf 5903588682303826657288) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162443) (lf 7453223277486374420500) (lf 3162443) (lf 3162443))) (node (node (lf 10625756950164884652048) (lf 128649974415388) (lf 8781623065464292442182) (lf 10625756950164884652048)) (node (lf 12101460473106039095304) (lf 8265123229802647207990) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1630363545429098570) (lf 8191075019440519381000) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391859) (lf 6272613643467817746454) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79174032212100) (lf 9060286516) (lf 7010528444612839030810) (lf 79174032212100)) (node (lf 3288719399) (lf 126450682724396) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1026940568519524424) (lf 6107619411) (lf 6107619411)) (node (lf 8523735103) (lf 7231799293808627335180) (lf 8523735103) (lf 8523735103))) (node (node (lf 11879587985) (lf 136348770959418) (lf 7969786163542802956324) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 1144050653250650156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224209946) (lf 1144034160575987798) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 7453376395475658784780) (lf 3309863) (lf 3309863))) (node (node (lf 10330573028832359645192) (lf 1026943867054456843) (lf 7969885246033140170794) (lf 10330573028832359645192)) (node (lf 1613893) (lf 1117015860944044084) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 6124985639985762959368) (lf 15772475619) (lf 15772475619)) (node (lf 3293521) (lf 7010528441314304147476) (lf 3293521) (lf 3293521))) (node (node (lf 15235080355) (lf 125351036928028) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 9150639002936354357302) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833871) (lf 7453232278088559411208) (lf 61030076833871) (lf 61030076833871)) (node (lf 3178881) (lf 6494001593950499291158) (lf 3178881) (lf 3178881)))))) (node (node (node (node (node (lf 155653) (lf 9060057116) (lf 7674593214670058078230) (lf 155653)) (node (lf 3557138469) (lf 116553870278684) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 5771952186) (lf 1679437) (lf 1679437)) (node (lf 16040943847) (lf 6789167505832317108232) (lf 16040943847) (lf 16040943847))) (node (node (lf 106507) (lf 116553870114827) (lf 7453313352777456877594) (lf 106507)) (node (lf 7449468971) (lf 100060390408236) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1026943867054456904) (lf 14295916691) (lf 14295916691)) (node (lf 140204310257855) (lf 6125012663782550487052) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1543675923) (lf 116557292929096) (lf 7674674287159932289060) (lf 1543675923)) (node (lf 3825655861) (lf 100061329932340) (lf 3825655861) (lf 3825655861)) (node (lf 122610245001371) (lf 1144037459110920278) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 6051207677487115059220) (lf 3195179) (lf 3195179))) (node (node (lf 50031738724379) (lf 1117015862219309152) (lf 7969822198936891752496) (lf 50031738724379)) (node (lf 55531042086981) (lf 1144039658134208564) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 7231790284410349322248) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473749) (lf 6789194534027151147028) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335431) (lf 9060401180) (lf 7453313350578433622038) (lf 1335431)) (node (lf 127005338427555) (lf 116554004594716) (lf 127005338427555) (lf 127005338427555)) (node (lf 114362968260748) (lf 125351037157434) (lf 114362968260748) (lf 114362968260748)) (node (lf 1712305) (lf 7305766411889671651336) (lf 1712305) (lf 1712305))) (node (node (lf 81000834017446539126980612) (lf 136348502523956) (lf 6789140497428692369440) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 136347495383084) (lf 3288719405) (lf 3288719405)) (node (lf 972894631594852500) (lf 9371900864724097204300) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326211) (lf 6789122472035066576908) (lf 3326211) (lf 3326211))) (node (node (lf 3556941843) (lf 139647037456456) (lf 6789167522324991524902) (lf 3556941843)) (node (lf 1414162721943142426) (lf 136347495383092) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364418639) (lf 9371972930014716657754) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522869) (lf 6493947549655459119124) (lf 3522869) (lf 3522869))) (node (node (lf 1279038238836817932) (lf 1117021359777448042) (lf 7453376419664914595896) (lf 1279038238836817932)) (node (lf 1026937276964839556) (lf 918834384642572342) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13208400242012121219142) (lf 7305586267904576503816) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3318163) (lf 8191210134026410508308) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 139647305891868) (lf 8781541974282720559126) (lf 4630683653)) (node (lf 1333096279248781348) (lf 1026940568519524380) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 14966989007) (lf 1117021358502264890) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 8191264170624869285896) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 1026920779659116598) (lf 7969822190140798730272) (lf 1433739)) (node (lf 1387139475112755220) (lf 981901273039798316) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 53332287348809) (lf 9150639015030982262860) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 8781388846397831544844) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 1026937272601968724) (lf 8781478932684030279718) (lf 819742003734659206)) (node (lf 1144019320927797406) (lf 1053954470104891444) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1144036915530023070) (lf 9372063005305799114848) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195205) (lf 7305631310497920057364) (lf 3195205) (lf 3195205))) (node (node (lf 14966595743) (lf 139646432804892) (lf 7674755366246876266558) (lf 14966595743)) (node (lf 48933166964805) (lf 8412670160794827784246) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941383) (lf 8191047997842755108872) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457387) (lf 6125012669280108625942) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 126453166161964) (lf 6272631660065350516762) (lf 581639)) (node (lf 128654337392778) (lf 1144042956669141020) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085573325) (lf 1053958868151468104) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 7674512144379207122956) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 119852807700491) (lf 7674593222366639472676) (lf 5435957257)) (node (lf 101717107859607) (lf 1035951066443415596) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930389) (lf 9371954912317672259668) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522845) (lf 7231952416195958210572) (lf 3522845) (lf 3522845))) (node (node (lf 3825475605) (lf 139647037456470) (lf 6789194546121779052586) (lf 3825475605)) (node (lf 5570617411) (lf 136347495612468) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 6789032397843495747592) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 6494001592850987663380) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 918834384642424860) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 8412724203990356328502) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962059) (lf 7231862342004387381256) (lf 131407411962059) (lf 131407411962059)) (node (lf 3375481) (lf 7453205264187376533526) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286731) (lf 3489890315) (lf 7010528442413815775254) (lf 286731)) (node (lf 88255274414894044026257412) (lf 125351037042716) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535388872717) (lf 126450682888250) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 7305703361494888349704) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155211) (lf 9328836660) (lf 7453340374375221149722) (lf 1155211)) (node (lf 11879702699) (lf 1008906378532012076) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 1144037459110920264) (lf 1744981) (lf 1744981)) (node (lf 140204243140798) (lf 7010456379322219577356) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5570224147) (lf 9328836680) (lf 7453340379872779288612) (lf 5570224147)) (node (lf 8120639543) (lf 1035927976698888244) (lf 8120639543) (lf 8120639543)) (node (lf 122060489179290) (lf 1144039658134208598) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391789) (lf 6789077440436839301140) (lf 3391789) (lf 3391789))) (node (node (lf 85232590957989897410068490) (lf 1053967664244621323) (lf 8191246178216592326704) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 1117021358502264884) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603336999258325028) (lf 7969660047360073564168) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408215) (lf 7674638249566820237332) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 119856096296988) (lf 8781478923887937257494) (lf 1597579)) (node (lf 1035927981531652230) (lf 1035944469373550620) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465227) (lf 1117012562409111610) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 7305793433487435923464) (lf 974899) (lf 974899))) (node (node (lf 918813498284261508) (lf 139646432870411) (lf 6494001599448057430048) (lf 918813498284261508)) (node (lf 1450129) (lf 5771952172) (lf 1450129) (lf 1450129)) (node (lf 52232775720983) (lf 1117004865827684428) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 7453205258689818394636) (lf 3383707) (lf 3383707))) (node (node (lf 46732801187861) (lf 981896878281670732) (lf 6789194543922755797030) (lf 46732801187861)) (node (lf 69823216705583) (lf 5771952180) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195727) (lf 9150639022727563657306) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359035) (lf 7305604288900155785236) (lf 3359035) (lf 3359035))) (node (node (lf 2214846487) (lf 1144050653250650123) (lf 8781541992974418231352) (lf 2214846487)) (node (lf 56630687899719) (lf 1008906378532159542) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911075) (lf 8191029983444245594120) (lf 16040911075) (lf 16040911075)) (node (lf 3424613) (lf 7969876226739257507860) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 9328607276) (lf 7969930271034297679894) (lf 13221568645)) (node (lf 1400875) (lf 1144034160575987740) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 981896874993221704) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 5534689831825006821388) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 1053942377423388726) (lf 7969885240535582031904) (lf 1695879)) (node (lf 31339772698647) (lf 1053958868151468076) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 1008922871206690900) (lf 5973401673) (lf 5973401673)) (node (lf 3326231) (lf 7453232280287582666764) (lf 3326231) (lf 3326231))) (node (node (lf 819742003734659206) (lf 1117009263874179083) (lf 7305793449980110340134) (lf 819742003734659206)) (node (lf 12819308721) (lf 981901273039798324) (lf 12819308721) (lf 12819308721)) (node (lf 53332689952801) (lf 9150639029324633423974) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 8191075026037589147668) (lf 3227975) (lf 3227975))) (node (node (lf 12819095703) (lf 112155286732828) (lf 8781541999571487998020) (lf 12819095703)) (node (lf 48933166964745) (lf 981884780365398070) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892581) (lf 6789122469836043321352) (lf 1892581) (lf 1892581)) (node (lf 3244399) (lf 7305604289999667413014) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1630343) (lf 136348770959404) (lf 7453223280784909303834) (lf 1630343)) (node (lf 26941055082509) (lf 4832264236) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 123151745466440) (lf 123709085556881) (lf 123709085556881)) (node (lf 8120901689) (lf 5682272791614206427148) (lf 8120901689) (lf 8120901689))) (node (node (lf 9731940489) (lf 125353654517818) (lf 7231889378995314442276) (lf 9731940489)) (node (lf 105015642841239) (lf 1117018059967332396) (lf 105015642841239) (lf 105015642841239)) (node (lf 16644776148) (lf 9150639019429028773972) (lf 16644776148) (lf 16644776148)) (node (lf 3277089) (lf 7969822179145682452492) (lf 3277089) (lf 3277089))) (node (node (lf 5973155861) (lf 1008926172627337306) (lf 7010591503803715354666) (lf 5973155861)) (node (lf 14161584323) (lf 1035947767908483124) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 7453115184498247565320) (lf 6913024067) (lf 6913024067)) (node (lf 3457357) (lf 7453232284685629177876) (lf 3457357) (lf 3457357))) (node (node (lf 6644097059) (lf 1008906378532012060) (lf 6644097059) (lf 6644097059)) (node (lf 120410416455883) (lf 9371954895824997842998) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857656139978) (lf 7969732104954111623176) (lf 130857656139978) (lf 130857656139978)) (node (lf 3473785) (lf 6125057705276382412822) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548899) (lf 3892543499) (lf 7231916392896497319958) (lf 548899)) (node (lf 125355399856260) (lf 139646433034268) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495237412451287052) (lf 1026932871938015290) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773485287) (lf 7231952413996934955016) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1155085) (lf 123154631229492) (lf 8191246166121964421146) (lf 1155085)) (node (lf 11745452199) (lf 4832313388) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 1144039658134208584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040481) (lf 7674539165976971395084) (lf 1040481) (lf 1040481))) (node (node (lf 14161191059) (lf 123151745351691) (lf 7969876235535350530084) (lf 14161191059)) (node (lf 8120639541) (lf 4832313396) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701915) (lf 1117021358502264918) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211569) (lf 7453160227091591118868) (lf 3211569) (lf 3211569))) (node (node (lf 119857170497674) (lf 1117018061242564708) (lf 7969849224932702535736) (lf 119857170497674)) (node (lf 117111747289221) (lf 918834384642457654) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789605) (lf 5903633718300100444168) (lf 15369789605) (lf 15369789605)) (node (lf 3359067) (lf 7305739396888977145876) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 125353654517788) (lf 7305793441184017317910) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 119852807929884) (lf 2617548809) (lf 2617548809)) (node (lf 5302214727) (lf 1053965465221333050) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 8191237149027105013768) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647185) (lf 100064886849590) (lf 7453250305681208459296) (lf 647185)) (node (lf 3959873587) (lf 126450682888236) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 8412724216084984234060) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260685) (lf 6272631652368769122316) (lf 3260685) (lf 3260685))) (node (node (lf 116558232961156) (lf 1053954472319729740) (lf 8191147093527231856678) (lf 116558232961156)) (node (lf 96114251522628260181950494) (lf 126450682888244) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862815) (lf 8634103170363527299168) (lf 140202833862815) (lf 140202833862815)) (node (lf 3506491) (lf 8191048004439824875540) (lf 3506491) (lf 3506491))) (node (node (lf 4228112411) (lf 4832198684) (lf 7969930289725995352120) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 1116992771199664182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911047) (lf 6125012661583527231496) (lf 16040911047) (lf 16040911047)) (node (lf 3359079) (lf 8191246162823429537812) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 9060401196) (lf 6272613645666841002010) (lf 11074183301)) (node (lf 58827831877675) (lf 1117015860944044060) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 1053954470104891464) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 6124985642184786214924) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 1144014369970962486) (lf 7969930276531855818784) (lf 7600842271574581133446)) (node (lf 93696104730989123407855654) (lf 125351037157420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 1117009263874195540) (lf 6510288981) (lf 6510288981)) (node (lf 3162395) (lf 7453250294686092181516) (lf 3162395) (lf 3162395))) (node (node (lf 5972877333) (lf 123154362794070) (lf 7674737338654227218470) (lf 5972877333)) (node (lf 1515681) (lf 1053958868151468084) (lf 1515681) (lf 1515681)) (node (lf 123710025179345) (lf 5460866824533992112136) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408201) (lf 6493992585651732906004) (lf 3408201) (lf 3408201))) (node (node (lf 2214846493) (lf 123151745187868) (lf 7969930297422576746566) (lf 2214846493)) (node (lf 48933703852041) (lf 1053942375477067830) (lf 48933703852041) (lf 48933703852041)) (node (lf 16644882660) (lf 7453205256490795139080) (lf 16644882660) (lf 16644882660)) (node (lf 3342703) (lf 8191048005539336503318) (lf 3342703) (lf 3342703)))) (node (node (node (lf 598025) (lf 100064886702132) (lf 7453232287984164061210) (lf 598025)) (node (lf 1351106279510409228) (lf 119852807651372) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728595) (lf 136347495612488) (lf 1728595) (lf 1728595)) (node (lf 16711884985) (lf 6272568601973985820684) (lf 16711884985) (lf 16711884985))) (node (node (lf 10805715081) (lf 128652189450298) (lf 7010555471708161441828) (lf 10805715081)) (node (lf 135801968320663) (lf 1144040757645852716) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 1026940568519524438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 7453340366678639755276) (lf 3211559) (lf 3211559))) (node (node (lf 5973155849) (lf 1117012562409111563) (lf 8191183124523274141738) (lf 5973155849)) (node (lf 15235342531) (lf 1026943867054456884) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 5682263782215928414216) (lf 15772459235) (lf 15772459235)) (node (lf 3211601) (lf 8781397857995132813332) (lf 3211601) (lf 3211601))) (node (node (lf 15235063971) (lf 1116992771199516700) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 8634112154473037873206) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071985919098699946) (lf 6789149491433807593480) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3219847) (lf 7453223278585886048278) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 112159514787868) (lf 7969786155846221561878) (lf 1204357)) (node (lf 6912532515) (lf 1008918473160097820) (lf 6912532515) (lf 6912532515)) (node (lf 112713566560397) (lf 1026937269984591930) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372022478413690945710) (lf 7969822176946659196936) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 42334217674757) (lf 128649974415367) (lf 8781559990880253329434) (lf 42334217674757)) (node (lf 16040452263) (lf 119852807700524) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 1117021358502264904) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 6051252709085342334988) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 126450682888203) (lf 8781541981979301953572) (lf 12013756563)) (node (lf 34638576050203) (lf 119852807700532) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701855) (lf 8634085152666482901082) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391797) (lf 8781325800401094754324) (lf 3391797) (lf 3391797))) (node (node (lf 15944730714125) (lf 1117019159478976523) (lf 7674728341350577111096) (lf 15944730714125)) (node (lf 954875284410613892) (lf 1026920777309962294) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808365639) (lf 6493929528659879837704) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490139) (lf 8191183112428646236180) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 136348502523932) (lf 8781532967083465801750) (lf 1409392645)) (node (lf 3825606693) (lf 128649974693916) (lf 3825606693) (lf 3825606693)) (node (lf 7449731143) (lf 1053967664244621370) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 8191246156226359771144) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 100061329932299) (lf 7674638256163890004000) (lf 1302673)) (node (lf 1387139475112869924) (lf 954875276826345516) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 53332287348821) (lf 9150611993433217990732) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 7231862344203410636812) (lf 3211535) (lf 3211535))) (node (node (lf 5838659603) (lf 1144026464867303500) (lf 7453313359374526644262) (lf 5838659603)) (node (lf 17114325167) (lf 954875276826345524) (lf 17114325167) (lf 17114325167)) (node (lf 1008928926708908190) (lf 9150621011627589025888) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309887) (lf 6493974571253223391252) (lf 3309887) (lf 3309887))) (node (node (lf 6375858207) (lf 123151745122332) (lf 8781650079365475319864) (lf 6375858207)) (node (lf 126457193447558) (lf 9371864823832450269238) (lf 126457193447558) (lf 126457193447558)) (node (lf 15503777959) (lf 7305604282303086018568) (lf 15503777959) (lf 15503777959)) (node (lf 3506535) (lf 7969930269934786052116) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1105927) (lf 123151745122315) (lf 7305631313796454940698) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1053968763756265500) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553310987325458780586000) (lf 981901273039798344) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 7010429357724455305228) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 112159514787898) (lf 6789149506826970382372) (lf 3288473613)) (node (lf 101717107957911) (lf 1035947767908483116) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 8412724220483030745172) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326235) (lf 7010555458514021908492) (lf 3326235) (lf 3326235))) (node (node (lf 3825393673) (lf 126450683002891) (lf 8191264187117543702566) (lf 3825393673)) (node (lf 1597507) (lf 123151745466420) (lf 1597507) (lf 1597507)) (node (lf 123709958062288) (lf 6051162634893771505672) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195211) (lf 7674584206371291693076) (lf 3195211) (lf 3195211))) (node (node (lf 15100813471) (lf 136347495333916) (lf 8781650087062056714310) (lf 15100813471)) (node (lf 12101460473106039078920) (lf 8412697182392592056374) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1630363545429098538) (lf 6125057697579801018376) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424627) (lf 6493974572352735019030) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9195012228) (lf 4832264203) (lf 8191120065332397817882) (lf 9195012228)) (node (lf 4228259887) (lf 128649974415404) (lf 4228259887) (lf 4228259887)) (node (lf 5839151171) (lf 1035947767908483144) (lf 5839151171) (lf 5839151171)) (node (lf 8523604031) (lf 7453160222693544607756) (lf 8523604031) (lf 8523604031))) (node (node (lf 14027071633) (lf 139646432919563) (lf 7010591500505180471332) (lf 14027071633)) (node (lf 9076626847213796245654) (lf 100059450884148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 1026943867054456918) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408169) (lf 7674755338759085572108) (lf 3408169) (lf 3408169))) (node (node (lf 10330573028833030733832) (lf 1035951066443415563) (lf 8781541985277836836906) (lf 10330573028833030733832)) (node (lf 55530505150531) (lf 1144037459110920244) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007363) (lf 6272559592575707807752) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 7231889370199221420052) (lf 3342673) (lf 3342673))) (node (node (lf 12013887651) (lf 128649974464540) (lf 12013887651) (lf 12013887651)) (node (lf 8634004080183119200394) (lf 9371999931821271629878) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503516619794991923246) (lf 7674593206973476683784) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9328607239) (lf 6789149499130388987926) (lf 9328607239) (lf 9328607239)))))) (node (node (node (node (node (lf 548869) (lf 2953019403) (lf 7969741119849947774998) (lf 548869)) (node (lf 6778363941) (lf 5771952156) (lf 6778363941) (lf 6778363941)) (node (lf 44535388921925) (lf 119852807815226) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718443) (lf 7453250292487068925960) (lf 17114718443) (lf 17114718443))) (node (node (lf 221195) (lf 116557561364532) (lf 7674674281662374150170) (lf 221195)) (node (lf 4228243495) (lf 954863182198259756) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1035951066443415624) (lf 14698569923) (lf 14698569923)) (node (lf 140203773386943) (lf 6272586616372495335436) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1812111379) (lf 116553870278667) (lf 7969822192339821985828) (lf 1812111379)) (node (lf 3825655861) (lf 981884780365135924) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 1035953265466703958) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260715) (lf 6124994653782087483412) (lf 3260715) (lf 3260715))) (node (node (lf 85231410240267290920763402) (lf 1144037459110920203) (lf 8781478938181588418608) (lf 85231410240267290920763402)) (node (lf 55530505150469) (lf 1053968763756265524) (lf 55530505150469) (lf 55530505150469)) (node (lf 1876069) (lf 7305577260705321746440) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 7231916391796985692180) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 5771591691) (lf 7674674279463350894614) (lf 1597575)) (node (lf 819750800901554310) (lf 981901273039798300) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713499443340) (lf 128649974693946) (lf 112713499443340) (lf 112713499443340)) (node (lf 15973613744) (lf 7453340364479616499720) (lf 15973613744) (lf 15973613744))) (node (node (lf 81000834017453136398098442) (lf 136347495333899) (lf 7453223284083444187168) (lf 81000834017453136398098442)) (node (lf 3288702993) (lf 139646432919596) (lf 3288702993) (lf 3288702993)) (node (lf 117112082825364) (lf 1008918473160179788) (lf 117112082825364) (lf 117112082825364)) (node (lf 3350935) (lf 7010483400919983849484) (lf 3350935) (lf 3350935))) (node (node (lf 3557007381) (lf 954875280517398604) (lf 7010528451209908797478) (lf 3557007381)) (node (lf 1564735) (lf 139646432919604) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 8634112174264247173210) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359031) (lf 6789095454835348815892) (lf 3359031) (lf 3359031))) (node (node (lf 1279039888305586188) (lf 1144042956669141003) (lf 7674737348549831868472) (lf 1279039888305586188)) (node (lf 1630279) (lf 954863182198407222) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 7453160220494521352200) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 7305793440084505690132) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3490021387) (lf 7674755344256643710998) (lf 9463472261)) (node (lf 1333096278577676296) (lf 1035947767908483100) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 16040730831) (lf 1144050653250650170) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 7969930263337716285448) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 1026920777309929483) (lf 8191183119025716002848) (lf 1695883)) (node (lf 1499191) (lf 1008922871206674476) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 9371999943915899535436) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227927) (lf 6272640659568023879692) (lf 3227927) (lf 3227927))) (node (node (lf 86871553228934) (lf 1035944469373550603) (lf 7453340380972290916390) (lf 86871553228934)) (node (lf 1564857) (lf 1117004865827602484) (lf 1564857) (lf 1564857)) (node (lf 1843297) (lf 9150621013826612281444) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 7453205263087864905748) (lf 3227973) (lf 3227973))) (node (node (lf 10671579287) (lf 100059182432284) (lf 8191264200311683235902) (lf 10671579287)) (node (lf 40136939708425) (lf 8486457137089800208438) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 6051252706886319079432) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506539) (lf 6272586621870053474326) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122439) (lf 128651921014828) (lf 6493992588950267789338) (lf 1122439)) (node (lf 26941055131685) (lf 1144050653250650140) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448525) (lf 1117009263874179144) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371723958) (lf 7969660049559096819724) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 3288604689) (lf 123151745236999) (lf 7969741127546529169444) (lf 3288604689)) (node (lf 135802102669479) (lf 1053965465221333036) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354476007636) (lf 9150611997831264501844) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178785) (lf 7305739392490930634764) (lf 3178785) (lf 3178785))) (node (node (lf 5972959253) (lf 139646433148939) (lf 7305703380186586021930) (lf 5972959253)) (node (lf 6644359235) (lf 139646433148980) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 7010393326728413020168) (lf 6913040483) (lf 6913040483)) (node (lf 3375437) (lf 6789149498030877360148) (lf 3375437) (lf 3375437))) (node (node (lf 2885984291) (lf 954863182198259740) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 8486511180285328752694) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962027) (lf 7305649318299359805448) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408249) (lf 7674566193072293806102) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548875) (lf 9328558108) (lf 7453250300183650320406) (lf 548875)) (node (lf 11074289796) (lf 126450682888220) (lf 11074289796) (lf 11074289796)) (node (lf 1495239061920104516) (lf 128649974579258) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911023) (lf 7453277314084833198088) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 119852807651339) (lf 7674728324857902694426) (lf 1269899)) (node (lf 11879702695) (lf 1026920777309929516) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 1035953265466703944) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203706269886) (lf 7231817308207136849932) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10134659219) (lf 119855827861576) (lf 7305793448880598712356) (lf 10134659219)) (node (lf 8120639543) (lf 1053942375476805684) (lf 8120639543) (lf 8120639543)) (node (lf 120410617757850) (lf 1053968763756265558) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440941) (lf 7010438369321756573716) (lf 3440941) (lf 3440941))) (node (node (lf 86871821664394) (lf 1117018059967332359) (lf 8781541988576371720240) (lf 86871821664394)) (node (lf 125907840311491) (lf 1144042956669141044) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 8191020976244990836744) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424599) (lf 7969786154746709934100) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 123154362794012) (lf 7453340372176197894166) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1053958868151468060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 1144034160575987770) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 7453367386077380771848) (lf 811091) (lf 811091))) (node (node (lf 112159850864778) (lf 100059450884107) (lf 6789149504627947126816) (lf 112159850864778)) (node (lf 1466419) (lf 119852807815212) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1144026463994560588) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 7674566187574735667212) (lf 3178765) (lf 3178765))) (node (node (lf 10000416900) (lf 1026932874555457612) (lf 7305703377987562766374) (lf 10000416900)) (node (lf 11732412989545260630046) (lf 119852807815220) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202833862875) (lf 9371999951612480929882) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391803) (lf 7453178241490100633620) (lf 3391803) (lf 3391803))) (node (node (lf 4228128799) (lf 1144050654123114616) (lf 7674755362948341383224) (lf 4228128799)) (node (lf 56630687883331) (lf 1026920777310076982) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007367) (lf 8781325793804024987656) (lf 15504007367) (lf 15504007367)) (node (lf 3457381) (lf 7453376399873705295892) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 9328721964) (lf 8191327228716233981974) (lf 10000375941)) (node (lf 25841543503907) (lf 1026943867054456860) (lf 25841543503907) (lf 25841543503907)) (node (lf 14966972615) (lf 1008918473160097864) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 5682263784414951669772) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 1053942377691824182) (lf 8781541979780278698016) (lf 1433759)) (node (lf 30239992635415) (lf 1117009263874179116) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 1026937269984608340) (lf 8120901719) (lf 8120901719)) (node (lf 3408153) (lf 6789167508031340363788) (lf 3408153) (lf 3408153))) (node (node (lf 2214780949) (lf 1117009265149542484) (lf 7674728331454972461094) (lf 2214780949)) (node (lf 12819308705) (lf 1008922871206674484) (lf 12819308705) (lf 12819308705)) (node (lf 53332287299617) (lf 9371999958209550696550) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 8781370836397368541204) (lf 3260743) (lf 3260743))) (node (node (lf 14966579351) (lf 116553870114844) (lf 7969930296323065118788) (lf 14966579351)) (node (lf 48933703852101) (lf 1008906378532274230) (lf 48933703852101) (lf 48933703852101)) (node (lf 16711999717) (lf 7010483398720960593928) (lf 16711999717) (lf 16711999717)) (node (lf 3260783) (lf 7453178242589612261398) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1122313) (lf 139647305891884) (lf 8191093043734633545754) (lf 1122313)) (node (lf 1351106279510458404) (lf 112155286732844) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027432081) (lf 125351037157448) (lf 14027432081) (lf 14027432081)) (node (lf 1693419988264353848) (lf 5903633720499123699724) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10805715085) (lf 126450682773515) (lf 7453250307880231714852) (lf 10805715085)) (node (lf 105015642742935) (lf 1144039658134208556) (lf 105015642742935) (lf 105015642742935)) (node (lf 16644833497) (lf 9371999948313946046548) (lf 16644833497) (lf 16644833497)) (node (lf 3293473) (lf 8191183108030599725068) (lf 3293473) (lf 3293473))) (node (node (lf 3825475593) (lf 1026940568519524363) (lf 7305739408983605051434) (lf 3825475593)) (node (lf 15235326147) (lf 1053962166686400564) (lf 15235326147) (lf 15235326147)) (node (lf 6913024035) (lf 7674476113383164837896) (lf 6913024035) (lf 6913024035)) (node (lf 3490125) (lf 7674593213570546450452) (lf 3490125) (lf 3490125))) (node (node (lf 11208532131) (lf 1026920777309929500) (lf 11208532131) (lf 11208532131)) (node (lf 129206509478091) (lf 8486529194683838267446) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857656139946) (lf 8191093033839028895752) (lf 130857656139946) (lf 130857656139946)) (node (lf 3506553) (lf 6272631657866327261206) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328607260) (lf 7305703369191469744150) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 954875276826345500) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920055308) (lf 1117004865827602490) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203773485263) (lf 7305739390291907379208) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 24740957921293) (lf 125351036878859) (lf 7674755346455666966554) (lf 24740957921293)) (node (lf 12819226795) (lf 112155286781996) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522401300) (lf 1053968763756265544) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 991329) (lf 7969687071156861091852) (lf 991329) (lf 991329))) (node (node (lf 10403111059) (lf 125353386082376) (lf 7453376408669798318116) (lf 10403111059)) (node (lf 991289) (lf 112155286782004) (lf 991289) (lf 991289)) (node (lf 53332690001999) (lf 1144042956669141078) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244337) (lf 7674521155976508391444) (lf 3244337) (lf 3244337))) (node (node (lf 981871590588432522) (lf 1144039658134208523) (lf 8781505964177399201848) (lf 981871590588432522)) (node (lf 125907840311429) (lf 954863182198292534) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369543845) (lf 6051207670890045292552) (lf 15369543845) (lf 15369543845)) (node (lf 3391835) (lf 7453313349478921994260) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 126450682527755) (lf 7453367393773962166294) (lf 1089541)) (node (lf 3825606695) (lf 123151745466396) (lf 3825606695) (lf 3825606695)) (node (lf 6375989323) (lf 1117015860944044090) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7453376393276635529224) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 918834388870463542) (lf 7231916398394055458848) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 128649974579244) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 8486511192379956658252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293453) (lf 6493992581253686394892) (lf 3293453) (lf 3293453))) (node (node (lf 116558232961156) (lf 1117004865827602439) (lf 7010591501604692099110) (lf 116558232961156)) (node (lf 12819292335) (lf 128649974579252) (lf 12819292335) (lf 12819292335)) (node (lf 140202699612367) (lf 9150612004428334268512) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522875) (lf 6051252713483388846100) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 112155286667292) (lf 8191291218610912624696) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 1144014369366540342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 6272586614173472079880) (lf 16040911015) (lf 16040911015)) (node (lf 3408231) (lf 7674755343157132083220) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221666949) (lf 9328836652) (lf 6789122479731647971354) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1144037459110920220) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412361) (lf 1117004865827602504) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 6272559594774731063308) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 1144014370239397942) (lf 8191327234213792120864) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 126450683002924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426865737) (lf 1144030862041071700) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 7674611223571009454092) (lf 3195163) (lf 3195163))) (node (node (lf 2214780937) (lf 123151745466379) (lf 7969885243834116915238) (lf 2214780937)) (node (lf 1450145) (lf 1117009263874179124) (lf 1450145) (lf 1450145)) (node (lf 123710025179297) (lf 5534653800828964536328) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457353) (lf 6789140490831622602772) (lf 3457353) (lf 3457353))) (node (node (lf 6509830173) (lf 125351036878876) (lf 8781587036667273412678) (lf 6509830173)) (node (lf 12101460473106039095364) (lf 1116992771199778870) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1925227) (lf 7674566185375712411656) (lf 1925227) (lf 1925227)) (node (lf 3482023) (lf 6051252714582900473878) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79174032212100) (lf 3892740107) (lf 8191102050933888303130) (lf 79174032212100)) (node (lf 1433647) (lf 123151745187884) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 139646433149000) (lf 5839167571) (lf 5839167571)) (node (lf 136905708208312) (lf 6493929530858903093260) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 11879456905) (lf 136348502523962) (lf 7305703376888051138596) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 1117021358502264876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275530) (lf 1035947767908483158) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 7674728317161321299980) (lf 3227943) (lf 3227943))) (node (node (lf 10330428900450144256008) (lf 1117012563684425818) (lf 7453340383171314171946) (lf 10330428900450144256008)) (node (lf 14161633475) (lf 1035951066443415604) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 5903624711100845686792) (lf 15369789635) (lf 15369789635)) (node (lf 3244369) (lf 6494019607249497178132) (lf 3244369) (lf 3244369))) (node (node (lf 11476983971) (lf 4832313372) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 9150620988537844842550) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 7969732112650693017622) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 116557292929052) (lf 8191147084731138834454) (lf 1335429)) (node (lf 3691372583) (lf 1026932871938015260) (lf 3691372583) (lf 3691372583)) (node (lf 114912724033677) (lf 1117009263874179130) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958097) (lf 8191183105831576469512) (lf 1958097) (lf 1958097))) (node (node (lf 42334217805837) (lf 128651921014836) (lf 8191327230915257237530) (lf 42334217805837)) (node (lf 16040583343) (lf 123151745237036) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 1144042956669141064) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 6125039685380314759180) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 128652189450312) (lf 7969930278730879074340) (lf 14161240211)) (node (lf 1414164371814629418) (lf 123151745237044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909938767) (lf 9150593986731289870426) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424565) (lf 6051225691885624573972) (lf 3424565) (lf 3424565))) (node (node (lf 18143888187405) (lf 1117019160754192486) (lf 7969876246530466807864) (lf 18143888187405)) (node (lf 1026932878448541828) (lf 1053942375476838454) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 56631493189671) (lf 6789077433839769534472) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539291) (lf 7305766418486741418004) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 136347495137291) (lf 7674737329858134196246) (lf 2483134469)) (node (lf 3288637449) (lf 136347495612444) (lf 3288637449) (lf 3288637449)) (node (lf 7449862223) (lf 1117018059967332410) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 8781541966586139164680) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 100064886964278) (lf 7969786161343779700768) (lf 1433745)) (node (lf 1387139475112869908) (lf 1117004865827602476) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48934106603593) (lf 9371972922318135263308) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 7305649320498383061004) (lf 3244303) (lf 3244303))) (node (node (lf 5838725143) (lf 116557561380948) (lf 7674674288259443916838) (lf 5838725143)) (node (lf 17114325151) (lf 1008918473160097844) (lf 17114325151) (lf 17114325151)) (node (lf 1144037465621479582) (lf 9371981940512506298464) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3350935) (lf 6789122476433113088020) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 125351036813340) (lf 7305793463174249873470) (lf 10805829787)) (node (lf 126457663250566) (lf 954863182332723254) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407143526599) (lf 7453178234893030866952) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359083) (lf 8191291198819703324692) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 123154631229484) (lf 7453205266386399789082) (lf 73735)) (node (lf 95668988559498) (lf 1117019159478976540) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396576851988690042896) (lf 1008922871206674504) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 7231790286609372577804) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 116553870163979) (lf 7231871364596804927524) (lf 5435957261)) (node (lf 105015777091751) (lf 1117012562409111596) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 8486511196778003169364) (lf 6510288969) (lf 6510288969)) (node (lf 3375389) (lf 7453277316283856453644) (lf 3375389) (lf 3375389))) (node (node (lf 5972877321) (lf 128652189450326) (lf 7969930279830390702118) (lf 5972877321)) (node (lf 4765294659) (lf 125351037157428) (lf 4765294659) (lf 4765294659)) (node (lf 123709958062240) (lf 6124949611188743929864) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244363) (lf 7969732111551181389844) (lf 3244363) (lf 3244363))) (node (node (lf 15100813457) (lf 139646432870428) (lf 8191291228506517274698) (lf 15100813457)) (node (lf 1663051) (lf 8634058111277509328950) (lf 1663051) (lf 1663051)) (node (lf 1630363545428901930) (lf 6272631650169745866760) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506547) (lf 6789122477532624715798) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9664798854) (lf 9328721972) (lf 7453277323980437848090) (lf 9664798854)) (node (lf 7449485359) (lf 136347495333932) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 1053962166686400584) (lf 6107586579) (lf 6107586579)) (node (lf 69826438225983) (lf 7674521151578461880332) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14027202705) (lf 139647305891898) (lf 7231952429390097743908) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 100060390408244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287405265141786) (lf 1035951066443415638) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457321) (lf 8781559983183671934988) (lf 3457321) (lf 3457321))) (node (node (lf 1269787) (lf 1053965465221333003) (lf 7010591507102250238000) (lf 1269787)) (node (lf 46734412161093) (lf 1035953265466703924) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 6493920521460625080328) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 7305676346494193844244) (lf 3375445) (lf 3375445))) (node (node (lf 15235113123) (lf 136347495383068) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478226456714) (lf 9372062982216054931510) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503584176538449985582) (lf 7969741112153366380552) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 112159246352395) (lf 7231871356900223533078) (lf 112159246352395) (lf 112159246352395)))))) (node (node (node (node (node (lf 548871) (lf 9328492572) (lf 6494019608349008805910) (lf 548871)) (node (lf 6778429477) (lf 119852807815196) (lf 6778429477) (lf 6778429477)) (node (lf 44535388921869) (lf 123151745351738) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 8191120055436793167880) (lf 16040943823) (lf 16040943823))) (node (node (lf 352267) (lf 9060401204) (lf 7969822186842263846938) (lf 352267)) (node (lf 7449468967) (lf 100061329932332) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1053965465221333064) (lf 14698569875) (lf 14698569875)) (node (lf 140204243271902) (lf 6493947545257412608012) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1812127763) (lf 116557561364552) (lf 8191183121224739258404) (lf 1812127763)) (node (lf 66524279136309) (lf 1008906378532012084) (lf 66524279136309) (lf 66524279136309)) (node (lf 122060489244874) (lf 1053967664244621398) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309867) (lf 6272568606372032331796) (lf 3309867) (lf 3309867))) (node (node (lf 85232590831888008332066826) (lf 1144037459983581280) (lf 7453340386469849055280) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 1117019159478976564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195719848542276) (lf 7453151213295266594824) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539285) (lf 7305703368091958116372) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204363) (lf 9328836636) (lf 7969822184643240591382) (lf 1204363)) (node (lf 1035923583015338118) (lf 1008922871206674460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362968211596) (lf 136347495612474) (lf 114362968211596) (lf 114362968211596)) (node (lf 974947) (lf 7674701293364533772296) (lf 974947) (lf 974947))) (node (node (lf 112709673787525) (lf 136348770959412) (lf 7969732118148251156512) (lf 112709673787525)) (node (lf 1369121227842879504) (lf 112155286896684) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 118761551593620) (lf 1026932871938097228) (lf 118761551593620) (lf 118761551593620)) (node (lf 3514795) (lf 7231844329804901122060) (lf 3514795) (lf 3514795))) (node (node (lf 5704491029) (lf 112159246434380) (lf 7231889380094826070054) (lf 5704491029)) (node (lf 34638576148527) (lf 112155286896692) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658228184424664121374) (lf 9150621008329054142554) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408183) (lf 7010456383720266088468) (lf 3408183) (lf 3408183))) (node (node (lf 1302559) (lf 1144042957541720170) (lf 7969885253729721565240) (lf 1302559)) (node (lf 47833655337027) (lf 100061330079798) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400238163494748198) (lf 7674521149379438624776) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375461) (lf 7453367392674450538516) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 100064886702124) (lf 8191264178321450680342) (lf 10000343173)) (node (lf 1333096279248781320) (lf 1053962166686400540) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 13893198023) (lf 954875276826345544) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 8191327221019652587528) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 1026920779927552054) (lf 8781478929385495396384) (lf 1302663)) (node (lf 34638441930791) (lf 1026937269984591916) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288983) (lf 9372062994310682837068) (lf 6510288983) (lf 6510288983)) (node (lf 3277079) (lf 6789149493632830849036) (lf 3277079) (lf 3277079))) (node (node (lf 100065692762246) (lf 1053958870366240852) (lf 7969849215037097885734) (lf 100065692762246)) (node (lf 1564849) (lf 1144026463994478644) (lf 1564849) (lf 1564849)) (node (lf 53332690018385) (lf 9150639028225121796196) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342661) (lf 7674566191972782178324) (lf 3342661) (lf 3342661))) (node (node (lf 12819095707) (lf 3892740124) (lf 7674737355146901635140) (lf 12819095707)) (node (lf 48933703852103) (lf 9150539923744552026166) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143297191) (lf 6125039683181291503624) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539307) (lf 6789095455934860443670) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1237127) (lf 128652189450284) (lf 6789140494130157486106) (lf 1237127)) (node (lf 26941055131661) (lf 100059182432300) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206735) (lf 1144030862041055304) (lf 15101206735) (lf 15101206735)) (node (lf 2039929) (lf 8191020978444014092300) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 123151745237003) (lf 8781397866791225835556) (lf 5436088337)) (node (lf 135802102669463) (lf 1117015860944044076) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034163412) (lf 9371972926716181774420) (lf 15034163412) (lf 15034163412)) (node (lf 3211553) (lf 7453313345080875483148) (lf 3211553) (lf 3211553))) (node (node (lf 3825377289) (lf 139647305891926) (lf 7453277332776530870314) (lf 3825377289)) (node (lf 13356277955) (lf 1008926169741606964) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 7231754255613330292744) (lf 7181475939) (lf 7181475939)) (node (lf 3391821) (lf 7231871355800711905300) (lf 3391821) (lf 3391821))) (node (node (lf 2886000675) (lf 100061329932316) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 8634085132875273601078) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 7453223270889304653832) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424633) (lf 7969714098252183502870) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 100059182235659) (lf 7969759134248457289750) (lf 286739)) (node (lf 15302172834) (lf 128649974579228) (lf 15302172834) (lf 15302172834)) (node (lf 12248998395249496195084) (lf 136347495497786) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718415) (lf 7969786148149640167432) (lf 17114718415) (lf 17114718415))) (node (node (lf 1400971) (lf 119856096297012) (lf 7453376403172240179226) (lf 1400971)) (node (lf 12819243183) (lf 1116992771199516716) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522516036) (lf 1053967664244621384) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1148553160883421374) (lf 7305604284502109274124) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10403094675) (lf 119856096297032) (lf 7453367401470543560740) (lf 10403094675)) (node (lf 466997) (lf 1116992771199516724) (lf 466997) (lf 466997)) (node (lf 1826911) (lf 1117019159478976598) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 7231799298206673846292) (lf 3457325) (lf 3457325))) (node (node (lf 981871590588432522) (lf 1117018060974129252) (lf 7969930285327948841008) (lf 981871590588432522)) (node (lf 125908377182403) (lf 1144050653250650164) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848296484) (lf 8781316786604770230280) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473751) (lf 8191147083631627206676) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597587) (lf 123151744991243) (lf 7969849206241004863510) (lf 1597587)) (node (lf 3288653861) (lf 1117009263874179100) (lf 3288653861) (lf 3288653861)) (node (lf 6376005711) (lf 1026943867054456890) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 7674728314962298044424) (lf 811059) (lf 811059))) (node (node (lf 112159649513604) (lf 100064886734902) (lf 7453232291282698944544) (lf 112159649513604)) (node (lf 3691421747) (lf 123151745351724) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 8412697194487219961932) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195149) (lf 7969714092754625363980) (lf 3195149) (lf 3195149))) (node (node (lf 116558232961156) (lf 1035940073541779532) (lf 7453277330577507614758) (lf 116558232961156)) (node (lf 11732696719070832476190) (lf 123151745351732) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025195679) (lf 9372063002007264231514) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440955) (lf 7674539170375017906196) (lf 3440955) (lf 3440955))) (node (node (lf 6375612447) (lf 3490021404) (lf 7969903268128231079992) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 1035927976699035702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007335) (lf 5903651732698609958920) (lf 15504007335) (lf 15504007335)) (node (lf 3506533) (lf 7674737328758622568468) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 112159514787884) (lf 6051252716781923729434) (lf 11074117765)) (node (lf 32438747504683) (lf 1035951066443415580) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 1026932871938015304) (lf 16040714439) (lf 16040714439)) (node (lf 8523800663) (lf 5903624713299868942348) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695903) (lf 1116992772206690358) (lf 7674755349754201849888) (lf 1695903)) (node (lf 34638307581975) (lf 1144030862041055276) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 1035944469373567060) (lf 53332287332425) (lf 53332287332425)) (node (lf 3490073) (lf 7010528436916257636364) (lf 3490073) (lf 3490073))) (node (node (lf 1543675913) (lf 1144030862913814612) (lf 7969876236634862157862) (lf 1543675913)) (node (lf 12819243169) (lf 1026937269984591924) (lf 12819243169) (lf 12819243169)) (node (lf 6510288929) (lf 9372063008604333998182) (lf 6510288929) (lf 6510288929)) (node (lf 3293511) (lf 6125057704176870785044) (lf 3293511) (lf 3293511))) (node (node (lf 14966841503) (lf 5771788316) (lf 8191327254005001420868) (lf 14966841503)) (node (lf 44535120437257) (lf 1026920777310191670) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040039) (lf 7231844327605877866504) (lf 2040039) (lf 2040039)) (node (lf 3285391) (lf 7674539171474529533974) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73733) (lf 100064618266676) (lf 6272640667264605274138) (lf 73733)) (node (lf 1351106279510458380) (lf 116553870114860) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101206673) (lf 126450683002952) (lf 15101206673) (lf 15101206673)) (node (lf 16712130777) (lf 6051207673089068548108) (lf 16712130777) (lf 16712130777))) (node (node (lf 11879456909) (lf 126453166161978) (lf 7969759141945038684196) (lf 11879456909)) (node (lf 135802505322663) (lf 1053968763756265516) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354476007636) (lf 9372062998708729348180) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326241) (lf 8781478918390379118604) (lf 3326241) (lf 3326241))) (node (node (lf 5972959241) (lf 1035947767908483083) (lf 7453313361573549899818) (lf 5972959241)) (node (lf 13624729795) (lf 1117012562409111604) (lf 13624729795) (lf 13624729795)) (node (lf 7181459491) (lf 7969624018563054534664) (lf 7181459491) (lf 7181459491)) (node (lf 3539277) (lf 7969741118750436147220) (lf 3539277) (lf 3539277))) (node (node (lf 11476967587) (lf 1035927976698888220) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 9150611981338590085174) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857655943338) (lf 6272640657369000624136) (lf 130857655943338) (lf 130857655943338)) (node (lf 3539321) (lf 6493992586751244533782) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 9060286492) (lf 7453277321781414592534) (lf 1106053)) (node (lf 15302172804) (lf 112155958018076) (lf 15302172804) (lf 15302172804)) (node (lf 114912724082885) (lf 116554004594746) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452495) (lf 7453313342881852227592) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 42334217707533) (lf 125353654517812) (lf 7969903251635556663322) (lf 42334217707533)) (node (lf 16040452267) (lf 116553870164012) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 1117019159478976584) (lf 119311307530437) (lf 119311307530437)) (node (lf 211114689232992) (lf 8191048000041778364428) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 12013723795) (lf 125353654517832) (lf 7674737337554715590692) (lf 12013723795)) (node (lf 16711622839) (lf 116553870164020) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 1144050653250650198) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309873) (lf 7969669061156398088212) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236565) (lf 1053968763756265483) (lf 7305793459875714990136) (lf 18143888236565)) (node (lf 125908377182341) (lf 100061329965110) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909249589412) (lf 6124994647185017716744) (lf 125909249589412) (lf 125909249589412)) (node (lf 3440987) (lf 7674674278363839266836) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 128652189450268) (lf 7674728322658879438870) (lf 872488965)) (node (lf 3288653833) (lf 125351037157404) (lf 3288653833) (lf 3288653833)) (node (lf 7449731147) (lf 1144037459110920250) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7674737322161552801800) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 954863185889493046) (lf 7305703374689027883040) (lf 1187979)) (node (lf 12282388627) (lf 136347495497772) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 9150593979034708475980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326221) (lf 6789140486433576091660) (lf 3326221) (lf 3326221))) (node (node (lf 14228299908) (lf 1117004865827602443) (lf 7231952430489609371686) (lf 14228299908)) (node (lf 12819292319) (lf 136347495497780) (lf 12819292319) (lf 12819292319)) (node (lf 140202699612319) (lf 9371972933313251541088) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211583) (lf 6125039689778361270292) (lf 3211583) (lf 3211583))) (node (node (lf 4228112407) (lf 116553870049308) (lf 8781587028970692018232) (lf 4228112407)) (node (lf 113263053914246) (lf 8265060179407863906358) (lf 113263053914246) (lf 113263053914246)) (node (lf 16577781959) (lf 6789095448238279049224) (lf 16577781959) (lf 16577781959)) (node (lf 3424615) (lf 8191264177221939052564) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221798021) (lf 119852807585799) (lf 7010483408616565243930) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1117018059967332380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 1144026463994478664) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 6493920523659648335884) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 9060286522) (lf 6272640672762163413028) (lf 1140957193)) (node (lf 93696104703966975552176150) (lf 136347495612460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385289) (lf 9150566961834990714964) (lf 5973385289) (lf 5973385289)) (node (lf 3277083) (lf 7969759128750899150860) (lf 3277083) (lf 3277083))) (node (node (lf 3825475607) (lf 123154631229526) (lf 8781541983078813581350) (lf 3825475607)) (node (lf 12416589985) (lf 1144030862041055284) (lf 12416589985) (lf 12416589985)) (node (lf 123710025113761) (lf 5682227753418909384712) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490121) (lf 7231862348601457147924) (lf 3490121) (lf 3490121))) (node (node (lf 53328528777233) (lf 126450682724380) (lf 8191327255104513048646) (lf 53328528777233)) (node (lf 12101460469257547055112) (lf 1144014369366655030) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61030076604459) (lf 7969714090555602108424) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 6125039690877872898070) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79174032212100) (lf 9328607284) (lf 6789167515727921758234) (lf 79174032212100)) (node (lf 3288719403) (lf 125351036878892) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 1008926169741606984) (lf 6107603027) (lf 6107603027)) (node (lf 2089087) (lf 6789077436038792790028) (lf 2089087) (lf 2089087))) (node (node (lf 14026940553) (lf 136347495383051) (lf 7453277329477995986980) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 1144042956669141036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275482) (lf 1117012562409111638) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 7969876222341210996748) (lf 3260711) (lf 3260711))) (node (node (lf 10330573028833030750228) (lf 1144034161448697946) (lf 7674728333653995716650) (lf 10330573028833030750228)) (node (lf 15235375299) (lf 1053965465221333044) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 6051198663690790535176) (lf 15369789603) (lf 15369789603)) (node (lf 3260753) (lf 6789167512429386874900) (lf 3260753) (lf 3260753))) (node (node (lf 12013854883) (lf 123151745237020) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 9371981917422762115126) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324327) (lf 7305658325498614562824) (lf 69826438324327) (lf 69826438324327)) (node (lf 3383707) (lf 8191093041535610290198) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 116553869918219) (lf 7231952421693516349462) (lf 1597573)) (node (lf 6912663591) (lf 1117004865827602460) (lf 6912663591) (lf 6912663591)) (node (lf 114362968260804) (lf 1144030862041055290) (lf 114362968260804) (lf 114362968260804)) (node (lf 1958065) (lf 8781478916191355863048) (lf 1958065) (lf 1958065))) (node (node (lf 80999653353768227677749252) (lf 128649974415371) (lf 6125057710773940551712) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 125351036928044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118761551708356) (lf 1144050653250650184) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227907) (lf 6272613637970259607564) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 136348502523976) (lf 8191327236412815376420) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 125351036928052) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451415) (lf 9371954915616207143002) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473717) (lf 6125012668180596998164) (lf 3473717) (lf 3473717))) (node (node (lf 1279039888305635348) (lf 1144040757645852683) (lf 8191237175415384080440) (lf 1279039888305635348)) (node (lf 1026937276495052932) (lf 1116992771199549494) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808136231) (lf 7010438362724686807048) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162463) (lf 7453340371076686266388) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630618117) (lf 136348770959388) (lf 7969885235038023893014) (lf 4630618117)) (node (lf 3825508361) (lf 139646433148956) (lf 3825508361) (lf 3825508361)) (node (lf 14027448523) (lf 1144039658134208570) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 7674755336560062316552) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 981884783653765174) (lf 7305739403486046912544) (lf 1695889)) (node (lf 11363446580124630417428) (lf 1144026463994478636) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526426882133) (lf 9150621000632472748108) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 7453223273088327909388) (lf 3260687) (lf 3260687))) (node (node (lf 5838921751) (lf 981901276328181844) (lf 7969822193439333613606) (lf 5838921751)) (node (lf 140200551833775) (lf 1026932871938015284) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161129118) (lf 9150639026026098540640) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3547567) (lf 7010483405318030360596) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 128649974349852) (lf 7969876249829001691198) (lf 10805829783)) (node (lf 1035941177349128326) (lf 8043735279319965663286) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 7674539163777948139528) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391851) (lf 8191327227616722354196) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 125353654517804) (lf 7674566195271317061658) (lf 188423)) (node (lf 1053937981793255562) (lf 1144040757645852700) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396644407632502292496) (lf 1026937269984591944) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783975) (lf 7305577262904345001996) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731785) (lf 116557561364538) (lf 7305658340891777351716) (lf 2214731785)) (node (lf 105015777091735) (lf 1144034160575987756) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967257) (lf 8634085149367948017748) (lf 8120967257) (lf 8120967257)) (node (lf 3440925) (lf 7969786150348663422988) (lf 3440925) (lf 3440925))) (node (node (lf 5973155863) (lf 136348502523990) (lf 8191291208715307974694) (lf 5973155863)) (node (lf 5033730115) (lf 126450683002932) (lf 5033730115) (lf 5033730115)) (node (lf 123709957996704) (lf 6272523563778688778248) (lf 123709957996704) (lf 123709957996704)) (node (lf 3260747) (lf 8191093040436098662420) (lf 3260747) (lf 3260747))) (node (node (lf 123156108132496) (lf 100059450884124) (lf 123156108132496) (lf 123156108132496)) (node (lf 50033081294923) (lf 9150566945342316298294) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630361895557480490) (lf 6493992579054663139336) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539315) (lf 7231844335302459260950) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9664798852) (lf 112159514787892) (lf 7231952423892539605018) (lf 9664798852)) (node (lf 3154468903) (lf 139646432870444) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 1117012562409111624) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388959) (lf 7969669056758351577100) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7674638256168252833928) (lf 112159514787912) (lf 7305739405685070168100) (lf 7674638256168252833928)) (node (lf 9076653868811560468630) (lf 918834384642424884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 1053965465221333078) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522857) (lf 5682272796012252938260) (lf 3522857) (lf 3522857))) (node (node (lf 32437673631771) (lf 1053965467436007520) (lf 7305739412282139934768) (lf 32437673631771)) (node (lf 55530505183301) (lf 1053967664244621364) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 6789068426640514777096) (lf 15772442819) (lf 15772442819)) (node (lf 3391829) (lf 7453250299084138692628) (lf 3391829) (lf 3391829))) (node (node (lf 8338730055520019054755) (lf 139646432919580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058123378647646346) (lf 112155286896698) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503584176538181550126) (lf 8191102041038283653128) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 9060401163) (lf 7305658333195195957270) (lf 9060401163) (lf 9060401163)))))))
set_option maxRecDepth 524288 in
private def p36420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d6070805d04f602d4290832ea5fb4d1c9a5808503664d3489791291d9609ec18d826725fa09621dfc06b077d4d3614281b3010a4d349a8c31b03ce4d3e12d92fd8e061fcc39b92fca69b4034702815502b642cc1a9916ea69745148c39349846e38929a3d0731b7a08dc83e534583164b6e96d825aa687181434652dba5b61b5a9a0c2cf202e08dc6d2473b8f461cea99fd181046e385a99ec6370d154cee99d9001059244ea99dc2cf058e408a3b1c73d0ec51b4e3f886d2a673020c06d826b007a027a99bc08d03924c9a99ac1ed26670a6c98ec06926394cc60df80d2a4f303d493c52ada55a096a8f7c08f23dd2a6e22186248d7f1afc05a4a9595360f8454a532f808a480a996c04924054cae0248078a653011403c532781fa4c9622180d2a6474a6405153218c46158203bc143003601da03fc04b00fd4c7e1e4845ca63b16d411346b9810e1c5a34dc0b50d361ae2352c05d01121a94984530580d24c1298dc7d90f694c6605a875b0d754c0e1b093028eb71fcc3ad43fd81220ff298bc2ed068510060488400a62b01a414680d2a6270f3c22d530f8366021498753118886150a987c107059e1c5a983d30708014c3601b80a28d8302d436087a30fa217fa984c42b00ba0d84984530b80ba4c261e483b0a60f009406953058b760ef2361c6c301694c0e2eb83e6a3f7152c8fd53018d7202d297dd2fb01691f663fa87d90c654bfe029812ca5fb0c6c19652fb8d7e1ce63e78738a4ff005405a927f0d394be63d18706a5d7152c97552f780ce07340a247458fc21d1297ac10d24ed1d4639e8750a5e71a4450952f1a4c24ae294cd29901694bbe0f7820ca5db1aec05a5281863602d49408184a5d710bc8fdc0b508c247ec35c52e9811a04040c9528783da4a1a973c05325cb07b4106425586360952971c69519154b8623c851109ed4b7e2888d368e371fd438d472d8fea1cb296ec32525494b6e3e78704a5b3019496bc04700ed4af603292bca5ab1dec39e86b6a5a7095c968c09f259f1c1c3d186b4a59b022c07792a0a5971a445c652c9824a04a451652c78e3e1bf63ea86fc9a8335046a85273a4e60762947c0bb018e4a3a3cac7f50f291f9e3f487e6a58b1b0405a52c38a86110c2b0477f8fea1dfa960c2b105794afe158831ea57b03d494752bb88d2189295cc2b105754ade0e383429a831a546a052b585660ca418f52b381da4a22958c44501a54a5e0759296a4e302ec0609270a55f060c952527780ce072c93b52a585624a92956c0b524fe1c0a380c7f10e014aae024921ea553019407b807ca54f079c2cf82208deb1f8437a471780be02d438b8140a54b0aec92c831e8e571fdc395471b8e360aea357c7f30d5d4a8e2c4927b8c6649ec3d352a1809e02a294fc7f30e054a760d48199253702d405092998d721fc435652978116011405446a58ea202d435286c28d7b1af405a474b8fc21d2a94ac4490a854a4e1b084b107694a4602491fca51f011c03a528d812210fc06946c58fc21b1238bc6c50fc21af2350c0b50d820a9c3508716a51717dc53c5289811649c2943c29900d20b7411252858f9e1b5a941c20719f51b563f986d48d371a6c3b8845ca5031b5493fc7f30d7549ce05a92730dc906460468190a4fb03ac03a46f7821a050a363c6c70f9e1bda93dc7f70fad085e0478216a41f024490746f98d421be293cc04500e91efe3fa87bea4ef0b7c0a152758df202d435086c0842f0a54130420f841e007410b4195811a04540ca52738fe21ae2938c04d015149be05d80bd068549b6034829903da089a935c01f00620832934c04b23e5499e04681948e53182c34446a98d521ca292cd2590e5549960fb81f90c81498e0c1819ea4c31f9492fc7f50e35497632983ab0969496e32e83170ce91c963fb8724a4b31fdc38c525788ee124292ac13f05a9494e157821f05a51f6e3ed8632a4a311b4312524f8dbe1e063f48780a49b1964344524b8cb2183c34446cf9c22380c18d8db68d4f1a9c367479380e6132c6d446ab8d561e4c27a524989ee0c7c3cdc79b0f4a1cca923c48f09ea1df4922c7f70f25490e0c18322a48304fc81f523f89ee18cc3cb87e90fb548f625a923b8efa1e263fb8788a473160c3205237857a48d636f871d8fd21c72919c2ab0552034a918c47909ed160e016802f0b0548be14a825ca45b0a4c12f522b8722107a914c3f3083d489e25e922588ea123a911c01b005e0e6a910c1ef04b9487e032807aa43b044409651f986de47e290dc091088e0dbc2005219821a04b290bc12d005a084a90ac0bf019e077a1dbc06b076d01de07980768e9b1d343e786c68b5b16b42db8640a42707c40f98640a42301ac22383b6a41f1124200520d8cb214e2905c45101a548262219207838614ea902c0f3037e077a901c0f323f91e7e3f8879ea403043409751ff8cb219d203cc06501ea01e28fec06500f147ee3f88770a3f3024422383f8a3e302441b491f08a7b11041dcc06b06ce0ee229cc53d019e14e28fbc1c30aae110c29f51f580ca11041dc51f380ca03dc03b51f1882e10fc1fc51ef852e09828f6c1f504b947ae1f085dc8f531fd43d451e987c213ea0c7c11d031d479e2408483006547960fa82930459478e288847909e9477e261845723bd47868f08ba709b62f328f0c4c509922eaa8efc3ab07a9) (ReplayFast.packedGroup 6 0x4a7c026810d04b607840f2803321c24a8405780f10ff1485e83981b3063603b414092a124231c1439c832ca2b306ec9aa47f9803e45623fbc08326451fd606c929c8fe703a498f46a588661a923f8c28125a1095604382548fd3038c98947e181124c0a3efc285261d1f7603192a68fb710d494947d580a6485a3e9c42d26151f46041930c8f9f014c1064185810a0612051c0830145095e0438256830f02140c3418b810a062a1d8c0630761027e041809e87cb02241f243af80c60eba1dac06307690ece03183b2831302140c4422180c208820a0c05f02810f8e04483e28143020c05040a58106029212dc08704b50f9e04483e684b3021c12c47c98fd21f6a3dbc7e90f6d1e363f4878c8f571fa43d547678fea1d9a385c7f50e151a7e3f0869e8de31f8437847a58fe24c0234cc7f10d311d663f887c88e7f1fc43ac47358e7e1cd2391c73f0e451c4639f87108dff1cfc37f46e38e7e1b8a368c73f0da11e463d287908f0b1e943c2476d8f4a1db23abc7a50ead1b863d286e08f871f543e147b98faa1ee23b5c7d50ed51d563ea87548f5b1f543d646a38fee1a8a3dec7f70f791ece3fb87b28e7b1cf43e9477b8e7a1dea3a3c73d0e8d1e8e3d187d08f431f3c3d046eb8f9e1baa34ec7f30d391d0e3f987428d2f1fe434b46338fbe18ca3ebc7dd0c651a8e3eb8632802b1a8c00a469f8d3e005234ec69d00291a6634c8014a3db0c6c0d98281065947960d49366a2eb11049824edd811e48b2383c08f245d1c0e029921c8db3023c91043f981220fe2057c08b015d0896034822487f702441fd43ff81220ffa116c069045908a60348228844f01a4113422b80d208aa12ec08f04b9097e047825e84c3023c13043bd811e47b2131c08f04c5052e033814a80fb019403e40ab811602aa056c08b015905160338144831f02340c7418d811a06320c9c08d03250eee03583ba828f01ac1de414386de484205ac0f7252101ee025920280eb01a48f24045816a01d48a29187211645d413c808503ce01ec86480e5008a3bcc133819904ae1c1c3d186b5013e00d401b921f1c49011603d90c9008a38940b08f9f021a019c938814280f745d40f3908b010a461c13c86f71f3e4a3c77980db04ce00ec0cd92d280eb02d403a934f028e41f489791671dba02140d982850636079c12d87070f461b6403d927d21724d9c9b08f88828f4da40a39073046e36f20a3c703028e4d94702414784f6019c0f39345028d4b6e13d8dd325b635aa381c08504f644a46fc90af1d960c6c0708199006e099c3815369837e052603381488def06fc03386f6a69f02d49a7907d225e459c04281b306360a140f3825b0e0e1e8c36c928f21724d9c9a98f88a6cf0214082819703094d3e03a80b5269e38149479365a16605849b08f7ea6c715fc0195361821a4d7e0338146a6bb09c49adc71f0e1f1f54387534f80ea02d49a7935d26b636f482e81611e5a4d4e0869352a6b7019c9b0935b26bd4d8613d81e7020a4b440cb82371ba54d7e11b8d86a6bb019c6fc90af02c23dac9adc10d028d4d3e05a928f837e019c0a1801b26ad02a69648b2080ef022c0544075816a019c03a907d225e459c04281b306360a140f3825b0e0e1e8c36c80451dba01ec93e90b903324b4408280771f1149f603381bf028501ee0428101021a06140cd8f8880eb02d493e807500f6012411790ec80f7019c03d4077a51e050a03ac06700ee011403a822f20d6012403d52db81b6099c0cc92da80eb09ec0f3934500ce08bc0a180bb251e01d497e804925a204147ac53458202043496892fda5fa06640cb8e60a5fb3aac0cd8f44a5b7021c18d825b0e0e1e8c35a92d10006027a968c08703660c6c96d8184a4fb09ec8949073010e06cc18d8077215e03940228ecb04ce066412c87070f461ad436c92fc808b0114033927c80ef019c0df80768e074b4412c40b5816a1c0c8a29187211645d413c808503ce4d1486480e5252e3bcc133819904ae1c1c3d186b5013e00d490f5345845e4d06996910a8e071c0c83e912f22ce405c96bc08503660c6c14281e7059e4d3a381d29725ae1c0c7f9c22f255643b2381c27b010e079c3818fcd1cf606cc18d80db04ce096c38387a30d6a1b647f98fe303324bf604f800303093fce996822f1fe51c0e0f3808704f64bf474880db04ce095c38187f30e260a9a97ec2cf036e079c043827b06364d3a96bc27b00ca44a483990011d96021c0d9831b020e099c12c87070f461b640c28199033642bc96b8f6aa413155c90440b5a5fa02d4712902d02aa053c86492b31f3d4566018802f042a48ac09a46d78ee2117a35dc085268902d697e9341225e44a46fc90732002021c18d81b3020e1b5c0c580b502aa42ba05ac08704f603b495080b522b2456a05ac7030fe61cdc35d80b4a543021c045825b03ca4a8487046d78636021c13d86d70f9e1c1412d81e103ca4384027820ca6b3013c9abc08b01da02a28acc15d269645629aad2fb0e2e050429086c90e760cca97dc51f0a3a4bec199535182aa053c85792b31ed54d0697e934126a14d4e026812ca6a34d446de8fcd02aa41740a792b31e594d46142808503664d448b3934d846e38129a5c1c30aaa077a9a3c6350be14bf69a592fd268244bc8948df920e63b2c13d80870636038413382590e061fcc389827b054d)) (q (ReplayFast.packedGroup 6 0x4d1407780769eb33d647f181611e253d660a781551e893bee822843120913bce7cf8fb91f6e06cc21e92ac9d5710bc7db4701a08a10bc82346f79bf2079c01a86f70e0236f46e982fd1b7a188c71f8eab1c4a3bcc70b815725b63692779ce3f1d560d2c7124eab8352079c03092ad085e390c96b8da51c83043497b47f1859e47b217ecdd31b0e4dd40b1900105f91c0601a80f51bf23fcc13f870126564174796906b26523a440ce91668e034cac13f81e70e024a5c97e87f122ce3d64852816322011fc67308ee702c63aaa380d32b00ca49e497e87f106963bea37bcdf904fe079c01a8e410dee1c047798dbca0030d2c70b4ef386ae0d3c75f47018e023cb41ab908302a205ac7e690970ab24812720c0351bf209fc0f38e410def4b6437b8dbc9d7f385c13f81e7201a389237bc34f0dee3892720c0351bf2079c0308ebf06ae3bcc6de8d871c2e05ac72080f92696390c1a781b5085e4ab47124ef3806a37e41ab932b1de6420c7bfc23120d53bce01a8df90e030d5c9959297069e09fc9bb8f7f1de61c048854f7f83ce4d3411893509df73bcc8b3910a8fe31fc49a8810522ce398275fc1e71c7e42547da932f069e3bec7bf91c29bf300d483990f71bf2017489490af02da037c0b0815522763dac800810d25ea4bdc8a2915b1d7e10a421c915126be0edc16dc2db05ce43861b983710c813afe85781a9255a003c0f2928121c24b3475f5129806a43dc6fc91291ed64de489d815b20024dfe0869341837e0512894c16722514a06043828125014ab6043828106364ab287bc03501ea3fcc01a932b21c2079407a90731ed6041487b90af02c605340cb913b20021fc49a09144a1ef00d499590e11ed641cc0f292971d963dfc87b537d88820efa9bdc7c90f2e13d29bcc35700690bf671282fd1b0d4dde7ac82311f294dd66c381971ba54dce3078686a6e31db4390536f889a0efa867c623219d4db621787a4a6d7009c0a5536780a64d963e79355805a04b275fd2fd1d7e39ec0cc8fe2a30f1dec2304ebfa30e3afc0cc90a4a69b4d3477353519d7e3dfc7ac534f839a052a9a6cf7f1f29185630a8686a6931ad41085341a4ee4cee00d91fca66318142f746f78636096c38287390ded4c7e0339330a60706cc0d490c8a01b0c6c0d982c7201946060688470a25f0d5401a46f786ae47b416286f7267544a61ab913aa1ef0d3c8a250b9851e073c9935017839e44a27c4c54d08b538361ae83ae808b181c0694035808a4c0c01a918121ee38340b6815b02ce42e480b93411f1143de8c0912f04624aac87b47018336459a01ad3030e0200d498f534183820db21b5c36b073d4cfe0e58144a63f08d48b7520b85e20bac3205129853a482a3fcc44d028d1ad62b985f0806b1c04981933f0e02079c13c931f04ce4c0c35a819922521fe401a8235243e385a98fc70126064c7c99fc23521054c7e98180450d6a4c7c773815702c639ec96d8e60a63f1ad49818045252e4c7c0b0816d02aa3e5496d9022a64711341db531f9c2e055c0b18da525b6361a8b3c26922cd1fe601b80d70ff14c4e158831ca61f102c050512981ca066413387f88e0341cc3809128a61b0e74985c03104254c1622083b6a6070d1402253018ba2083a94ec03107394a3e2588140a4e31cd431945fd8f4617f235ac70103ce09dc022822f046a08dc93893011d56374c85290c104ce036c024825725f21ad4947929ca60308d40f3930125b20d3499f530184ee0d347738f9504ce036c0cd803b0ff149c611b9271069a08d4997933ea5a74b4c7a2815b1fc64b6e0e5836ca5a7053c0b38fe321824b4616f92cf839605221dcc44f07714a9e35187188daf1e9436b52a186ba0ec294eceab25fa3d1401d809ea4e34a5c6e941f3841a07cc2f8522f8ee2116a380c0450e0242bc9388df9048248bc89d52938b2a0e7a947c7d50e0604b42c981130c820b843388318a4e3039413b92971d96099c0cc916725564382917c1611ed64bd40aa9000a43b1654107521181e210740555167807a07943fcc09f259e095a380c277008a1fe4765826701b61c046fc8241069a44ea380c0f325b23dac0cd803b013e1ab4380825703ca4a44870436d821a05121b5c36d06d6190283ec1b50f491fe694b8df9047a4d6487042598e4a1c62022c045058a09643fc907ca01b484412d4ff3808e47f27bfc19b05f91fe612c921d0ff242cc11790ed1fe638140aa81611efe40323fcd21d04b209e43fc81e722ce4a7c389922f20ba3a4406c8267054d48be12c8045058a079c13c87f922ce08dc11787050e72487491792db1c4948be8f692ab2215459e12b916704ce3a4290ec259243a08bc11b90ed265a3812916c0fb08e1488623b837d091d3dfe8c38f7ea43b09643fc8045058a4874117823720d64cb46de521d83ce09e48b387050e7208bc11b91ed268238928c3c10d25fd459e12d82570636099c77947f984b201143fc82c520fb461c83e9167065b0c6c14081e706591fe694b82590ff24d3290bc0f100ed1fe612c9297008a4d240f38279058a08dc6de831b065b47b412d929f0e6d0bf608287f085eb0bd431c82fc84b301141629073228a44a4897831b05020cb4765826704b21c1439c91ec865b41cc8a281b322520a0418d8045058a022c94b8df926a240040339217215e0cb40b087371ed6) (q (ReplayFast.packedGroup 6 0x4e8612983230bb64e7e3e18730a73b1eb42c3539b840a256a9ccc08b011e02347429053033a3c829cbc8cd0652269a9cac977065222fa9c9c5670b114e460c18970a70f02440479330a0af022c0468ea59d4a415a9c2c30b062221ca752d3851e7e066c7525057a70e415a9c7c08b011a4154744819d1e494e3612c82d4a7171a4446a4e93833a065c74953898c0a18929c3cf27033a3a2a9c2c1970332396a9c1c19b1d5d4e0614981f5044d4de61469350a6ef189c31684b4a6eb07ec0fe8640a6c7021c13b92c4a6a307b4113534d8aaa15029a2c43706c2167c1da532f811210d43d2532981b603946ac532581f24c6e0e080d2a60714248f852fd81f24bd60e180d2a5b73e5c1e78f90a5b3113c0a352d785161b62969c5670b194af620384051cb94ade732815d1c954a0613c827d1ee549e627983e2a0730f4c1e790389de7099c779520580a604ca8e2d2850d660282897c08f052a034a823c103020e39324cfc6630c81095e13b81e504ca095a4cdc1c5022a052a430c44710c1262607780aa92f744fc164900492b715942c4494588ea12ec248491b8f661e9a41ac565254504de087818c826304dc00d8130874720d4897899b010a020c1d189450ba2246c4c4838112b6049c91384fda49e068a1d1d12f133613f44cf869312f6138c1d1496f88fe127a476c2970db12266271915890c30dbc1df43a3874625bc090891b10c218dc24f895b128a11d425e904709212186090912f1336020c043867506022264476871f0e1e2184847c20304e123b696088ec87470e8c43049318b0e1dbe3d587c08747246c4b7837907461dbc4a29047211d1dbe1bc81210722262444c8083010e0824138870d0e3a1eac160862f0b190e8e4b7893106f2022404184130ede1b8c09080850106068c41a43998732007c1d151c381e202aa8b3c05108360da41cd515b8e460aea4b7c91b12de25144ad8475097a411c248883502562262823d0470f05423e913895a92df1284847896ea2b311fc25051518efe1ea42c3862d091d451623f84a4a25f13f4348899ea2530e442cb510ba4b24b0287bc7810e5d43462b985eaa19f0fcc28350c98a2613e24b7c085011211cc23f896ea1831d0c3b950b38aee15d401950af88fe141a84dc6350b2d13f627e908fa08e1e624b7c4fb12dd40b60e3818c932f184406947c58c22183c0ee80d28ecb0d242af44fd932e25ec27e88350f8a40b4346909b215e1d94395908ea137157c1a786248f8b265c4bd84fd0f8a1db485787c70dc60214041909b0abd42be044808308a611a4208893089fb0214044850f0a5a25bc4ad847909f9429609581a2a13707440d050998e561b7284bc2950db1423e0428087064a0c84476506b8ed61e624cbd06b010a021c84789970c0a1a2419288ed0642411c398508f810a021c84787c70e6a23b444c909585620c8a847c695133641cc2e88988a11707bc12f50738112021c824506b8cb21a544cd505d888611bc069502d8112021c2fa86052059411e8238860a093159c2ef5047810e020c387827104062262816c5dd132d408e14a92b6a01b022c07680d2a003006c1064fcd86ce0eda7dcd31b0b490cce18d83329f2b0ff42008369084d3dfe02982129e5b0b6c7e94efd8d5e1d2277dc1c301f64c923a6c05f09621f6c3a681409df315e42f54ef381b6102401f87f69d7f3bf42cf8ef89d5707146fcc11503191406280818e8fe303d403f47018b2a0e7237bc10f0d7706f40c645c386ce4c8a196c0dd007e102c05142db831a064408e8506806b00d416d82fd1c0a0d54859816d06a245ba17ec0f500f90b6e01a82db05fa037c0718355219d0bf616d8035065a0bf46de905d00ca036493c8e9085fb0cb416d8df9006a0bf406a92bd1ba603649448d6a85fb079c17e80d500f90cb69bc8df9006a0cb46de908326563dfa196d37905b603546fc8035069e01f475f42db9bf209fc0f38061010e00d437b912f065a41740b6816102aa420c7968fcd021a4bd497b908b213206b42e1909505b6423c21c92c50df24be43d1825b0d760ca4310909b0b3e180235dc27f0fba188484d42dba6be0b6c98245c382da420c0b08f2d02aa3f3497a908b035a043497b909904fe01840438700865b44bc01a8df90dee188c19645218b024d8a196c32d1d5614840e585c28a430cb4290836d0d75170e3f885c29d5705b496946bb8d7605b43f8c1550696408a35dcfe302b6170e1a590c0865b148413f8061010e4c0c35d85c3021a073419691c321924714380c42f0a961e943b8807308c10cb619682c526bd170e98181e700c23bcc956870102aa187c77d45bd8b7a170c320470183ce09fc18d825b0e0a1ce43f88fe28d770db4981827f03ce01840438ef306364ab47558701020e055416786bb22b24342755cef326063aaa7acc6770a853bce864815520593aae13f81e700c20c6c956825b08521c14942873923da0cbc16786771fc6150c278818b03121434080819908fe04bc0268e7a8a4301840f3827f1f2a3d641a5930320023aac18d92ad1f72096c0e687050e720cbc29086211de53e567ca816702c243027cacf4502da3e52755cf592606400418d92ad1f72096c0e687050e720cbc7558521820a058435d852121a13aae7558fb4a0033e7c0b090c89f730c6c12d87050e7247b4162814b0036) (ReplayFast.packedGroup 6 0x25e1be8457211a40dc8bb91c71dea06c4083805f049e09441d383a90136025c93f4811818a030c01580190052214442785d10b9e217c1d0822510c60efc4268383043e0eac8a541f3826a23440f988c1102222fc47088b7108e00ac00c808f00521a4c46a9387119a174412988c7116621761cf821110370e0410290ea902320440c188c109e2211c06280c10122022c00c808f0052023429d88bd0a2241ec74b825304d223349a4906c83e704d4468884702ea4dac06280c1012200ac0468811103613c40c188bd03e6138c33a865b0cb20efc46a85430a3e3cb484e84ad212507ce45b88110306211c05b8027003202340f9812f23fa049c6b9815b1dfd206e4088175018a030404880270032023c04688bf11c2237c285850d0c6e18ec33a934d025e17c4447413590ba1a5409a88111182206c45f88df2715206e0c1808b011e023434888d5270e23341298e85013a3cec45a41f38122022c00c808f011a41dc744825304d223340f99066826b05d442e8695026a206c470869110ee224c4c3938712fd224e348808b011a3cec43f809d278a4e14744487f92664e1c49d4877811e023412993cb10ee21fc18390771e763cfa43fcf3b10fd21de4b58183278504d69b5817510ba1a540138019011e45bc34893d110ee261c9c3897f04a604d4449812b060e3dda43bc69102ea4dac048808d10ee237c285850d12ce4f3e2878473247521de3488f3b10ee25dc49d8183279d21de9c393d3279e21dc12993caa7a7023c0468f3f061624cc1299076a79f030c0458029011a02749e753d18d22030c0458029011a25044a78f3b11be249449f809d03064f3e11293c8a79b024404786b5011600ac00c9390a2df05d440dc8310d22210c79d88df103620ac8b79387106d45be048808f04a60f84185916ea797022c047809d06163b329e4ce891cd60b2c74153c5830621dc9c38976a787023c0468253061641da9e0c7d70f0a123a4a1c9470d6a250a42ec84702ea4f0418588070d2a4f0c42e50839e7a3c940cc8e5890bb1a5442e884f0d2221b4841818311be2162841c091011600ac00c808d1d12420c204839b20fd4f0e79d885ca783211c0ba936b11c22164046830d100e060c7e3813f10a94e461cf8424a0af17d4344488b9116415c18d9390a77f16249dbc7ad0e3d4ea6157812505794e6615782bc8d8310dc36053979e6a06647285391811602349d49056a1e706747e04edb84d2099476d4f3f9036060c4954eb99d72099c879417582ea0c6279dc09101163a7e23484229d0f08149c9488f9116094c44748df81220234296850a911f030c0608091011a25c4285852d06864e5c82b488b811e4e64445819903363ce2445d3990116023c72a81971d3d21f6045808f011a060c04e93ad1d0e09947424877a72220da439c47709221e143f6c7ed0cd920562b382530bb520361f084f482eb4dac0ba880d102a21dc092887290ef006405b91fd11c2049443b888f030621f409f888a90fb02346c8807310f9205600c80b723fa204479d8827027e1e4c40c480d804e0064096830126d6023c04688df1022205440682b3057a1c64392882705663cfa79dc8e11056031406084e31032209c29d883100e604fc2888daa91c3024404693aa91bf237c0138019025a030c0148225016e47f49b5808b011a3cec470813f1e0a35c49e2823706ae3c2279dc8df004e006409680c30052089405b91fd26d60304045808f011a4edc09f93bf03be3cec0ea8956a77f237c0ba8027003204b444c93c091bf05d40138019025a02dc8fe830126d6022c047808d115e21cc9db82b1057a1c8435386e111be4efc0ea81551182138c6c553bf82f601cc45948df897205648ac819f030622fa0bac30111be05d44578873116e0ac415e87210f0a4ee445e53b7a7864f141a68f0c91bf237c09381251109237e4068129104105d60ba8027003204b4180936b011e023446f888505660af438c8725127a3cfe32b813f27860b520bac027003204b40618029044a02dc8fe830126d6023c04693b7102a203415982bd0e321c84392878502ea3cec79f8d71027e209a79fc2b302aa05bc9e182d50c52124279dcf371aea3c0416782371e7e0d2c79d417585660c0440682bd0e421a9c0138019025a02dc8fe81d1069a05d40398818a76f009c00c812d018600a411280b723fa0c049b593b710ee0abc15e87210d4e4efc0e8834d02ea01cc46c417582ea36041678d78a77f022c04693c5027e23829dbc027003204b40618029044a0c049b593b7277d4f1e0ea8f48a78b3bfc72581991e014f069b58301018600a411293bf8566023c04693c1057a1c649df93c3027e0b3c4a881831e3d4f0e783831b1dfd4f06046888f1116060c09f8efea77f0acc392872b063e060c4a893bd8cae49529dbc027003204b406180b723fa0c049b580c101220234285850d0a1e11cc9db852d06860acc91d888b12ce0af419487211e1a36043c2815d09214ede0138019025a030405b81df276e4eee91d8956a77311d42608490a76f134c0ea86731e9148ee32b813f0982049c25b923b09214ed61f090eca76712449d8c2bd275f1c8c3c353ad8116023c0468e8120c6099c83253ab88fe14329d4d3a3059e3bfc7e0819d1cd54dae060936aa74f143c34553a58b5619029d1c08b011a414478f819d1d05)))) (q (q (ReplayFast.packedGroup 6 0x165a447c1dd08d6157a445c17d07ba142a3ccc7c30f3122067ca842290ff1ef438c48778e461fbc336481d903a04940948a28903b27540938b4e901321dc4048129103921de09381251101219e0338145004e034a431c069044e00a4069485d8566060c91f41f3813a07ca42cc60b10ab197c3434851808e487a427c381092a1e0c3c387ad0e46163431782be9097159c2c348478c5218ac9d948378cc20ce4345483386fe161a418c47f0aae156428486f722b120860e0912e90370e048a848118ae61ad447685ea8ff70fcc21246c18eda1eba2f9c5671262176210ec5670f4e1ef42ec41f3834a493c249417580a202ba09ad1a11c3e0f148d5409b9be644dc1e29138812f159c04ac5890103456c3d8403582ea00d404a88f9109622bc9b580c3016e022c00c8029044a0c2c04b821d043e23bc8fe85cb11d608441028de11d6e035c7f8808d20ce024488088ef0ff622bc06180c101020b3c87d8343036219dc30586c12211025e425809101160064047802922463b1c89d826704d244ac86d862304221654210913d226e101446d4095806a212c4578175003200a404d85cf11de17444758211040a087c18490da806b05d49b581f3012a04d404d803510aa17cc33a885d012e219a2f9c8070122009c00c808d09c604bc4288475024e04fc91d8eff1e26143c279850b10b1025e2ea936b018a030c060865b0cb2218c30d834310da17dc1949031232a0b2c8a4403582ea026c9b580c30182023c01a8827012e20dc12988110cea19641a18843065217ca408c0b7004e006404784e3025e47f409f8f072012059c6cc4097904e02dc048802b004e006404786b510ba20cc33a84e3104204bc40c91fd073e04fc1c08f0f1b42059c80f403582ea026c9b580c501860304046809709e2060c01a86750cb221741a185431022206c129895d0a3e269a40dc08f011a41dc83782c720f100d6046808b279202740138019011e138c09788310ab2155440880350a2a24cc4948253027e3f1228ac0910116108a01ac0b7003247f4048802b011e02342ea86b5279a00d41cf8929027e145204bc17501364dac04b881b04a6211c42e867509c64f34427485d8122023c9a3484fa6d6022c0138019025e213c4a8893f12560274093813f1c95213e9b580c30182024404688df0a160d0c2aa888a908f0244046897112ba2384285850d279e251a04bc329108e025c048808d11be142c2868967279e253a423c8e109c647fc9ca4097864a026c9ca8659012e19d42aa868a9037026c159936b01860304047831d0e5e1e042f983430cb2237c33a895109c624fc400c127277117ce892900b059645aa09ac09503e604d40ba886b107e3cec9b580c301820244045808f0052023449c809d1002094c4d186b5103625d40c193c91d1239ac11682c90af23a2c2f986130685206e4c9893901860304045802b0032238446f894d07420d0c4d6838306523bc2400d36b01860304045808f011a3b347428e7303060b244ba8ecf11be0d0a04ac1350122022c047809510d620044708975103624e442389a304a60f84769809d107d211e09a809502ea07cc400881b11c225d4435883f12724dac06180c10116023404e81831cd63a24164938706863a2a40dc8e112ea21ac048808b0032023c014881b13461ad42f789930846188441f88a7042a060c10493ac903721ac12988e112ea21ac048808b0032023c014808d084a0e4441f88a7042a264c0c1820920c5200609a8095100207cc0ba80910116206c211482b864a1ca632f8728903721ac0618091011e00a4311861d0bde268c1298225016e006404791fd1036172c4ce821f224644841208dee903724844a6886b00560064047802910ba264a400d36b02ea04d40f98095127225344c180c5018602dc0158019005224841cd8471044a115c1be914d206e0b2c8cd43a7840a163a04ac801012a05d404d81f326d60e9c470881b104d0e9e04a8827012a0e9c0f9481b818a030404689510a76206a1d3c17501364dac045802b0032215449e890b074e24a404e837d073639e477182cb1d912006048808d0a1e142c04a81f302ea4dac400895101360244046808f006a13cc4154831811a022c9e493a3271e0b2c8798efe9057030405b8019011a255c41381df23fa0754427905505964142400c0c1016e023c046895110aa255c41381df04a6060c0ea90528a2b022c0468251125623fc2798d911f9e0f3c7e4425184a239f42028e7884a3101c2049036812f009c00c812d1115025606280c1012e14ec0f9817526d602dc0158019011a0edc8fe81df108e04fc4278095106214444154095836a02440458081011e060c0c08859100225ac28a81d51fb239b47f18fe1049e094404a809910bf0d8493f484f9f8e3f040b68d90908f04fc8148fe902da36aa40dc183102342247e982cb20e9026e06180290449025e0f9936b018a0304048808d11c2142c28685410a1e11cc33b83a710220e9c06280b70122022c0158019011e11c41cd8097104225044928907013a115c76a8ef504a60dfc4a14097874e025c04d43a78122022c01580190ba24e4204dd3bb1061025e01580190736023c014809711fe174443f892d0422094c40d4097818a02dc0458081005600640478029011a0edc238839b012e206404e85d1122e08441c182051d75) (ReplayFast.packedGroup 6 0x3e123b0c4030c46105c20e88651cd61d82432c0691ec621947294f3983564142432c0691ee63dac064802304ba17bc7b082670bae21923b0c0670ec23c6c0aa8f4c8ec3019c3b08f4502aa3c4a3b0c59f050e10ec064806700460d843b085d50bae097c78381551e713aa61e2919a9d1f009400b92928aa3154482d819b1d5115460ce81971d1d1156735903107a61154437806b09da1544865505380d6019c7f0814f1e8541061f985eaa06301ac22a8065018e02e42a881df1ba13f3e98c83e29c67125c272445587820f2443780cb018e019422a8e331f9e14ec23f896709493f3e03283c107920f1c2778e30925f0d841f1445590de1154277892e9f93031c0109266925f009400b8455073e16542e583c9078e21bc03290311bd63f2403280691bfa24bc82086851f9e1a544cc504180d201946fe86890c3e08bc7074455878e032c0638455206214ec7e2d15912cf008400b812c925f01a40328dfd00ce36a4330867f0cbe1a0c7e789671c51115624e8455079221bc3fe4927924e0eac49747fd818e02e40328021002e0d4c03b818d0ffa36be6ab8d751aa606646b94d579aae35640cd8dae9aaf06740cb8d568ffb1a5441d44598412163a22ac3c10792115422b8459018e02e4034806700ca016c01080171be63674709849d1afe1ff47e28077031a358c6db803b033602840d892988ffb019404180890ffa358c20d8e169f8b0a1c13c8e1f0c3e382279fc8c91c293b563d4878a9d9f15942c348c987920f3c8cb486f90de008400b8673119204cc73589409d77019c0328e1302a236824c1c06b13060f2474bc3cf1f49260e035806512a336141e08d829283019c0328e96919321bc33988c9127e250406580c70a82260c4a8806700ca0f241e08e1d1b5638cc0a8849d1b1923264378673128201ac0338ebb11923b3c1e483cf1daa059c0ad8f11093a40ca76ac06b00ce40848cb814f093a3e4a767c86f0ce622c4484813f1d9e244406380b900ce077c40b81d51fb923264378673018e02e4034806700ca23246f98d9702ae077c6e348c9919222c479f8908919321bc339806b00ca3b5479f85cf11920eac4a68e149e7f04fc79f4ed58b9e3b5279fc86f0ce6019c03283091b393b3e18488b09d77139c4374967859e23224a8c06b00ce01948d48e3b02b64102461c3c9235121be2e8886f1de201a400b80231d76084c46189671e7e4392461c233046e3f141ab90f890df414c77880651c8e3b3c92d806900ca37f40338da9002e008c4a882131bd608bc707834b1c520b3c43782071185414e0328ef1128201a400b802320623b3c7e480731bfa17441098deb045e383c1a5861f249940c603580651c8e0f248eb502982aa432a7f5c4ad1fd5409686f823d2259407e035806900ca0f1c1e98df6a0174a9c15d4fe9840e3f4a7f1c2bd276e161a4a8c5cd12a13f6611782331c1d3f4e040895a9f9f01ac0328e490b3e38e27e4c0cb018e15027e3c6231b913f1603380651f833fd46f58155214d3d2e11b81691ea537fe6cd81531af9259e034806700ca37f48028155216125066ff896700d2019c0328017004625047788dfd200a174410990e502aa42c479fc357047a44c2796c2af040e15944ad865524f525064a08ef19de2254c26e89089de3131c26589109283259c032801700463bc472286231c1e08bc4a08dea9de337fc4b38ef100ce412c11b918f06ae05548694ef192ce3bc277ac623046e406a778c017004608343118237046643e26ffc96700d601a403380651d9e3bc47238e1d1b5637fc71d82cb095a22e432e86749de3259c7678ef100d208e4120915f0c4644ca778c06700d601a48dc91a92052450425686750cb6197476ac959043e22e2767c0cb018e3b3a75dc0cb018e019c75d8ed51de2057476790289de33b5406580c71d9e46e276acebb0196031c033815b02e64134767c6750cb2150275dc0cb018e019c03286750cb215047238e1d02be36aa6eccd9302be372a4b3c0cb018e259c2a08dd89d2f39f474b8ebb1afe3b260ab8d709d77019c0328163029a367274bc0671cfa01946c98d7502a2372a745c021002e04ba73ece7d02da05540b08f0a9cfb39f479e815b1e0139f60a781671fb939e611086c7028139b60b3814f2049376633980671cd63764736902902aa4312736c15b02da3fa2735c0c70172077a6ecc06700ca38746d581571bb126b60a781551e95269e03380651b5637640a68d8c93273874814814f1f35261e4b1869312a5260e4918693122125fe0aa81611e29259e339896692e304a496087210f0a4ee24b5d3af2581259e4a784e70cb2032c06380b90042005c2e8896708e21874343853b08fe04b40c684a5082e14324b3c0651c3201a489e8017004608cc108910292bb36746e5814d1afd255e11b823321e12546458821f1231253e49f894d86120c3c43749479c2a08dc8bf4943802e008c10949418ba2084a49fc06900ce0ce417a493d82522512499c01d044924c631d863f03fd24b60e2814492570d741e183ae9253012c90f4925889e0efa477c299262d23b620d88eb86d20fe246dc1050336061a46ac6610d11231e13e80db0d792306089847f025d22fe93282248ec30f942fd87a30ec122f6279818a916f06c40838140916b017c0dc92c491670ddc32048af84fe0882449c39700a6)) (q (ReplayFast.packedGroup 6 0x3dae064802304bd3da610685969eb7020c04380c900ca008c2ce825d1abd3c560ce81971d293aee008814f0022054c75d4f0f8c6e18fc17f4ebb802239b4032814d06a6375a736c01100ca39b475d814f02a6386a75dce6d03d2019c0328d9d0796409a736c0110242250403281e900ce3aec6ce83c91de239b275dc011029e3c3c0328011024225040f48ebb07823bc470c4f0f80ca00440a78121128207ac6f080691be60d541178e089d1f024c212482da37646c42eb917283d30044035806703d220b40a790209ba3005c9084d8f84d6027a416c3530022363c0f4812120a5115622a819d1059373e11990f49b1f07a40b0801088ab152c22a4953833a036405042d186a61582166c0c7004206320f4c06500d600440338da31c2a05341a98dd0826b18ec2524011859a0b44008810b8ce613b2008c95303d2042c008806b00d2019c032805b1c2a37cc6ce8e13087206e4258835d0c3a188c09a8e090b3e0ed43a88f0f1d1d254e08581e912a512ce03580651b9e37541e08dd085a307a408582cd002201ac03284b31b1e01944a985591f8e019403389530ab2364c2588d751ed61674168495392ce254a787c08304f2036c3614e8f8b3a358a259c1e900d601942598d8f92ce3612259c01103d212ca4c1c06700ca36844acc3c11b4d254e03289831b1112ce03380650966259c6b844b3896623b600b8023041912ce258850f03a2157c00b84b310a711a48e144b383a2157c168862300ca259c6be42d18966214a0f4c1e9059a0b444a9855911da01ac4ac495383d2254c0358e6b12b3259c7a1495383d223b6035806712ce1ff60aa8f1085a30b441e781e900d6259c7d7476184d6028a168c10b03d201ac4b38fa483d30f241e2810b059a259c0338fa91e1e1d842ac81551e81042e03982cd12a619cc2768017004a07a4032839b093a042c008850f00ce35c4258895906a6157a0f4c2cd05a207a220ec06700ca06bc0dc8d9283d307a420e80650ffa11a46c447fd92a607a43fe841c918f055472747fd86a211a43fe8f8a883b07a4032810b06f20044033841d096235c43b08f14883b07a4008810b12a60de4034841d0ec23db41a882371f151ff603482371ed91076032843900ce36246b887fd082e10740dc8d871aa601940348d7900b618743118d8f1afa4d143a588c68ffb020c0448d530836361a0f4c10b0792254c032801100ce35c4258840308721ff403281e900ce35c40dc80cb00b60d4c6ba80e708be1dc43cf932f0f4a14946c3808309e223b46a947fd859a254c08583c90ce61ff2085c9531d1e01ac0328d8500ce3c441a9810a9e7b1dec22f4e8f85a20b32745c7871adb1c8c161495380ca0b344a982d11afd254e6b689531d1535b64a980691eca3a3c1198f5492a7254c166849d1ada3cf4778c5591cd535b60338f0b00ca05546bf4953859a01ac0328953093a263e6bf8f9307923e5a4a9c2cd12a60b447cb495392a601941e48e8b1afd254e166806b05a23e4a2d0c5a11c2a0f448cb45a187960f0c70945479b163ec41e28faa859b00440348065004616846b6898f059a151c4a98e0f1c8a37f41e08e311e9a08bc6f549538a1e156c778454780d6019428780671c6e38e46d185470956156c4a942cd80d63d6c1668f6907a608dc8c44f6980d6143c033903f0ab639ac8144f5b8a1e0f2c1e4855b1eb535b67b485a11ada0f2c7bf8967046e3e327bfc06912ce3dba7b4c06b00d23dfc4b38f689eff16840358f7f12ce3e1a7bfc2371adb259c008806b00ce01946c28d711b1612c41e18d831de2256603280691af201ac6c28025002e11a430e839d1b1e172c4ac49ad86a615724c7c06b131e26b47d883d31f5d26b61e583c91f75263e03580651efe36122d0c62306a216824acc59f12b1168603585a1131e0f2c1e491b2931f469c1e991a492c70824432c2c30fff4edc2c745a180d6019470a8e1b078e38622cec0b9002e01da259c0c900ca008c12e84b31ab609946af44b384ce09ac6ee43659c7e10246b643638bce097a168c49d1d1500464b38010859b01ac0349155203e454a008c01100d601940398d84821705547a1401180220f140858761078a0f2443241eb8b2a250a085c01107960f24033810b1f7e3ef478c85591359042e033810b1f7615544bf8f468217019c2a985571e2e05547a441098b2a35da008c0651b1a00444378ef109da362a008c06500d235e40338d711afe032c02d90311aea06ac0ac8d8b0aa636244c1842d0782039c3398011075612bc259810903d2042c0418089010a354c6c38d730a0623b20f4c06500d235e414382791b1e187c6be410b83564b1437c810a821301946c58d7f0ce601a46bc81e303d604246bb87a70fc616542c5866d131d042e09f8220821307ac0f486a2802301940348d7900ce35c402d87ff12be0b341688285059e1af438b874b0022042408583b50b42167482d42d180ca258c6c742cd8b3e0a1c35e874b076a00441b283630e2e0b44166905b8cda1a8c3f150318aaa155c7bfcd8b078e36224b1cd810d221a144b14f738e3e1bf41224f6b80461f3a7b0c75b0de53d6e033904b018e02e40aa81df21a53d362ca8f7e9e8b1a4c4d448659f5221947a289431eb53d1603482331ed921960348f6d0b2a08cc7ad4761819602e4238861d0ec201a47b38623046e) (q (ReplayFast.packedGroup 6 0x9c26a4c69520d932de65b8693198d34d66a486931a694e1631b85089ed30ddc1b48f68a7070e6c2cb536b8022205a9a6c04f01554d262298410a68f0b4c12c9398a68b4edc16053298f5e1ec43918785264b4c3c1605319887e156a98bc43f0abd4c3e3188492a5b71e1424a506fa0de1a4c34a8ceea55b1a4c69f529394ca1a4c529527f971e1a4c5bc523f87f6430621f90c0a477081c4ad5201887e0fea844c12b2111476e330868aa3770e0c9124cff897e33fa8d0c61d0d0d426684c8fdaa31f105c21f849f090211fc20051018bee44028c4c51f09e945de200843f084d3f960488033025a3f928b9c51719e545be26d84c919fd45ae3cd8322a2bf00bc00f8132a2b7048415e514986ee1002899c7850f5d44b63cc84faa24b197c2e44195838a0652890c7e524be1dfc15e86310921440628f83ab23b543ce96d8d7e8f2704fc3c950eb8cb24dca869c0e90d35431623290c188961892858d09524b24ae284ec5690bee1782849c7c90f82177a846c381244d42263919398a0f71cd41914e8b9d16125283cc6590d1541d626784d1097631ca837cce10d22338a836c69114a9419e3488b7aa0c70a5c31250618c8a192c5885053899e134459b470180ae1c0276dc1b325593ae676d8eb88e9b06e43a6433385020cca3f9c4310fe51a9607186a48ec300f43b049578472255a4a7c301129d22f60da88bca06303749875029851e4c92812c47524753aee0e1934c84ab0a0412a47e188661f823eec2830fb91f6e03187da83ef07dc75d502180ae35624a1c42b128514fe0e4853e92a700ec4a948ef839623ba3e8c0d70fa116762d7859c8a03072428043bd85260ef280fc3fd07f611fc7f2c36909493f7e4748fdb810a021c84a4fc988a20a5c0694fc7841209c27dec1ed04493e9609493b89ed7138c33a4f5b8bea3c5619c88d49deb0c9446a4ef1851a08aa37dc205048a256c3d486fa9dbb00b400d82129d770b641144e6d83da08a2735c63f05f5375607880ac915f079c4574dd39e2a4e0c8304dd18ca619243278d4e82d705ac6b84dcf9662317c0958a0a9b9b011c9004d8f936a26f41c189b69ab316540f782109aaf11fc28449a7839204da4c1c3672609250e1af840507c5249e2d9892491db07d476e4809a04a08dc6e747f581e601f229fc4490a0614fa3a4c57f07e217aa3a1c743135e081c4de4743840608144ea459d8c6a18ec9328455851a089a20ec05100ed07ae6c5815b1e2d07a61e6840b007e0374216835d03d224ac3a4874b0e861dd41c384d308b507a61e6840b007e037426084c7070e430422d410b8982131c081c4cd19c1016e1ae842d081600fc19687f70d6204f43a583ae804b01f490f80bf003e0eda008c06900ce07a4012801100b60f2c1e490051dea412a064c1611fcd016e033806500d236a46cb83c70786369c6d086231b3607ac020c22f1b29008e0b28d928023010401281e90022032c05c806700ca39ac0118379078a010c4c184710c3a36b421d859d00ca019c0348d970c46366c13c8d9301ca100c085805b1aaa10940ce87f51012364420e8fc90a0636aa011c0411cd6019c032802503d2004406580c9017201a402d80230206365c6c9810b1b4211546d384711ba2100c20b8d551b4a00ec219836112a61ab439f83e307ca13c42ea8fc91b221fd413f825f1b311156032802500ce11542ce8d5488ab115400841039cd6019c09083c90206019c77888ed02c2188c0f58fdb047a3f52476c0671de205847ef4041804a004402088ed0ab2019c03481611fae188c11b8fda91db019c03280250b3a3d6c6aa806700ca009402081e90ab2154c6d5841d0872364c008803b01b20674404485389e63692404c06500ce01a46cb805b0c46366c13c92ed0d5e363c4768d948217032403380650046021c12e8d9880830094085806700ca07a4020880903d63652404c067004a01940858e6d06a2366c03484b3845e365a085c1e9004a019c736801102420f241a9810392fe3f92020c06713060f141e49036804b00440a78ebb0022040c73681e90242019400b814d021600942ac86231b92214c0328559008100960088e6d004a05341a984b2808335649948040804b00440a68e6d06a63aec736802503d22024008484188ee123a404c6730206048406580b900d201940a78dc71baa37443118d591b924ca402084ef08e20e447de404180ca01a46e382790106154c4d381b9087212c438b82cf068a3732012c011029a3aec736810b004a07a4736801106a60f2405c8065002e356405583c900ca202402081eb1b89202603283c91ab2106c6e98361080601a46e383511b9210b408188090b2a3e92404c08900ca0d446e480e90a8a117c3b989431ed500960f483c908a639b4032809310120d4c6e984070846009400b839d0b96249a404c01103d239b440483c900d201944208d57072239ac7e38dc69aaf210401281e91cda005c1ce83c900d201947358dc70b2a0d446e2822f1b91210673683531d7600440f48e6d1012138c01280cb203e0fe40f483c900ca004404984530abe140c2968d5710761a44420501f879201940348dc710120e447e3c3511b923ef64a18fa5845e37127c5c5531f0f13c429d4f7f8a06499a7b5c06900ca016c3ad869d07ca17547b58f7f03ce07946ed4f7f80d201946f781e31bb9) (ReplayFast.packedGroup 6 0x2be2a35c3f721a14fc6a25850ca3d347a49f88cd69f4351ac7d055298cc6544432054b3840652caa93c20321615496131951721a138267048de112ae436aa16c4df2859090e101824289b7136c600552384064ae2a90c2fb2a3f0464320551da30644141329170aa372c8c1298b8aaa3335441298c44aa2f17c4304825caa230ad4a885515aa261892908c0512421544e05e80bf0c355296a52925caa0b2ba456f851115b13826a828e08aa230adc019550f888611c2a86c29b044d542e314848eaa1344fc88282331c35541e62185f71881541611e822f1be553fe23c851f24b9338ea7f8ce2aa07307c95c8b56aa0318fc17b54ff89aa1344645546ba05e053c71444d389a651aa704d12b12ae3822a7ec2b90c8153ee3328640a9f31974a7a54f78222044c32054d18c8a5342a7ac2b705ed53ce15882af173153c60e1900c9db7079c76d54ed88ae53b2a77c6471a2153b61be84cf239953aea7684d729d553b666a84cb18cd53ae2608c74a9d312141fd503388d215827cad03309ae130463943e988463e541f4920ea06f13342708aaa99a3334426a84bf18e1334663184c919a140ce66984cb18c9368681b8da1079240caa73c30317f953965788209170d538e1b383baa9c3159c2ec54df87c232aa48fc011123d53762b394a8a9b70abca4154d98fca19b2a66c3832999535e0398dea909f04a442754d588f2526222fd2d508bd526632b9498a9a71e5c3d59392a90b521413954d18c9e19445ea54998ace5262a67c0bf0a854ab623a92aca99b0e0462a54cb86fe0e9aa63c383298d5326298868ca98f0e0462553f988ee4fe28f4c47708f2334a235c46b08c6034a3ccc79923d153163189426a93f527c15d54c38d2a2e2aa60c5d9297f1e6427c408181021622a54c64b295152f628f8ad0a977143c34654b987161292a5bc057261952d631884f6958313142688ac08e83143c3a0548f8f561c7416182bb024218bca4784a4a96701cc6f054b18a1e0f7427a54af854209b2a56d2d508b552ae39f86aca9530abc183905aa94f1f8c336500b855e0c1c80554a58f121f8aa29d4530e31528e1049492a9430abc1828fa4a83f11e4a0f549fa76e4b4aa4ec3832939507ea0f84f6a93b0e04626549b8cb219d41808094a0d741ac20646ab8d561e9a124c0730491526610482af0d461e9c9c9530781224c1aa4bc129057952563ab87aea927081c53f5491829e406aa47c3790b1952362b385daa91709c49ad82c2a9130824a43c2712726521638887b0a907082404b548186122bf2a3fc21f0df551f692f86cca8f7087c2d25479827e195c23c851125c2507ea0f84b6a8ef112429d54758f321762a39c031091151c61f0840ca8df08249e9513387062104899858e9a3f347c3489410a8db04a49d8546b89ba131c62c546989ae13046355467817e1502a32c0cf08e1518e2fa850f27715186068829728bf14ec346545d82324d7aa2dc65f0d1151662fa83252499515e22483fca8ab0f741bc841ea8a7491427b53e9855e080c9f454518a1e0c9483c544f8a1e17642fa93b89f4b04a47d2544d87c24e42a25c44907f551261be92268e8317d434346998d321d041c454478ed61e0aa22c01d00620e6a4cfc571133d510e125809304e12f1632586471789338e67184db18cd41d6157864b05a5414e8298b3716f2133c5aa5053a0ea414c26d8b28a0eb2cbc26a8b4c90f311242a0410b802221e2081c10320ea137c0858cd28207040ca2294428207040c6655445897e13546355443991212f468054418c8a192c3238bf6a87f051417a543d8d2a228aa1dc44908964ee2a1cc64b0c922c0aa1bc4dd098e2caa8d8c3e1236150d6a1a8b710a222d92a1ac5170a262d62a19c4df286313345ad542f88a2481aa16c4cd09c231aaa15c0bf0a7545de8bb8424a853034429d51dd86d20fea8d8c45723b93bb68d8919f08123bb28adc4730c62456c252542784060aeaa12c2010585508e909820ca31311e48c4542186d20ffaa0fc78d0f2d02063158080a83b1c2c3f2541b8d2a2ddaa0cc1d5033d505e26284db18e145ce2899172a82b027491b54138c5e0b02a08cd1d0d2634baa07c02f003e04b22bec6630afa1902a06c51f0a263402a05c07302f533ee28f8cfaa8130abc9f454038e3a1eac16094030b1948de1578125060a48dc0d1540788fe127c8ac8369280b01541ce540386f2048425254018f821edc2d253ff88fe015c02984a4a7fb19cc87e53fb99b64e6c56253f988f22b029fbc5f527eb0a8431253f38f5a4e6a9f8c47519ed4fbe11285c8a7db1a5469b53eb825212429f4c30305754f9e64f93e58d26322293fd06724fd4ece21f93e4a2a30e0c8a852ad87064ecc3c1848e9a83350434892aca7cb11a41fe53e3952204fc56c53e1860e3f4a9d8d3b109294f7e1178e52a5b74b6c3d753dd8cba0c5c17b53db8706161a9ecc71f0f5a256a9ebc2af0caa1a8a9eac01112054f4e15782baa7a34edc16153cf89aa134450453cd8cc60bea949cd4925254f2e2b393bea793024c0d24fa5a7623e929e2c4690abd4f0e0498426a77711a42ad528ba51629fa9dcc6590d0d4ece3d6884aa75b013c05748b386ea22ca9d1caf90d262b9a9cac5cf19193da6018801f1ed14e462b485f70bb14e3e04e8412a0cf1a54833538b8d222e0a836c209013a))))) (q (q (q (ReplayFast.packedGroup 6 0x303c55b95b32b6a4b041a887190e56425413395ae91a724a40ce81d10ac2127424b84e30abe170c0cc86911e4635cc0b688d29e47067404981d103923aac0c8818d2af6140c00d802f0236108c1ce8ea51e4636146c48d711b0e4f8c203899f195a0eac6604f23833a25fe4bf83c90ff93a9655c809d18ad234e0ce819901b2024c04181d11e563cbc7928063085a0d441a28f231d4a09ec0d686bf0e72234c19855b9831a56a600d95a8ab6f3cac79783c91ae50c7e159831eab6b56cc7648eab1e4956ce180816d1d923aac6b94d7b84ba35eaad8c1c9031956be7918eab120556b60e68148ab57058c7644903920655b46be4eff9dfe05546b94ec983a239f4764895ca7c74f8c04e8bbb027e32b2ad4c02f0739569e0a681571cb156969348560a68b4d1422c55a39e2a00d23a3c7470d6d56864f5821f149d567e0fa8293044956764a7822b023203340a5559b8cb608ac0668148808f011c09955998b3a4de42cb4f89878e3e22acbc369289550f621e8600a74f0fcc28653198a5a1422947c29b0455464e29593190a0d02063138080842b015c10a4fc58c761424286837728953d2e22483f89e8b148c35f49a9a182181c2f549998c0e17b23cdc33706b113de3cd84f6930f03a422e495f852e179c130494fa4ca08a2495c42d095a24aa4a4c43306c20eba49fc1050352061a0fec26104ba07f42f5493d83724a3a246c35d078612341c3490382c2055478448a98ae617b2448c6050bd916a610f85a8910f1dfc3a940c79152253c063801112110b560aa8ff481970b3c8c940c7818e22a4065810b027e221c437850f0d160c9444885110cae004415782d50e4e1cb43bf893d1206243423f850902fa4afc46b4923919e4b0247ad399119f4ebc4a240cb9122032ca1e483b864a4e9a065c0c72b2e04fc41d40c7919e143c06380cb0a76248c4378891287a224447a889112e21a547e2894891eb1a5447a4923919e143c43784ec919f00444548837116122a644886951152261a45cc1551e3122a6448959b0a2e22a4491830f0021221e4488695110d228e2f383fa910f224445c88a3110e21bc32c8517115122e644888b90022233c43786591247242428b8922919f22e406580c700d2019c4af89a9127e3fec7a585410cc204fc467493f935222444cc88cf127e3d124ccc21f1332197c7a249a991220c643308f4491a70b1418c483b9122031c05c80670042005c41d812d03be07540928f009173234c44895991352197418188b8935326a428b895eab372244accc86f1e89234e32c86610606233a45cc8b90a2e234aacbc69511213d2e0358069227212c48a04bf38c7a18d417d4bdd85621a8a488c91b0b4d2246448891097a718148684891861e22425cec1350b2d244600889108b8f171ca86433383660cca3b0c0db0ec1016e02f805a919708cc7a547c58c9219b225ac7c5096a55ec5ee8b9d0abe15845e9850f0a6614c425c84791762232c3cb84792b2d233643b92c091972334465878d24ba2fcc305958cab2f13dc0c189f0ab2b0154ac9d223025d1e3e09292c0896b187423388cd119611bc25a85530f1d12d646588cd08ce11bc25a85330f1f55f434644b59762232c46687c508ce2f4c265959317f2192422981492b2a1a34394850f0a5a2fcc0a38bdd075611e4865903f096a05543c7875507b156562378467119a232cabe559388de55f492646198cbe1864344559188f2060c27b558f82564b02ac6d2330c49561e299855ea56303ec9585263a4c648d496047c5ab0e233446587c50d164dccac547c58a62561c46688cb0f8a1a24ac5c1dd2af91f1629988cd11961f12ac4c52d0d19561e1a481db03ba233446595870a62155c33f80d305521892ac3c1db03ba2334465868d132f183c4cb55858c221a32ac1c3eb0a0d56062989372a49f11dc0938491249e498aabfc29125f955f619e833b01a555ee296855eaaf307ac7cc8e1b029e409aabbc5ed077a1722abac08b01221092ab9c08d01221432ab8cd17193e12f4677556f84a64c4aab6c161029a366aab5c63d0c6a0be2485c4cd09c2242a2e2c5c50c8155a602a8132aacf44d41198e10a9df15dca9d4dd19ba253baaa8c6092aa21892ab2c25304d9257673e895caac701cc1eb556184a6548c43fc87f0bb5557e1d58d16aabb0e44213555b81fe14bc069555988d2109aaa0c38f239f120425251698c0617b28b1c67d21f543be8e791bea1d3458c874826b1d993b7e8b8918304ce3baa76bc0912a813b0676091691dbe09a487c4ec19d8209941358ed69d833b0413390eea3a3110c2a051cfa39e19f48e8555785160982aaacf690801554e7b483faaaa30a2c14885ecaa9f0a2c12e554d84a60c72a32c0bb28c945f68828eeb04d6460a770d17d1dc209ac87d5031807e40c2aa5c1ef04c55526184830f161d07ae0f5816702a236a2aa3c0bd01a211c431255458ae6187c2f6554384a642c2800c02d2001537e67b94df1a2555061b48032aa7f0da486083f889b7136c60384d51831136e26884daaa7b0ffc2ba83690b2d54ee00e8031270503260648f491b1654e60aa8f16819354dc0648da8aa6f05340a78dd6aa6b18742b0553381de5452a98d51b14f90dd61ba83f8a67f0bec99f82f6a99f02eca67552f89d61582a96c299044d21e643c850caa570a7430d5519aa32) (ReplayFast.packedGroup 6 0x260c24b80a502c6036449481d30076151409d80831d564c0c09181a903b21b9c37286d50d5e24fc8f280a1013e093412780630f4a078470b84f31c39093e71d84f31c6909361ef8e43087238d20f0c275049e078470384f31c09078612e802d26ea0b9c9af412381b224a475580a502c604ec01d81d3010615146e18dbb1b6e36f40d7806306c2076437486e70dca1abc997809f04ea048c34f81e1049a09746da41239d560404091935f24ee20dc6dc89c706562772178c1d109c6496c2ae95ad02ca36a209dc161014904262648649062219b49309426814b074449481d305e21584271832700e6036449481d303a20bc42b084e3064e157c2e18093010615146c48d8500c610b40528d71035604ec0ec8823104e1b9476487a504ea147420184071b0e112447583512ab502966c485c31b0a10b403180d901063aac97b95b7005a006c01781010352076437386e50daa1abc3d281850a4a029404f8403007a04241ce452584ea093c6bd413b9252074c0e882f10ac2138c193855f0a8a03640d581d90dce1b546c485c31b0a10b409d851d0806101c6c3844911d613c428181872b6d147679e86ee864f07442af85610b8612e428780d90a8a281450883271b123614216851d1ae206ac0ec91870ddd14762e18d85085a036475592f71ae604040d481d90dce1bbc36a877b030e116c2788403080e361c1d4c44911d50c9e32481d102aa05b43488a132af6281c23c84b70f221fb2178c92903a60bc41d48525064e06a40d78f031d563cca193c0d91252074c0e882f1075200dc292855d02da28144c1849702aa0174041854503b21b9c37286af0142027c233846f0a523aac6ab9303140e0c9c7cd8fb706a20f7c7c782a30f490c9e40c88170a3a147c3d28a1304ea20dcabe934313c227d4130824f064e3de2294cf191e223b2421c83510f4a0a8c784452582aa154c7cf816f1e2d0ea60e88f210aba363424b8983140a36142588d711d5635cc6ab93031f9e281a178c1d101b224a40e9854505e23aac45c84e3092e154c3fe8f0303b20ea43728d711b1a1e7c21c84b10a521a4451e43a98ffa018c75580d90106076437283a902aa3c6421c85251dfe1e921d4c0631d56036404183a91b821e9477f84b11e0e3e8a77fcf071e191ff675589830ff90bc64c181d101b224a40e985451dfe06a40ec86e50f3e0bc46c28f130aba355c7d984e323e23eb421a8f1a9e27154c0b78fb085e303640e985451252074477f81a903b21b943cf82f11e263c862a98f9f21293c4e2a2855d1aae363427191f108723c6c6c342f19e4203640e985451252074477f81a903b21b943cf92e90aba355c27191f102aa0bc40d48f191e2610e478d52e9879624a40e885531fa33e7c0644f2183a624a477f8fd11e42154c84a83cb2a7142566c5909182b235c27e8c1d312523bfc7cf8f209f9f13cc6c34f9f8aa607342508f2789060512790c06301b2074c2a281a903b21b940e880830aba355c27191f11e423e8c7db84331e0e1e92790c06301b206a40ec86e5010610e479087a483eb07d498e4f21a3e203640d481d90dca1e7c7838f9f1e3713cc52486910a4d3c1e13d828505023c1c1a88f63077a3dd2783c1d11f9d3bfe4c180d9010615146b98f2b00ba0f2c79885531e6606bc21c81d90dca1e9477f82f11e4e0a141408f1f077a3c82178c06703964b3c0a282df05da0bac1788335004e006c017952108d616441ce4f03835e06ac78c4dc19d5605540e381910a0e105c1b483470e023c2411e8f028a4b071c755805d01b2020c0aa8f19032213c42838525082e234c3d083470d7e3c2413b827d1e0e179c78d41d39b8224a40e98199033a0d14ada4f2389e2499a6e0c92903a212742ae80551e4508562ca821492ff4dd438348b98aba140425041d383a607447e7835103a237042ae892903a625fc24e8fd1033a3aac4c1849d092e138c2a2909525d222e484852e98632174c16c82e5250316bc32048b98ffa240c45c827b01b2020c94080731ae14a0603181ad0d7e1e840aa8d8d1af212c416785250e2e13c497450959d5602344c18301002255041cb85950b22187418c95110c820b9484881ad0ffa018c45c890301b2020c94086a104d63c0c0aa8d76a12336040aa8f0c917310e445c8d8c8ffb1ff46c24fd1833206740398d729b8325fc0e9819d033224a42a98dc10942260c2808f2b1ae60f2c7984dc1934e24a40cc897f03a6154c6e080551fa205640b790949fa3170c8484dc180aa0e94096810d1b813f2e1ce802f025937067e5815502b237027e5cd911fa20f2c7e551dda80e143284ad2191b2125fe0e8897f093a157402a89291e47269c0cc812d021a3a967918ea49f9f188c1ac4f2382de05646c84ea59b8205547e8497f83a624a479184a109c6154c234819d033256ccada834512fe3f3c5538bff164e4b0434887191d4a1cac9a1909504a6314a7e7c45306f202745498a6b25821a4438f8ea50ed64d0c20688d3156a0f842838aac9e4b192c3248ba69e470744494819d0332125c2ae85011ae605bc79848d3887e47720e9c92903a21584271849d11a6074a4bfcab7013a31520e9c19d03a2157c2e1819901b2020c79195b703923aac0c884f10a06074cada897f06a20d146c28d891b0e35f46c08063085a0d84203827b1f9d3c8e0ce8199166e)) (q (ReplayFast.packedGroup 6 0xd74201869b1cb914fe0d3827d01d210b42fd85ff0baa19dc7cf83b10e961dd44c3846108061514a25853f005e39340d981b11cb6392c176814a9f3f0d6c90785031c9a06cc0d48e5b0692393a34dc44901220ea42818e4d0e0206cc0d481b11ca2396c7278e4b27be019c0d3829905da034c7cf80f31cb209046a9454986ba3974006835b04fa03a421680630d864b1434d877b0e7a4be420184610a9217ec2cc859f1ca61c047288257270239527d6cd5326a23e8e11e8e508a93100c1b08e6106b61754a2585491ccd3e7e7cf8e4f24fa045472681b3069a396a7cfc1a9133639327c7c01f23e53dee88592be9ef316c49d24e4581a6265c54d93729c63391471883c9239939161e083c51c893dce8378f3da4fe04ac9494f3783a6420a79acf571ef609947c24dd99bb2375c861815b1fcd37666ec815d02e63f72799c5650b4d3c060ae816902de3c02798d3a30d222ba634a8ae89e5702ec8fe4e6f9cde09a41328e749cdf39bc1338fee9e433c844db8129135d3c86092812714dd3c7e23c8ea29e3b4af47d44f1b9e363ed42048e629e37102c2028e60874300c40fc953b07413c66216854d078e118222ec45d0ee61d6c1f24f13a5aa1172788ca2b0252275a784c129024e2772783c11b03193c0e07b8ff29dff060c9244d939cfa2574ad58d7502a2364a764c5671d4f192c8054dd388ea12fc24848f388ee049c248408b84a60244045808f011a02747698e8507c2060c47943df9ba60f7a752c3912ae9084e00c80290425210e34888429d470f84a3a84f49d3b09a41338f52882b027420a4e9ba72e3c72700ce9b209e066c79a4977818a030447084e30a75217e219885e9277548c9ad956491fb066c74e4551a58e4ae2178c55105e121f6700886d90da356c1328d6090db099c1348dde908723f44bb893b10da21f44214e8d8122023c2f84e43893a0e7a700cd5f1bba09ac70042bf9ee60afa15cc031005e0ae209ac391026a44a271fc02f090a38ee28695b10a0d38d61f5852b0a0d389e04780910d6938969c0859d0bd938463488b389c0f381c5aa4e0f8d2a2c1a703c383168938165b9820514e9380e985839e8e4f081c1018ae08d831054360858e8c5f18bc15d471b8e361c9a6f7c20514dd370e93d85869b8331740958a089b7f15949eb4dbd825628426ddc37f167536e6517812913b51236021848c9b6736ac1f091eb0c5a44b26d5c3e12981369e1588da584a60c8a6ccc65528f536461578655043e0c0ca1385a50f661c6245fc20706060abc04b42e98b9222fc1748640917f0a6445f4d8785ee0bec0e59521028935ee28689a70a0d35ce6f483cb222d2a3600e929c93070134057493f86721ca2481c0f303bd236e1c8849e91731144abf48538c264ee2413c45108923be2411c21f05660b4a0ecc54b03b1205e9dc90b924991aae23b85670706161c1f086aa901b015424f4803a44a11d491e47fd86520acc18e47ed88f22032376c57922d1074e37681d3033641523cfc10f022614223c8c469083d1bbe3018ef88ddb06740e946e9833a065c74146e78c6e5402372c441028d1aceabe868a8d3f156c07d855c8a5314a40cd81971d4d14a6746819d20b10bc61788e5e849b09347294525803e47f21efce651e6206647a443279e5206647a042f19e860664795424d9e3e066479b41d39d46065c7444185840608145c0413b82762c241018a8c8277081c1028a66814b24a4052849d0276061412682d482e30c9c0b8815902ae386a0b8c3271b3a05c46d44185830a04ec0e880a5093a15742b081d31252151401e82f104d201541a8812d005a553c19383de85e303644018807013e42e435986eb03b206b40d58d9f02de40ba0c2c1850276029424e81d31252147412682d504d626ca126c2f1014906160e88929014a127409d85610aba110c0e98545030a3f34126451d8a3a05bc0aa901a8a3b14946cd418580aa03641a88347025a269c01681011d4a06a40ec86e70daa0614193954f07be0c6c7088d9f02be38a21efce0302ae3662126c24d03a215742a2851c85ab0f7c0b782d48a3b015406c89a7025a3a940d481d90dce1abc99c851c849b09340aa852582b2383a28ec07320020f7e6f581591b290c9e0b7816d02aa409a178c05526c90b86115822705ca499216fc02d0e0d093680d8d9b079640520f0d4f7025904ee052810d00aa04b2091d37504b9029649481d1014a059409185611fa21572091c0a502c6036449481d3007615140a6813b05e2020c09185530b86078475595ad25ee00b412681a903b21b9c37686e50daa1abc39d893f014213c420183a905be38642038e1685bf0b1404182df05c60c9c71f8e2707be0b82193c083080e38d4712842d05c347b417087a506621a4441c42e184ea0a1412e8dee849b36ec6db8dbf00c610b416f82e31b7236cc0d6828524e507860b181d10a8a369c4ae81e1035a0d146cf41e1807603640ec86e70daa1abc0508403080e369422488eb09e2140c46d8d908247125c052816301b224a40e9803b0a8a053409d81d10106157c4c181231b56368c4ae81af00c610e40ec86e70dca1b54357879f0f4a027c0f08d91049a093c6cf827b06a2240a127c1c705b509360d791f106a213c4ab6852704f6099c33b8d9f1b32408c170897e83c336ac0be893f2606214a091c1d10abe) (q (ReplayFast.packedGroup 6 0x395433b831b065d1a3e03081bd0baa0f9c278875f0c821794347475f8cfe150a2e2c0b304220454726808504fe06cc16f8e5300c200bc08c8027004206f406985bd0d861d8c2939285020200b4733875f1cc213cc45e831b1caa097c2ea83e706c217123afce4d0e0a1424200470580c217542f3868f9db639522dec5bd1cce10e42e2c9251cbd16f60de89251cbe10b473185bd086639822dec46d08de512c30285408a4f02cc10881151c9a06cc16f8e5300c2021408c811704fe1afc293842d0856397c73085bd10c1149e0178117023202cc08a8e4d0366021413f82df1ca6018410886bf004e00840de842901a6149c7338e63264e03dc2dfce570b3b08dc6a945278872397c2de89248423008401381bd01aa038c06984451cc502ce08a8e4d03660b7c729827f02020084013802d037a39a410880d501c6034c7318441088610fc72f8e671cc2167c33e84f301661f343af943d0fc2075e2ea825f1ca902ce0718e630886399c21f8e6109e602cc94287a1030e149c2a281d7242a393a108ce6904220454726808504fe06cc16f8e5300c2095496287a30df200bc2ce8e670b7e167c1dd8e5e8b7f19f416f8e5304fe00b40de943d0baa097c72a88af058a05222cec255005e4dbc72f95ad05be394c2cf8061022a3934042827f03664b1437c82c5115e088472a81e31f3e394496b8e5684ab10ec21b8e5f10c23982108c1bd0422198c0a442119cd2045472681b3064a0b7c7298061010a046408b827f020200bc00d802d0c8215e42b8825f1caa079c18d859d04aa096c2eb8e610b7e1afc942818b042213c4728920f040a399c347867d187d16fe01784310876398c9828e5e8b3b021413f81010e0a4a7c94292ed031610ec21b84f11cbe486c73042df822a39340428119022e09fc2e282c505e60bb417186411cb639640d985bf1cbe018c7d982df0af239a4476843b1caa16742e0d2c50e7647b22cec01b01aa47f42ce8d528b7f171408b811905e6190401685c1044d09fe13f85bf1cd13ece016822684ff09fc13a802d044a09f472b82891cb609fc17682dd1c963ecc72c45c5805a089228cc3c90a32354a2dfc27f04ea00b498e42df8b7e171213fce53050a396c13f82df1ca94b1e1a58e56a57f06f40a252bd80620eea45bc1af25d50a1e14384b10b3e22da93bce530b6a4e028c3cf9f1cad15262a492ab1ca1071637c88ae837b49dc0e28e69037a394c11b918681c7038c0739046a53b0f0470652778fbe354a070c0e10c46395a8f5c0e501c2411e72787f51aa51cf62dd82268767055472541bd837a392c05d80cd0766354c8fe801d0092089472882e31cb208ec2e3c2fd1cad0ece0de8e4b037e393c06681c502da39a472c873d05c63ef20dec0cd23d60b143ef8d53038a05540398e691c9e1cf40de81c303da4d448238e670b8e166472f893d096210e43658751076547ae05d80cd044a00740f691fd1aa6071439e8e68a39f072434547df817601f239ece51047a461a0e2c1c51cca4adc0b781bf1c9d07160e2873d1c9d0716066815502da392c72c81c51ca60b8c8f541c5819e4a740aa8e4b02da396433980df034e01740e58e5b0512071472680850d7e1e8496287a3039a399c33e87df287a17547338e4d034e033c27684eb0a8a355c29384f31cc210041b491cea3eb0dc425247df8b32167c0a38e5e8e7b4a7402e81bf037a070c0e08e4b1c9a399c72d92771ca647d4144867d010a069c06786c30fbe1cf425885ff1cbe16640a3529d887610dc72f927d8286398293bc1551c9e017c93b91f581c2038c8fa8e56a4ef070472d82890386399c33e843d037a393404281a7019a1afc36187390e7a17fc2cc822b27020b141998e54a4e7003472a83b50b324e02930c2c5044948f68fe8d52a3f7072c0a551f58c46398a8f5c225005a4d7a8f2c0f9263d4736215835f07c9461e30f8e56a2d3166473c8e63052639541468e57053639a402f827526c61e8c2ff912d81a2033433b867d1cce15042ab85531c9e05647324e7985263954043828d1cae0a6c734805f04ea034406680e908621b0c976873d0daa17ec2ff85d70cee19f47308e670a8613c42818e4d208e003e18d818a801706dc02f82cf00121af438b86f5001e0882004c009001639e284ac275051a0a3c7298e5b03ce0b3c45bc2210d8e22da841c1172a3d41660aa8d52a0ab354c07c88c6a0170d2c72d4fdd869639627c7cf8f23e93f4600c80b723f93f3e03280f501a53ede1e483cb1cc6154c7324fb58d225032469c1ad04f61e923e9c08705021af23e5c5b310c11676120859d1cad09e628c82fd1cae10ac0738063011207d413c8e67035e47ea13cc279035606a47258eab1c9909e60fa8063011210ac07392ed0eb61e9413c475992524af213cd2ab1ca2152472f82790a8a24a403e8e5d017602fc7c389428a931fe42dd93de84f310ac3b889291cba4af41e0845a83eb09d413b827904fa395472981f51cd114661e089291cb90d6e4698e5303da03a43ac87710f961d2c3d1843b00c60f24230835b0b324e049a88e5505324d8c72d81b71c96090411482e31cb10d6e1e4843b0fa64c241d985491cc214641ad8e669f670d3c0ab8e4e9f3f08bc72888d3846e4aac6a9469b882e234a29fc5fb080617541fd435b885a14fc3e587590e961dc41d8898706b6) (ReplayFast.packedGroup 6 0x38472980091cce018472683e71cbe003c725805f04fe00842cf81d70d7a1d2c37a8f9f0442395c00981e3266e0ec47288e63079209520ebc3e71cbe0384729859f0bea002473380611c9a00bc0108027037a021c04483a31caa398422485030802034ca6785e9224901c60eb8e57017a0384729801b00e1075e0708e5307ce397c0078e4b00be09fc148828b1cd239542cf808724ea22ba070c0e1001e392c0eb828d1cae47ac14c8e5b036e45a2070c0091cce075c1498e55053639a4043827f051a395c8f5800f1c96017c14c8e5b036e1b0c3b18211258a1cec0688101005a06f407081b70a8619dc09f83308423018472683e71cbe13c428187e11cc1075e0308e4d023a00bc00d8021004e00b411282270b5e54a2059c4510d0a3aea006c021004e06f406a80e301a6110c7314009805a002472981d7053249840048e5303ae0a640078e4b03720f9c72f84b100c2393408e811b04fe0404016893d0d961d440598717010e02240068e551cc20ed42cc88ed045a17a41778640816700b405941d78012394c0168e5b03ae08448f58e57051a02ce0598599044d084672d821107ce397c080800f1c96075c49e86cb0ea21b140048e53037212c40308e4d0236017c13f802d0e2e1f4c0068e55076a0a4c2cc8287045a39a417c86610cfa2592108c3e71cbe04040078e4b03ae24f436587510d8a002472981b90962017c13f82110e2e1f4c939421180c2393408e91eb1cae0a3417085990165075e0048e5303ae395c8f582c5001e392c0dc802d045245a41124009801e392c2e2859d1cae0f9c72f82111cd2167c12d800f1c9606e4258827f020202cc004871684b70f9c72f800f1c960404145828f1caa396c16782df127908462ce8e57001e392c0dc83e71cbe12c413f810105220844143871704b60b3c7278363869e396a143c02d010e022472a83631cc1096e2ce8e57052208440078e4b03720f9c72f84b104fe040438b84552b4d079e90f8d5283170a5c1b1406180c2394c8c3818b1cd2003c7258021004e06f4148821104b6062c734800f1c9606c404283e71cbe017c13f84290896114422286c31cc2399c731875106c212c428c83ae8317018472991870b8203441f38e5f00c2394c2cf800f1c9606c408081bd05160a3c72a8e5b03ce425418d82cf050e12b43ee84471cce399437980e30daa398c7c5818a8b830f9c72f80611ca6167c0078e4b0c0247ac05985c11cad18060308e53230e003c72580611ca6111c2e0c2cb1cb21156167900a888f0f9c72f843b001e392c0d8827f010a017c3618751258a1be40308e530b3e0b761108f9f0026078c72b83b11ca201cc12ad32b1aa502ce1f38e5f001e392c0808021004e06f406a80e301a6398c221843f1cce1d347304061805a02cc03091eb08aa395a030c0b304aa00b416e82930532395472d80610b810b760598fb284ab0f9c72f800f1c96008401381bd085210ec2168e691cc60a6c95880d301ee0952059c02d01660a6411282dd088d171e34294ce888f39640078e4b02b6569c82340b38166003c72585991cb616d473485af088e017c1f38e5f087606c413f8085258a1cec2e3802d0b82097472a45c1801e392c04281b104fe017c2e045c783620a4c73c8e551cc644b4199444787ce397c734843b001e392c0d8808500be09fc080802f005a06f416281d71cae47ac112959f25da4b140688e550daa1e8c18d818b09e217b42008e610bae22f43008f591ccd0f9e0078e4b07ce111c72985c5859639641678e5b258e16762e2859c888f16ec22345c58036487a2dec00f1c96008401381bd217203f472d9315059e394a223c02f077e0f9c162800f1c96006c01680d1017e08b472982cf0596396c72c91fd069a09521f3c02f07760f9c2268e67001e392c21481b90882398c071810104fe111c73080890e2e12ac732805f258a1be405f801b0b3247f46a9815b1cb216ec3398e5309d622bc11984831caa394481084a48a4f056c0aa8e5906a6393a1f3c02f076d0b7e36388ae84b7034c7e7905484ab231c6a941d7851a00b493040e18e2e01861628228801f003c0308e690536394c00d80bd0522395c038c23724790186070800f022a39340428119022e09fc0eb8e57051a096c12a80610b5a397a030ce5300c210ec038425584b6003c0eb8e57051a394c03081151c9a0384042827f04aa01c697682fd00e2354a12dc1151c9a003c0eb8e57051e396c1458e5506360a3472981e701c2034413f8101005e4a7c36a825b031617542eb84f1080239820ebcf9f1ca6075c6a9802d022e04641208e5905c608a42dc928083af003c05e933a81c3003c06881151c9a008401381a90366393c72d87f520520a646a98e57046e394a007c00f1cb60b7c7298f9f1cae0bf46a982391fb902ce0718e63016603846a940b38fea393c07285c6801f0b7c7298061022a3934042827f020200b40d980b30422149c942800f0852113c228844b0d86397c7338e610ec613cc45e83610636075c1f3400f8166046408b8f79004e00840de80d30a4e4a140598211022a39340d982df1ca60404017802d0b7a17143478e610e0a097c9078e5509e2003a347c02f016617144928e5f04220454726808504fe06cc16f8e5300c2045c08c8027004206f406985bd0d861d8c2938739005a0d84347825f0c36)))) (q (q (ReplayFast.packedGroup 6 0x55470f411b82361aea3d1c5690bee16923d0c0d30a6a1e6616d850a8ec7136466a475f89c2133426c8c5889a7134ca348c5d0996332a2f4c49d0bd11d662ac922c8e9f015472145e38bc639bc739474da00248123a3c2b921c105de09f81768e7b015424e95928e770ac4160471794d617442e78ab1040e2acc187812127b20b0a382c2f905f60a6408e46f9a15a3fec0aa8df28deb0a6411646f387c21e642ec46cb85661f62364c03f070e1d1c05046c7a8261622317c2090f52497c31785888d8b075c31d93a6897712ec8dd46c382aa05646b746b98aca194c31946a588fe0fcc6bd84a4838b15cc0eb80130ff607bc02781c48d3b16d4947468f8cbe14c430b86868cff194c9bb85a68c0306340c981c90a0d17fe71784071c5917ee12890348bd301548af839e8bc7024c7378fed04d6401a2e2c09304ce43a22e0d0e1076d16fe59885bd964e0e0c59445bb9e22049c0928b508b7303b405645b38c0a3c522d7c65f0d15167621f83f88a9310d493c453f8112217a293c04d238505de092830502ee51f49cc45198d2a32e222ac03104ba098c14b874885ef081c17b82c2888f197c32c85d288530fcc99843e78b02075a1dac3b3076a372411990aa876b08f41178dc6876742846e28237213d036601f80d9033247140c343ada90a16221b1c1cf0e51025604a866c86b72da4539939b16d50cc63028688808b182402242df8726129216cc24b0639025604a82d90c92192c321868906722f2a04ac6450c56189c16f8d2316e2081c188809485ef4edc2c542df8c8a191c2e58d2885b30b6432286471a52180c69685cb0c8a2dc469183110c560b76103809685b3182c324864719e90a7614e8a25024a2d2a14ec12702522742149c09108924bd2145c1c928ed0a1eabc815f050e3c2c0b48d9c850f05740a98d7e84ff48542a042798c6e18fc17c4275a72215a4a00425b9c8e392433e8e2884ab38c41e78e3884470f8483587ec82e305c46ec4221856208246d382531f8e066c160421b825625ac24a421584a61ff2108c4bf237507d61578fa483d7133433641e7839e15020ebc3f30be1071603b80bd01e248a412f416b8c7a18d417b415f83d6057c0b9816a837b10bc0dd87a481c30a7498d40b182622572038c10f24cd01be073936c801b003472580e10a4e354a030c5b325b100260e28071038a02c414d93f5001245d472f400981c2354c00481c500c239b47d1406181c2354c00481c500de393c11e82411ca2396403086730ab213b2004c0b1053639a41498e55010e0a6472d8275038a088c0de8e6103ae39741ae800883af1bb434d41bd9cd2395404383610013166421d91eb01c2354c02e8009037a08f472882151cba0f141d8874b028a1af40db8e4a816301a40e291eb01c2354c02e81bd0162398c9468e610112075c72f843306c208f4120861d1ca239647349351250e3ef417182d905ca09f42cc85af1cb6392c32081b70d7a1d2c1d887db07960f147338e651cba3edc3398e3283af02c47318069037a1104069802b0b764df2058c1c501c2354c0de80b11cbe10b40eb85990b6a16e42d78e6904fa08f41208e511cb20d6c9438fbd05c617fc2fd8e5b05b2392c2ea867d0c8206dc73386a51cc2112427f930683af07140708fac816316ec05841c59cae03846a983511cb208fc11c8e511ca6083c2e59378823b499411340e1823a39a40708e5f01c7249c00f921e81c3047473482fd1cae07d49548e6301c61fd4727800d1c9606ac02f842d255639440e286bd0e9603849ef41c5810e39541179276823b0bf472b81c51cbe4aa4731811d00e107160e2808924f9071617e8e57038a152473341c5a552398c0718431001a392c02f82fd1cae07d43fa8e4f0356152c36b927d25521d647314141885a0f04950411d8fea393c13c8e61085a0bf403e8929243e038472b80bd017e397400e801f0e9e1d2c13e83c1044e1e8c3ba89870b3214fa070c42d00fa24a490f80bd1cba00741e0835d044e16641d840b1a57a1cf2037c16d1cb20b8c1d9406180e239b417192b6802715cc2cb400f86ce249a006c009257d002e0d7932e801300bc0078e4b07ce397c0308e4d023604740048429087610e4219842d1cd2399c7308e630a0610042f186410cfe47dc72792a920b100260058e6901c2394c0048e670042009c0068e4f0fea22e42df400d801e392c00d815503cd002e0078e4b003602c472b800b1c9e055403c8d52801701bc0048e670162395c009800f1c960384729800d04fe0f9c72f859f00160d8a058c0e100e33e7c729406f8026038472983e71cbe003c725827f00e201bc734859f0016396c147918680e3034400980e11ca6002473383e71cbe003c72581010162038c8f58e631cae16f4148828b028239a472a86c90b3e0712037c01301c2394c0078e4b04fe040414e82971cb639540db82cf0d71004e0708e530012399c1f38e5f001e392c0de84ad1cca004c07191eb001a398c72b80d10aa616f4148828b0a7639a472a859f115e3d841084013801e392c0708e53002606ac0db8e4f1cb61fd46a98237069e395a009c00f1c9604fc1f38e5f001e392c02f827f00e2004c734828725da075c1d680e11ca6003c725805f0202006c10d869d00de079a0ebc00f1c9609fc02f86bd0dea1d2c0708e5307ce0b7472f401380e2) (ReplayFast.packedGroup 6 0x1ec439587110e46088277fc4791dfd3e7e22586869f3b17ac2f8829702453e561ee91e29f170acc1588b069ef356b496790789ec318ec24f4edb8aca3b6a12cc25905ad2b065608ad1097e2b127a3c4070fa13ab634893ec9d3734cc1298c2e9c0b1c9c7024e019c023a6a0cbc197033606647a34197801a065c7564a55948228d428f8a549c0338040ce81971d0134dea1a8d3716cd3d6638895649e7f0274006426584ca3ada1a1c68706850a0e79f918d0506459279fc27704fa45ea748c08301123a4279cc4ff08920dd2005c54b001532e63248cb8814710ac203845b25aa028a73dc087010602247694737a3ce1292255c4ad0956462a199c1b306660c6c39b86d5031117ee24384850065094612885fb1cf6102c8224f19829a054c8654f1188621182786c11324093c262b081c30ab506ee345855d0376156a77ed2052ad2165a76dc7ad0eaa1ee42c583d70466169a74ec46f0c493a5e17286409d2b3a540d481b11fad3a5679c8fc29147112c451432d96fe3bf4196408f811e3f2273cc08520f9002e21580e7001648ba737c565040e162a69bcb7b0a3e2d6a67dccfb1a6d39ae289851118e939a6978866c9ccf4bdc17f4e65840a524a731c6250d0e03dca874e618862434a72fce9d00193976295850a91731a2445c868a9cb750b42638c889cb308247e94e5787064b6c9ed4e55a85a31cc26e8d00934f14044d384a09ca7108c20e841e910f503c80f46f388f2060c37943d5897a489c44383d4906715944194e518cc214b43454e4f8b821722726c8db0c7644a2721c1d5061e390a725d3af24ad39260e481909c8704949608e3fa8fa38e626e940a8c27184c77c47f781ba1fda71bc5691b3138ce22583f89b0336040ae8f0c94633c24518812516ad1f860c1958f246a1f8214fce6d053d13de27b831e9c6309e414c893c95f72bec4ef812b172938be59289ff0256307a3fbc4070fed38b60928127162d1fde21587f69c57067c36f86dd0e3a4914a5a82bc92d725ac92b4db99b72049c0928b549bb318f43824dd19e0e48e40c642dd85620b72142d29712524aa42134281850a0a048914dc9892a35969d7873a9aa74ebc1604d2d838e3c1a67ac37d0435335608b91fa9973192c3228bd697fb1a4c68b4b8da9a2195c5fe41bb81f606ea3d1c64d0f452e2e0738f1887df0fbc71f4b6d8cba566a4c3c431130d24be0668b6c886710cc4974b85880a47325bfc42d25392d4e3338b5280b70f0402d4b77856e54825b6c33b28c12d860a9953696a719146e84b438ebe3e5259ac30720e915f615a857c96430d9c8fa4b0d98d2320428b8c768517140c1454a7b825a04c402a896e93b3071c897495d852e179c845493d8c6e39aa12ac2551c620f2c1e383c31c5d095612a893d07a20f3471b493da38e0f4c715425584aa4722463cf3f2349228614c822a913b159425f889c8d3352548ef456d8aca15b434c48238caa208a44dc8a116fe226c2e88b8a914300245bb94c30b9e2e14450865316c122865c288a1161a2cd40048b7716c20eac53d939b0f4e1ecc49e86930bea3c545c648a1970a2cd40398309043e1bec53d489f8a6a4dca44ec8c72449226e004941a8f1705f4286427f838609fa2d4c657075616a236bc2b32779148e27184a0888b135491041f38aca36620ddc44501c100263c581f3001225745c593b90c3a156a004c00903762d4a004c4b90f1607cc42c8b8500122d0c59a837d16c251241d587830eaa558a195c5d1073107ce5c6895d17162c840048b43166a1e2c44e88a113b207cc271855b0d3e15742e7925b14f6119c6ea807d1062076c5c28b0d013a0ff45b680d305b6087c03983291aca060c14c8e8283e727645a98131024e2d8423a800916862cd41be89d90f1629ec04e81f3001a07446ea855e8013335400441bb89c606ea004c009037725745c540098f1622744508cb908d21e2c59a93bb09724f145c28b6109c6223c5c683ab0ca6100c2a28cf5028634b4213837916422d4c44d889f13b204c409380090692200c7d78f9d01ba148c0dd832b0dad34b65a98b3522ce4a5c95989d9024e3ebc74b8d8499eb11a43c8842300a24d5a66ac95d0b9e2e2a4aed2cb114222743c58b3510b22e1441b8b0d19aa076c4ae855b09c22d8437281490756490266ac78b113a22842af8ccb88ce11bcabe861d0d1925762ac81dd12b932e623493c5111e25760ed8997117b0d543124619867618623c5cccb117a11a45a185530f162e2c4ec8cb914f6375404e895d16da2764590819103063a5265cc78b19722e2a665cb350f162e2c2648b60997314cc96548bd8f162e2c45e8625113a22843488b8d0a6614c491948bd8f162e2c965889d114214b4299860b132e2db45b08b8508f222f40ee8560917b1e2c5c5850f097222f4a528b3492bb14b496548c7a73a1e0a3c5c5cf16c2231c2718b5308ea2cd425c850f170a49743c5877f0ba242345bf493d8aca168a463cb35118e17445bf48c78b9e2e145b083ab0ff2231c5a184690ac2132c03987f51c71231e2e78b85075615941bf88330f5e1d5c2659562917b22744508691171a14cc2988b610c9219b418092330c4a22be299853124661a144cb81dd06b1095612a91d290bf14b49dc47ed825612523f0c12b033d1f761cc839f00a2108a3edc589276e1cea3e6d0c72056)) (q (ReplayFast.packedGroup 6 0xc0c796812b12d613046374629965613043144aa793923cb4506465b95fa0c3c32d496796620c3c4b88c6c915f004427e88d9181230142e7847718162c4c7968b91062e496c41b8f15115e139a480c5650566195410f885d28c63ee2363c477025217666a993ea89fb13f462d8c0118be31945548a031652060c104831105623f4c952882b18c113f65a184fd12ce2a9c3638aa709fa313c4828695155e1764597486f8ac6092c44847498d2a2eaa27ecaa709fa31e463f8aad140e2cb4104812b0e761c843c28dd318d113f655384fd0d8f324455b8b3710de082436344fd88ee00545538c4f18b213f464694a9060e158c2b2896b0256240450686050e92197c34783b72aed13f623485b3106e13f450783e91366094c0499488991b2a0c2ec89e098b311a44e4924f03a254ba27ec18308d216cc41b83e9012613f2627cb311b9e0c444b54c4b860e39a25d8cc85127e2eaa553cc09180a2a4c4fa8b130bb3082409585d924ad241634a8a089203283c4e494dd13c123ce34a8c76908311a49dd856107d203b49ab8e53104f007c90744fd91e6049c27e47518af255da363ce4b0e7518a623b86c70c521d06094830512d518a64e48b2b0c52514481246c795062bf410481291aca4faa32dcafd12e22e9a314c18311e643dc18f45d98f061e1c3d687230d8d0dee0a1957683c721049c9401583c6209c00a8c5317fe311c62785671ace2a9a00ac1e3104e0dec62d8c0118be318c2b385d9106e3c542e7850f0bea31847518629002917665d288bf16510dee0f188270ea217641bd8c7d0ace196c92d84b9053a395a32dc5d906f60e0c5d485cf18f61d046de437b8706396c32d8bb124b612e41bd465b88ee36f432d475198f23024647847707c2240428793950ad21d447518f5b1759240642c8837191a2eb43a8c5690ea1209e32c860506624ee416cc82705b121067ac87b0904f0a540fe837512fd1d4615986550f924dec3e0944e8cb7173c64a45d9980a396c60642d9a662196c44841e383c6312c62a8bff188e313c23b875105b2182c42c8729070a3c54287832518a62e8c2b3864b26f6159c3e4872f1082176216cc75108ee313c62a8c510aca191c16c8c530d4617643f185f51e2a209c5d148418bae0c72413cc49097e19b41838b268ea30ac459345d98f921f04a468253154d0b6662a8c510c8e313c2b284770b662e8c15987c90e5e0b64287885d14010b662d98ba3056618149a18687064a18d416c8890870b1ca4305865f0af2401c37741e3908217642e9865f0c1621643948f150676078c1c28c7d18b631fca638ba90ace0acc3258dc30e8311d4634438590b2143c3058f15070a318c6328ba507c2159c159864b26f617ce23c8c58870b0e14815447d8566192c3e443858cbe1d04668837ba266081455a41e38af21bbc41391f920160fe200acc630ace0f8448089050bea17cca70837b070a1f043d587b712b6168c2d281e31ec611e423e80150ea20ebc21c8dab0306280a7b1cf631d4540ae64d856708ee0e0c42587410f4e190c33086a305662eca814c69518b936f62b282b30caa370a2eccc7918be324423b9021191e0f842ec8c8d0c16216478a8dbd0a1e2eb427a87970fce192c81445d988ee32442b486470bb217d478a8dbd175a1b2c3f29029861a19b22ecc3e11d46176428787c1106e1f241598baca04318142d985d30cbe15e442c86ef0e523d2c8fc833b201700c49f745f387c217ca803d1f906ea0ba26decc91097e31b2420cc0918023014607838308ee210460683e1200e302c42c8dbd0a1e491a803c3831ff322746014841980211dc6de88410efa4914601889d18162164a5886ee9ec71f2428782b3106e2e9272dc38307c21aaca3185f28e830f841c186ab0e8217ca72ac30112e22cc26efc02d28e536f660084bf180518560c1809d03450dd631b83751e7218526b3cb271402082409587da92cf31dc34a8c7e929b324434a8c8292831a54603491f82563bf40064919872e224c2524915815e05d402684a4921b02bc0ba804f00251f763ee9228849f0fcc127850a92133194a668c9091af27241048a0a9163148432048998cb2138c0dd4521802214820ddc0110a5a237c0dd885290df36f463248538a5a1a1a3d0c3f50f41196e2bf8f4a8bff396c72a438b87e6433c285848703190e1e296855c865b0e2c24f42cd89620cb20fac5790cb6214c3428ef91e72050c1744133a1060512085c5ff1acd031e1e2914c81730d741c3406b85623f4a034d11f1c8e08cc8b04067a146441c2a5910280cb3d8c6be82331ea500860938f04802300444a6806700220c0403482f50692259c4a04017813a09ca008c011002e247c4848649021613340108011119a235a010c12526d5005e06381f527aa004448480b900d6019c0328021002e04cc0858941050e04a49a58dde83eb031c008831712124f5445881f50215031e00880c709c6496c45885cf12320b342e889151e5a042a166c011121211e448682cd1aae143c437896711313f9ea488f8c808301046cb44b3876a14740b7815909660b527eec2331ff13f2608384f1030d3f0e09f8fe69f6f4c3c15e4f0b896238526efcf0b1f2612c47cd459f8b3e43fa11ac2351bbd3ece32d86748b3f167c8844faf82fa4c622b6c121094d15ae2b5856c9f5b08f46fe4fa38f4e) (q (ReplayFast.packedGroup 6 0x4c649a1817d25b90c363028b2d08fe14b498c84fd26863aac4578b27068a0274186813f1ced235e7928afd1752082472b84b91d4639a2437c9c911ae278450382b1060e3f4c29688591419184e7928a6b13662ab454183071cae12e47ac456d98d2354c54980151e4a15b4559861310de060c6b28479165631c410483072a8535960c182b31fca18cc44d8c9504124f82437c9c9140a235c50784791d91184e5498d53002a15b455982b31e4a184c0c1886f08f22cac10483071fa63ee4952486f83060acc7f2830d056635941048ea710de42c26b2cd65200e2cca309c6051392281446b830708f23a9c7e985630c262832559cf2515fa27845d382b1041211e47f28835175d15b67928a6b13662aac54182b108f20c1c7f28ab30aca15b49eb84b9294d402e129847f0a5a4c64857817d07ba0c8c9cf90488c67159c1298632a00f159482d4e8f84a6424a549cd5315262c4c1049007180a14b442c883718162e447479009855e3f4a803cb131806354c27884792012401c634c33918d1402654982090c0a16cc5c882af060e3a9c7e985630c26302a803cc03152630145898c0d172211e41048ec89aa72cc46048a0b18da19246a983131eb13fe61f08479030645ac27d4fe583062164394850f064a49222b6c649056215942b64fb9905631ba7b1c4cd0c923d6609288cc8c6741ec3194efb86620b64343417783aa131c0bb4ef78bc6057443e4ee7830651e2771d2c108f23b5e0c194529c9f05f40c18e4f18fd184e309865f06f53a8e1898afc9d1f0c4c5894e5b8f4e1ef4a464e57a2b214b453dc79f14f539565d385111751393e23f93189c97094c8244e4585aa373c853815d1fa9374e10182051661373e16a8dc49b9339dc7f88269201135ae158948291730d3c45c43659b920d9420384051dc50d968cc840b1dcd042e0858365080a102c6b54dc99dd246b4204919a9b870c3ca404d9da0223fc411e8d9c9b830ce401a8bb09b7b14cc3454dab8d1650bc3444d67981e31e49524d65966e13345954d53992213346364ccb899a312235cc4a1093e048438b837912c515b635c8dc30e460de42b692c0991f147485e4c7998f22cda646c63b0c7e393a63cc209156d318e1558c6298d31ca42e94c638442259ca644c5b8d2a2cba62cc1dd01a51cde07780ac8023004439b408f8022023a2fdc0110bf522e600888b893b300444ec429380220a4a022c0110089038600880e0989f00447224c4d802254a25ffc01121651ace00886b2902f004440b4bb1802255f2553c0112b15265e00892b092d70044ac649678022265a4a6c0111dad11ae008846a922f0044a88490780223f92410c0111041240600892fc913b0044897485f802240323d0c01120b9196e0088efa8c53004480b4221802248ca069c01101a500ce0088032842300448f341f58f7e1ed20ddc52d219d005600a821103ea317c0dd86291652173c6308565040e0ac4273949a83eb196c10881bb002a18a40fa85cf0b7e08843d08ba718e222fc59547a18f4228345998baf025622723d0c6530aca11d43d082b1040e4a8a3d0c56514d62bf49cd82b324f516fe5048c87190a2abc5978fa327350886273925a83eb0054108865b0cb206ec2d984fd066207d41a291ff097208842b285bf140a3124595812b1cad08865998a0d044231422dfc4750376159432985bf05623cb49e08383174516fe0dd85bf1b7a2bf2314c8df10be1814314465b98da245c00a82110376240432d86298cb2227c29686290d1621643d085f2920308440dd80150c0a16cc42f8bad19062cc46e7889d8606248a3ebc3dd1d1d1e860e3818d090e37422f9c52d263253a42854221870604ac1038dc884230054108822118ca17cc8144221802a084427e85f303761e843eb8c731912326c5088b37025625143c1877d0f0e1c3c395872304422ada3ebc69518d6321c59784750c92159c1588dc10fae1f6e3c28dd28f43005410885f3129913f630283f3085241040fe8635052a0cc2108c1bb002a084462f8c6520520044483852d10b220dc27e8c61174a11bc2338565056655f435987db0d1a18dc63185f5263205f49d08aa8842324043d081bb020625341088c5518e64ab464d42118d2a3134a4e8c6b190e227423a82110c92159c5d8877d05661a8a480c011002a14b446f8ccb09f91e861cc80150c0a4e1c3d087db020613944a688af12ce1a5462a8909156e24045084967989a52745048aaf1203027477b48af9baa02b407786248b93050c2e447db80224e1c296934309fa11bcabe47a18022034405f80cf0f41196e63684e71caa47fa27ec52d09d6156a25dd15129b106ee00a88d91812300427e81bb0c52173c60389f515262c4c605812b27361ebc3c28945180506ee27e8015180230245ff8b13040e06ec60383830b1e1ebc3c284bb180506ee32c885f0376181425c8c0d255a300a314c0110cb214b483c888f067a1acca1d82db1cb913f600a8c0f09fa25042f9c52d09d64eea27ec0151812303c5ff894118020e0c607852d10b23fe46054015802a13f432d85cf0fb618a462d8c5f14062e9463085f3120118a63ed801509fa196c31489668fb722bc600465b802216cc18b8339106e3c5492586110c3a187c1ac94f1110118a62e78629140e2cb463d8207025615943ed462988ee173c32d8aa70c52) (ReplayFast.packedGroup 6 0x5382849c47f206a0da4286508380122ce283ec20104e141ee5de84c9174941d614d8688a0d715a45ee4acb937e04ac565505d8b2e18ec25144938c5a124a82cc5690bee366282ad3e9159d40462b49010a0a3288c51583ab1405411e3dc85a6a08b0e448a2503588fe4fc46ab502b840e4f4a814c6470cd9405e15d862b0cd940461d585a6a01b08a4805c01d243d401e778822b251e551a7f6c12505853f9609381291391319e0048c669f130abca4b4f118d2a2dca074c0e91e212e363248b8c874307b41d04ead81ce3e220ecc0e703b134d67568d349907126c6414fb9860a4ea27d7c1c70321324e0048c929d2302147484cd585d63352730c481297114fe031853e84eb17dc13a48d384fa398202dc0dd00b5171615085c481cb0394469406f835e01ba1d0c01d07413e262168f8883b306bc0ec4c8d8c6e3232602cab507f6033c09b8c049627033c5894fa38d221d8a6d2c2b31b491ba69af936109061282268c72327d1131626286e91781131626884c517793036324864b179d2fb68b98c0c91fb192c3238bec8dd312fc5e6424d849a1ba447e90509e5b33743ed8cfc9d4f191c7534f2589b2339a666c1db19993be602980329dcf13346104ed78d2a27aa764c1311ea93a3e1598e8e9d4f19243258bd09d471a4452f4e778d2a34e272cc12b2761395634a8b749c9f0acc12992429c972ad48ac4e2b81e24d326dec2b10bb12fae348869517d51f6eac7812b0fb61c826d3c0cd2851359e324864716bd3596492936f0d0d354e3308e67106d0cfe19f861111a9222e1298da7111617720a8c15124ad320e0899568839718d431e863b0e0a04340a280cd0396320a579c64715e533ee1aa855e999b14bc2af4cbd81fe011264ad3812a1a17b2643c60711d5320e2bb822702d531f6236846501a531ee33083411b7931e62668c2298ef133426c8ccc98d72abc7294c698d2a34f2626c2790239303667d8d18980b355c2248ab4976707f42f74ba9a82e321a589d1452b72355a55ac47f1af52ace52c8aed013a32f2557c0bb28cd2ab623f8640952708446264a0f890a121c1fd86bb0a15281e26684e1180525de23380d2901b2034250494189c231d23b1c4cd0ec5110622085c0910f073c069486f821e064a42ec83708a23c52415ced725811d263488a588bb311d409585d88e1b245c320465187262ecc60782b30012327c194865119222adc639813f166e0c149c6946e8e131cac98946b983a240ca309c69125c50e4e309830b0725184e34883930012184c2668c748c270024509864b29b2497c9d48b38833f067c05281a28b932c34289851f18d516fe3498c828b1b1a44608439380121a445da42d980121a4464940158b923be2004c015001219644d982d90b660c5c92d8339106e3c54925872912ee184430f861d06b2070c903885f08fe3744286830d07de109c1c98917023a4f72186c88728950b6600a80090cb200d4107830d08fe227c2c682210b7e173c4a782d9050a250216cc2d9002a00244d9830d0e1a1964309858d029211fc3c5820f060219cc38486b91ba62bf4415889a8b7f00540048659061a00d444f858d044211fc16c820f0b7e173c4a78dd11b861d2470445bf8cb216342df47498a1a214480f45bf88fe173c3398dd123b90c3616c8015001226cc38685cf061a16fc42e8749140e21ba42ec85d13c1281e45f817718e10b66004820f05b200524d9c4e323fe0d141a99535249922661298ff885b300d432c860506620dec9dc833b0456241416c8899068e0d1473189419b863822482c33106760cf4302863311af0d1c627486f96562cb4a1b8ee690bb2bf45d48e55024a060c6e181d51c5520ae5898b2b027e094c7f6478ba6ea098a3a4c9e1139222fc507470d975a282c6418b3102ee31b2384ca6b05ba2ad216cc60505b20cc2309cb13172222fc606458d8a6e41e40e38d56861b2e446018c051626302c23c8f2c801300246488015181e0c346448ab714222cdc63c858d0c26326c183c567060d184e5088c0f0b6613f45d98c7f030631cc28884790c260c9427b4633855649422c6cc0f0562284455b8c55013a163464d86050c6631fc23f837b192e1594a01870d0ed23f1c139824b05424cc431283dd269118ce2d98bb3181e13c4319458d856202742b3825304e2163438483230f7a05f40c185df18fe0f749d54633870a325c63985650caa144423c885c8b1b159c39787310f561c3c3e1858d1f8e10242ef430d8012303c648801518d231cc5d98ab7056628447278b3718f20c343948c970aca184c63f847f0a5a500c9a1872f1b4e326a309c729192e1594159865708f22174319850f2686326a186cb37064a0c146b3400998d20022183cfa30b11002618680091aa600544a08695060d15b61ee878a860f2abc63b8f8b17562cbc415820908fe0c1c0be948f0ada14343e0837b07ba392c643430d98d20c340048d530c26060c3a4869510570acc5578b2f060e08242b6882b2549184e00489048adb2abc6428e59165d0c364a080099aa62a4c2b68c69002a184c43788d705660c3400482b304120c1c15d8fd30e321cac4d9865f0c161ca442983252ade31f24d9cc9518f6369c23f8fae801300248058b2c861b0dec4d9830d165526ce1598209060e3f4c4d98c7a86f7181432f857906f61bba4d9c47f0a5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f9e3338319244200d40ba83970b22490c7f3924ea4a3441470d823d2305493e374866503c20a1a7f3ce57248e119c30e846f17623f9c1ac52438cce0c649108e0b24863822923c625121e561c81d490f83b6243a921c94f0cca08ac947833b0c4a154c3465241a6e2105291ec6250ac23c2491cc1dd008948ce2b989a91c4e18149c48e9d23ba2ec42969342a44324a490bc85117394826a078c04a40b511c9c751f988a610528fbcf0710f147d69ba897f2a9e0d624dbc9cd136e4fa44f251f1a99e4f128f6c49729f547ae3f8951500fd479e0569513115d474e2b98929288a32548e991df89d63eb252fca3f14be0eacab151dd8c3a47c4868486b8326064401680cd04ba21aa137c23b04dd474eaa79544a39f328404e8acca1f7559c87d51c9805e00b488e85ed0b3a554412e51c7865213de0c184f6a38b22a4868825d01a223aa8e0d1f90ddd46fe30e8254a37b094c6d951bba52e4aa4210503b8c3e40ea0ffc1ff0c8142ce1b682fe842311ac859885f0ac107fe0ff82109abf02746af4fc59f8a38ec0c680cf07f5459605780ad003645928d0c0bb285546763fa92a90ac146362dc8dd50ac1462e02592032b49382e31d8597092e13aa6fbc8091bee08bc705503b8c3a03fc4b340158c0a197c00a4e5b9cb64e4a564d41d0cd92626027898895872b1c5618ac927f240ea6d9c1831b65244632a821f12224e6a8bdc3dd0d69288e8bd8a2308f2289226fc4df1dcd461e34a8bc0a2f711dc23a8a32a147428c5ea865317e9428e32a86571a1d411682290a299ff33fc66f4e778cda1f943d4820527364e4c73b4ad1899a2b428bbc4cd15a507e6114959f03f222428bac6d929de0972896c0cf0319008610f813f004142ce2358422a0eb557c64f501f99ee251468e4cd39af60feca2580cf026e1422589c3ab216526666698ce907563192484cb132b5238ea47cd12d121121ae4cc911c8d830274360483fa03e351a2bfc63b0afe0e7425245298cc20be497b868a8117268c41f88f910d624e40458974864f14a4193800c845b08b437a9074a2e746842af516ba3de085c344516983821a2a8b3c4ed22b1459605d818ca2bb17b42f7857f07f145260c881c7239d39fe8bb804d242e01dc20f80bf229135be6b781551cfd454e1599242a2a3397c7a8514f875217aa897c019225d453603b80ef1299451e02285ec943b0df41c08a1ca26707347558d56a25f00ac1cf9574a087410c21251258c92191c682452191c214822d2c5650b49410e90b841e9df7181477d41bb8a5a06ec127933ca07715943654f1d89b211dc82d494daa263a72290c521155909462b981ff1299042e78e810b029e09421dcc861077217aa7e0c0d1045938a622885429b5b178c0a7887c802b15e400a4c8fa076410c1e28dac8d871b0c7e0826b191d388e4309125006244ba710ce211c4638a2710d1bd1c420f2c8df4e2387a20f0c711501f987a094c5754c6ba3a231aa589d4212b2e2c4c80f4cef99d633a42fb8ceea263541c62250b38aca168c60ec91b0b11115667590b318390fc62bf845507e144be2bf911c9193231c46480c6a25b44b4672837d070232ea896c37f07023282892c3bf124a21840688bb2a23b545c2f54e299c520f148e04cb7a5be348a1f8c3f10be1146665b86910a3121e643c850898bb527462e51178b2a174a87ccf371b5e08e412650f7878a445a825d04b25c6327a825c61327c93e9e34a8ae49b47368c6d74f438c5218927a0c61b0c493ca61788daf078a14a40068f4103323ca26c4c861124a43424a8c9511b113c7678d8f1d1f4d3d067a083c51e8540e66bb822f1af13abe82590391b511b0e73f86c31d5d43662b881ca992341340a78fbe85b30b6464850cb87fa515c9b94fe7a4121a32226c44d0abd1d4630187509ddb15dc2cb4da39c0208cc1264da182864b64868499993320fe2629d59f0d3a22a24accfe71be523261658da1119225646d1482d905a3bb462945ffa19617fa752c49f1d4a0842754cea91915434e81e8358a19750b4865417382e644fc0ae8ffa82e705cc0ad90049beb37dc1e18df4929b004c4a686b4a05f45548a783c122b93f9e89c83c922793f662f685ef012214827d6cfad1fb237ac11b90f89f5b44c47d690e49bf737ac88e83c92231247688f9191047a391a487c1dd12cd23fe47f82371fcd23fe7b7814f2009236600486131bf5213687f83c92205206648e88ff11b2213440c808b121d380e2ca8e0292f70cec62742c7a1a637f2065c97b058e032c81342c785960b1c817497b92f6451a586ccd11a2633ac25e8c9a818f031c58645b78b6e1702869d14f078a455281ec0bd019a077a166cedf204e46e477591a723660b348ce4e6b8d22315a6fdc00927cd37a65668ae729da2af26f1c241047e08e486c4c8b9bca37a41e08de2961b40f46fd45c98b922c347358c8a843b08749c9503d9bea0f046fb4ea98472031e06383cf0792452a063c0c722a523261e783c52079231e46388c91d523862865c4dd09963402863c7f925b24ee2855d0ab233942e60398178a167094c56648c991920f0470948c3918646d2855ce1b078a469a1eac37d07a9429e1be83ab07a9428e09a83912a8245dc0278077017e03c4200922a8be731ec330852d10a61e6422583fb0be64286017818ca12b1ea43df884b28aa) (ReplayFast.packedGroup 6 0x79693491ea807b199c01982cf09de0c0408f94ef04c6027c01e833f252e0ee204fc11f23ce00f609885851d823c840068f5d1f023e3401e81e504ee036c15387150e261bc4357820b013e16a43344033823e0b942cb857704c604c4019801b015e487c17343b9844e3eb2019c3b905ca0b3c08f85970c7a15dc019833f00b30ce41138d52806704c42cb85750aee479c4a6807d00b2210c01943b985ca0b3c08f85970aee098c2ba863b0be63f1466991e7129a006c8fe82e685cb5114167866705ca0cfc11384eb12523eb2172c1752b2a511408f894d00fe199c13182e485cf199c172c4eb1d823c847c68d8b047a3d7208fc11f285a172c08f866709da047c167866700260b942d98573072e0b9c1dc87690fe2187c2f588eb019e472443591dd0b920c4483345c98a7246e48d391b31c360f242e4486b86ae13b4096814501911da6009857305ce54fc2f893810026047c333892909da3eb2173c01305ca0e3c71382cf072e245c23f899f0ae60b9c1a383510c3e17ac71283f505ea44cc110440d839a355a173c66700260b941c78e27059e0e5c48b847f133e15cc08f892909da459c096802d192a3eb2172c8cd023e199c081411f80260b3c08f82e709720de4172830106a615842d9845323ba4564725812107ba10343af476789c21334502440d881a1a443b4871d140e13849608b388ebf138466542e78ebe047e4668013059e0b94180811e85cb24342b98e2705ce4774aa882e50c3e453c67d42e593520b940ed8c5885cf0b9c30f862319f617ac666844912d50b9e4d482e503b620c40ee80450c490b963cd8359066a034c237892901fd047e16785b300262334494835306a215cc1c7890d06f2172c5a9866d0fd61d5408f91dd10d654fc2b085f10e7a0ef4128c6911b46297c509411f859e15cc4668013072e389c1c789170b9624a41a98351121a11fc55682e505ce0944016911d07ba3eb439e811f0a061d9c2af4251859e15cc4668013072e389c1c78917155a0b9423f85cb06a60d44486812d1c7609441ee85e70c4a1d9e2298b530cda1f943b3892906f21a444db80a5076926de006840f144204945a348cd8cce004c2e591d2892b24bc130441594ea369458e42cf862a0b3a137c26f04e10b3e16785cb082a2f1424a8b0120f62a141018e691729125624a82cf0ebd1fb610f8eb0892b12542e582cf082a2f1433687e524be23344db46698d2a2b1224ac4950b960b3c20a8bc50cda1fac3dc8b511136087c2b485a716920eac59444958b960b3c20a8bc50cda1f94a7782290cce004c0ba84950cd20de42b9876724be1a4482a86050cfe17ac1ee840d08a655448ba466997562aea24acb51139a2cec4f58a6e882b125425f84d5082a2e9a2d4c12b0cd1125624a84150b9616a4334812b13c60df44f04669908e448433645a98b521f94336862b0c8e39644f745a9a4be1dfc3f6848f298a26c224ac415092a135457e4495882a2bfc2e58b0b0c8e19b43f2877f15fa0df49138b02882b0b3c20a864b092a19a433687e50efe16a40098379244a1a545ad45a98c960b3c20a84950cd219b43f2877f15a216a44e54ad1859e172c20a84950cd2226c72a90670c9619b43f187250fd61ee43f2877f0ad236642fa8c5b06f2165c31a8689064a208c34a8b1c8cd3199c8294495882a12544e5864b0cd219b43f2877f0b5327241be9227139d125616784150b9653bc1148667092a004c2d4817515a1125620a82cf0cd2192c33687e50efe1fac3dc889b0b962edc6e48b4116660df42dd84949b9338dc2fa8c5b06f2165c31a86892b0237041558e9c98b7049c24a4bb7882a0b3ca7785cb0452199c8f38ad18d222d1c53f8b8913d7027410f83191d8d19a626a84bf165516a633f954f2465105632584d90cda1f9492f8f88859f0b3c334841505420b3c2d486950b9650cc8f08ad104064fa438f86fd0e1e090c139821f2b42027465a45a9859e27ac2d48ac98d2a2a2a2d4c9eb0b520b3c325866d0fca497c34a8fb9137527ae2d4841505420b3c1018bab0d2a2edc4f585cb013a372456482729757192c43b93e88cff181445445a9859e3f9c20a82cf0d2a1cdc58389d3165e2cf4325809d0cda1a443f587e316f6172c3dc87891de22dd45ad821f0b520eac76385f50cfe0d2ca5d4415859e1054334c3110616383a20ac2cf18b61a545688c5b059e172c87d86690d2a080c20a8c851756087c9f482af0e3e1c6c652c6fd05ae0574122441598b60b3c34a84c9194a316c26490fb059e1a548f0820327d21c7c37e876b146a172c20a8245043e33f220ac3d107a6105287dc2cf2866316e2e582cf18b63f9c34a89bb151637244664fe78d2a29d262dc5cb059e316c10186951b9239a433687e524be4fa45cc4dc98c8e192c5f24c5b859e316c16785cb0cce1a5493f8b0713a62cf45ba864b043e19b43f287eb0ece1ee46e4889b0ad2169c1d58b5a9b93004c9c4837923f1233633687e524be3ee23e6c569254d0b3e18a8fe705fa172c7f387370cce00d4778831906aa0d1c311861f0abe158492790fb2b5a1fe425c8e0b288219b433287e523ea497c45488cd11361be43e68d9325161cf46e488c7059e2bf2466cd9302421cf49cc88cd118e2e42927cc630c46561a7f3c5cb1fcd490e5ac8183139d3f9e7f386670632488477682291c11)) (q (ReplayFast.packedGroup 6 0x22bc34a8ae11c0a32cc526809d06f62f8c0fc87ed1a611f6e04e935c8be700cc4cf84bb0fb63c5441b85f3127e17d4287886511fa449419f8c7b106e3c544848203077239a247ecc3b182630e46118c29116715a478f486594ee2cfc4ea889b163e46f45b447db897600d43ed868f8c321a3c39488590c160cf43d0896a8fb700cc25d899f10ca23f43ed88b31212080ca918e690e3212e43958e57099a28dc6838bcf1c9e33ca484c9bd22ee3d62459ca9f173631e45d547db9166250448487db18ee2eaa3edcad30fb62b1a432c033133e29dc59f89d511362c2458f82530566272c5ae8ff910ca2da24e5c033133e2c7c58482b311362df42b488fd169e2d744dbc4bf08ea416a4cfc4bb0066199c1bd85d2928327b45e187db179d24264de8a29146e12fc5d548b393f2306c61184bf0b5121b6333820721621a546a481831a3d219623f92091212027a3c7c4cd184912ee3c7886d0d222194a5184bb157e18bc3f288b30f621c8c15d862b0cda133465648b3a726256c6628cc10993198c46644bb806621b434884bb10ca528c459862f0fca13243d8872325720b0c09289fe89934e4c4ad858f0b120de41bf86270cda12e424f86370992233464c48b3a946270c45987b10e463fb2432c03310da1a447328b4714fe199c40388650f621c44138824b164a094c44d86ed0ba52196a658b38897712ec4328ca3144223b626c85a890cb528c43289410e3e1eb4476494194620b0a476c857074d219656789c3070604ac43244bb96ae29fc5a38383074e1ebc3c284d90706542c25d486d8066199c69a80330d2223b45598a5915da2e0c101890b024a0b0c006871f0e1e09cc1388851054221b40398c92921705d46ea85b9130602b48a281ca91db29645c18ce71e4a16a2466c6ef02861d42435ce0516e64f4c5f144d189a21ec23c7c6910f1e399401988cd19721c5433687e50c5e21ac5a348cd93862a4455f8a7f1f721c7c3d688b38b1e0dfc55c486b8f5218bca6590828f1f1a44019866706321e3a42bc38306fe319a421c6670d2a2fac93f8d3d2946402240cc6670ba5201e4ee809d168d1e3e5c18aed14b22acc09282031eaa260c75b47698cce00cc2e942b9a9462ce206ec2b91165028e06e80a28ecf053c7f044c98d2213223afd16f1751132668a84c919391c5626689408e2715cc2f88c8711511bc623a8bdc86eb0dd42f5466b875619a64048df71bc9191631d8dd88b9323b412f803d805a50fa019c03d285a00ca01ec2cf006600f463d88371e2a0cfc1dcc4b91216243c173c7a10ac100f6019803d054f1384309411f9c9645644b78369180900f601e80330972172201ec033285a00cc08f84b9206e463401e80cd0176076c130807d0aba073477b403d8b9600cc08f803d097240dc3b3875f013a4634153894d1c9601f4173866b1db2358c11e8eb685cf0d4c96189ac85cb11fc8fb8aac807b3e8c019c5cb00660b3c173803d0d220c54172864718d10b9633386910d2a49fc6a48f59186d00f6019835500660d1c16780330772047c1a885c916a61cdc322873d0cd21a4401e81910c46072467d403d862a3cdc17289ff147e284c01e89dc8cd30d4415490931d560bd41138623005a33340c645c986aa4c821dcc2cf006617241dc94ef0552165c113834702d519162cb959902d5172633385c9059e00cca22866905ce13bcaca82ab055224a41138645069e077c350c1bf05e9191639b86448cd31724aca80330cce24a42778357059e1cdc17386459a920f7c75580c88b9317241aa80328b930ee4911944500660b3c1548227068e0bd431192f70abd0ee61a8803285cf187c78a40338b9600ca0e5d4cf0abd027e9049144807b0ac408440338066047c1678667007a027c19c883710ba0d6418681c303960ee429d425185ea085e15a8226839720dc19c8359038621740ee8555067e1fd44318fac813f072c01e8033023e0b3c33382a723ce1914128879b09da19a472582db062a027a0e5c3150cce0b3c019803d023e072c5a9866d0b921f9492f8691042e0b9a0e5c59703962e7210bd1e722fa488410b85590c4a47bc039887c842f0d6410b85911dbe21f4705873d241639f2334c54123a21144312409f9cf654748c18eeb22e246bc84391b901b609dc21a81b509e6215c350403d859e00cc08f8667054e027c334833f106e21741a983b909da14ec8d081cd00fa00f2334c11f013e1914180866723ce17242768ec08c8b09848f795468b930b943228af2877313b47254251a07a48549168f40813f0b3c019811f0cce027c19f83390cc23c5463d85f304c20d4c0c8861d0ac2382c17083b9125205d4128924710fa01cc40c43b98b2e129431e90b284a315840ba873d248e368c403409f823e0c048f3894d16a601f433687e524be027c77682630771027e08f894d00fa027c1808b530cda1f9492f91e706f21cf412883b985ca21f4348807305cf2ce4608878f14250b9633687e524be1a444e18aa50f1e29fa153d0c12aa509461808b530cda1fac3aa811f129a01f48f3835311da098c130802d019a0634128409f823e253403e803306a626b42b084672aa6392c2a180cd039a00f6064803d1ec2165a01ecfad09360b82019c667059e00f401984e529de027c19f83390cc220dc113820ba9ea4bdc17a409f823e53bc1318315013d) (q (ReplayFast.packedGroup 6 0x186a23ec3f30fb9105629a958285270a4c7cf43858a6a185c42a4211841e0e12040c3f31c95005618a80150422020425f42118102137c00a80810422159c70784d90d2a2c7420a8b67098a1cbc23e847916b5105626c869508fe10542b6c7e5286619b220ac72d0f7e105427bc56d2091136634a84f714e9078e4e38253135d02060f184d90c92192c0408a8689b300d42bc801509b2281a2bcc1e3002a1a4445f8a911ad62e820f1ca07002a078ca1c803509b31754333858508d2136442084b90cda1f9484a85f50ba618941a3945a83c7281c00a869114fe11a459282531cca078c9fb8e5a872717d484a4211802a08441c984bf897e22fc56444bfa9061a54a794393802a08442b38e0f0c961a545a68b1d1f1626dc5ad437b9c0a396a108c37b0422281c01a801509b20e4c45f8a07097e520c10482b127262bec9e844bf95122a0451b8a850fc212e435c4393917e26c46b589de86f700542b38a07006a08441bd9439097e13641c98a6f162e2d245a582b3030611e42bc43938ace18241598a6907262c62304c9b7163229c45ac924308ee15e69388da489b311a430483ea897f50e45338b0116060e4e25f866d0fca1ea4743437ba872271c4e289cd139e0acc4db4211802a1a441bd8393117e08421c9c9ff1ad6270a1bdc56716ae41845888b25056626dc5b24015802a0dec1c98fa70c5e02043f2875f0cd90e4e50386670b0a0e4c379865f0ba512d62c285d287271a4450388430d2a15e430186ed186e4104125886c86f7005450380350d2216141bd8741096a0e4c32584e10cda1f9492f862f273204944df437b940e11a400a80350d220dec9dd90331e12077472984490526088491e8625096a2bdc30682af04123f4c6a6437b897232e44f8866d0fca18bc5528f6315b102061048080802b281c00a889b06f6419c27e86f30c0a18d432185ed049650cc33687e50e5a1a54262c9d3160e2c748a98b6686f7281c01a869108d250e43a08b1106f61f944f4437b964a0acc4ee87a90e5a0dec5b8818306462d9412584790dda1b2c2b28b8886f70fac352860306f23b3c5c4421191da2f2200ac21109b21b1c00a85850d2a337c1dc8392802b1a442c284c50c961f6c00a8ae906f62b042d4866d152e2b0c3f24015855e192c317946f04121a543f2871f1fa619b43d685890ac6338c44883bd002a3cb426d47db8d22281c27e83f30dde210a262c4c50b52461a363c2111136383c325906706f61a545a68b1d16b61f6c5ba44d993d63b5c3258695144e26ec4fb8209279e39a2108c6c70d22084444d92c9096a192c9cc87230fde334433644b5896a2fea108ca0708d200d4348866704221d0451884d911da2b3c5e48c1f19b2258c0c18379278648da26cd43916ae2dc426c88728e8311a43a0938903b60d3c63149f1938627744ff8cb9041239a23a0d3c508d218149c495870a6218cc15480d28d8f16143338a070d2200d452d86c7113628b44f889fb148e13643a046c7940e11a401a869114be298c3f286c70c9627a633684b90ab648f42b082a905560a4c72946c793be27944d889e90562082426c86c694c7497c3178f21273226c252fc9dd138e50e44e289cd13a20acc1bd8f1d0aca275a52dc46907d6181c5318609921e55ea303c3eb0c06174a108c469199a0fac1f986070c1213ac1084a4d8e7e48ba1f5c469199a3cec31986251ca60fac1104a37936216a45424a219e6e1d0a503c58513c5281628b8a3293f3076c91c49eb8d2a274a4f1c20f12110dd631d83749397147c78f49bd840a09c24cfc6ed2b3e00524a0c667127e49fa488ca7127362d7a484c3150709241634683590aae189247ec4a1101a3f2c24f48b79d3a18942338dc090af161442b48658aca24423f6c3911d491f16181902a865b1204196430d88920c32073c0e7116d1e3e19c8d528de74e1c48240d98352036213ac64d04e91a8e53d91588d1f4284900462d8d2228c22f9c6670631137e3258e0e89ab38145708cb31a3234cc74d93b489774e1434343b989aa16a21c2c4bb0be60e141dc85b3127e3c542fa862d040e1a5434786a30562137a351d4831fa634e226fc93f0b66308432484df1ced1a3e54e806b15c518b644d8fe7040a396c34a84f784a62c721dcc4bb070a0ce47288f150bea17cc2d984f7040e0cfc49f85b30672394463d88370a1e3c542fa862d0c5e1f9434780970c560ee4336468f8d1e0ac47e98d0d14b634940928ee28d1f30943c787c48c5b18b404b821d05622a52316caa100d62bba27bc89b0ace13dc1028e5b043a094c58a83e1163513de53689af14e229cc3798a68870b1a3c2f984bb0d46081c34a94f3012e3f4c15d871f0e461eb438787ef0b12163c2b186270c5a0de433684b90fda21941c2896f06f633fa1c2c8590a1e1ca419283851a3630cc5f384f714a121964328cb5149e2244435c09d04963f1a3f6c7ed06f62b8a351c68f097617cc7f382050d2a2c7459e89d3160e3e2c04e864b0d462dd41bd889b04a6521a351c5652736087c48887a70e4a1a8c16b84af16b521965f390091a711fb654588bf15c91da618c83588d1f12ec01a868f0ed11f6e1598565136d17ce25d80330be61fb42d98f110d2a2b847028cb3149a30bc3ed95228fdb17cc25d80330fda1a545708e051966293443587db9d361f6a3f6c0330c0a) (ReplayFast.packedGroup 6 0x45e23c4c08f0bc60c3c5b78a7d0cc23c5441b85b30bea143c591914913b6125444d951b00e6060c6d98db5050a2d122f2c08f02a20fd22f1c08f061e49fa26ac6d9228d062e8f785e503165492206c30f16890ff61878a7c87eb0c3c5c043f18c92191c67e43b38ae641020f6c1ed1929023e2e79301011d09361fa8bb2847f09347004239847208c411f8dc6818f08c4063408f8602023c78a83390c3e27ac1ac42ed85da089a17dcc7d084d0bb66ef811c811f023c176424187660902176c3010cba174492d89eb09ce0bb419b83470afe26c44fd42eda4b60c0432e84e70ba205441ac955705560aa431188b10afe103406781cd0bc60ff426a830f167e2cc45b48d372362226a172c30121f20c3c4ea41638602364a047c3010cba174492d89eb09ce1d4c3cd816308fe023c1724163860227ac3a9879b24b6197427381630c76210424c813307e232520b1c30113d61d4c3cd8359066a23b405f925b0cba139c2e8897f13d2058c32282fb0be217b417682b50c3a241c00f83f9050a21520b1c14506da006c90f81628ea7197430f8e2513be26da1c6c38d072a245a386c397092e0e3c386470588d22202304c6630c1112de18788a6896b024caac447da652163a1edcc4314c2344c69582b11dfd0e9e74382530f4e396c1d2c72b0bea3bd49894383a46a06921adca61025633aa137cce902562972047c3f3011e4e9c377863d0c6a3aac3824251959a04ac4e0415182a20c5418789db04a229f41ad889b2a36159c74387a70f621ef438885df04de0f74049809d1d3e2d121adc4c902a212d2128c30f062a054453e820504a2226ca8d8e5b1eb649fa128c1510b6649fa11dc1d12791085e1878b3684270c3c5bc4151842e084c180865d0cea138c11d80c1004e051406180910052173c0a88227127a38ea109d25b0426139a11dc30f1109084e2c28217042602dc00c91fd018a030c06080290cba0c0443385cf044e191443682351d1a0d3c12842178602197410b85cf06b619d4271858514be0e9c2c2820f026211f41cc830f0476291c7f28b2707063d5a11dc30f026212e41c0807310361d4c1eb83db074a114c11d85bb024e0eac4e7423b9eae254411d82fd1f0911f62c2830108d20fac1278ccd0c3e544c14287db053608d21d3c4b9144e0c3c5a88a6f16522d249cd80730756194c58987af0bea1d5c1f58dbb07ad093e1f7824f0aa611f21adc217145a0546180858514be0c0432e86750b9e12e451b815106b60e041878b2c86b7161424787830f5a0e9c1ad8e6f15b50546503830f14d62ccc59c8b2b2736193428f87a70f5e1e243c28151096d291e103820514d5281e1c0848f0f061df43d68789074e281c2c58565061e29e2503ce65040e281ca7f8a70945b0c042c2865d042e19d427185cf097228b45238a5f8cba173c63d833f067216cc52dc57f1161291e1878b2914de2d245a88b5727363b54a7f4a3788ee11d41878b58945b0c3c5a54a27840e37ba503c20714f127fe8468edb0f0527c6103820514e5056e99f926d26a20be4066814482af055c6e2815b1fa90bb632e802d044e2dda10bc2ed24b60c044f8821704a2139a458c65d189a0bd2128c61f1e2a0aa418085cf24b60bf42c2820f0cba22c418789ff1b2612641a382510e0927fe2bf840d039a34dc854816d1bd9178e4bb85e2842f197481e9215069e479417c82f50b9e085a4f8c2ed24b627c4273925b06020d6419c85cf13621e6c2c2820f0cba15fc4fdc23513d212646c949b180fa4aa4a8a49af801a397c1358f7484833d4c1208d769163161470286931cc9178e2008e5287e300744fd43b3847608fc6be42ed8602173c32e82ed0552187c7128841024626da176c5b3060227c492d84e70cba1e6c1ac833511da02fc17688410bc625fc1d9891522ba187407f8851125212921d9c3010b9e27c43cd865d05da0d64420833511da16141f8828518fa03fc053891711621c140868163841e0ecc0b1816d136235da1d9c20f13620eca176c3010b9e27c41ac925b09ce19744d782ed13d2007424c89fba43e364a4f8c3010b9e27ae81e83490d4127a693289ae8d43197442182270d4221b2421c02d056a210a11ac9e9046908e684f82391b89055e0ab816d1b2908d66f182351bb527a611d8231047e37c24efc84123e927363a1824d846209324e3cf531aee21f611b8f4e82cf059c43e49c3a81e2c824dfc02d056a14a24dbc3470bda38940b549b1841e38143a181d5076926be113952d21a51a9609289c08b07060c5b7424f87e6433c28586370c7e3aac12782f88aff04cc2c1814485cb0b943528137031a006c2bf45e38bc60b924bbd40f1cc123b6069804521822eca43cc85d0a7620da439c537106d21b6a7c943e90ab029c07f45e38c762fcc755887888c721f40ad85e287db02fc1f684631ca515e6271925a88d70d643cd833508d6157c0e5857890874d0417c48418cba18ec31f8d86881b3aac20686a48fc30e0459d469986fe1a64419452b8a564c5c72e430784120c1a3eed10d22220f2464547db98fa034c8628e52811f433c82081d7274e2abc0e4808e8ebf41d46a746c78cc23bea35cccab075632fa352c47f10f1185e15a802d0cc249943c740fd81fa25da304d3cd021a4cfa2bcd2951ca5137e94b929109b303dc21344c583b61e6a25fc0cd019e)))) (q (q (ReplayFast.packedGroup 6 0x163460743ff87fe080407885d10b96135410b85d118aa284410092b90e421b8420881d1024a069404e8ab68823080495c871f0f861dac38785d118aa03c450885cb192e327c2c9809107ba3da455b93ad013a09cc9c8841104e20a8464d904b08a6092c86083f9199a4aac07f914689ab1a443c48c990c8e1c5473443ff81e217447088b3683172ce495c8c10807b02447b483ff07f215cc06880bf019e451c36c8f6907f20ffc009818b007a0d44a9f403d817e15cc04880cf228e034401e825c831702440c5859324d60ffc1fc80d1017e033c26a418baa7a004c2e888eb017e01fc38980cf03160074016814b063204b442183551b2511c64038a7e86ef517428440f186ee19fc078934325ae4e2423885250db111c6296926b1e9503c61bb85730c0a219c33f87292686112443080910b2e00cc47585030a6e14b411083310cb21ca433093890a4a48b423880f100ea09740169445029621b424e8fad076a13142a78d0090db368c4f989c113b628f45088a5d04060eac10f90de90cf215c2cb92690fe2189242bc0b5265618921bbc85706d20ddc433859690af215c1fd4867a4d6554c42bd44b08961a3242acc97193e17dc64d4843846a38220c5c18b23892106657851f194d209e70b8e1d09e636da386c70d17da342a40bc5b7077d0e4e23483930c4920262a98f031add1d8e3b195708fd310ac20287e88ea7377c909470d97da32da255d35f0292006c79544a9a32212ac80e84a920291316262870d0ea608bc6fb84ad1b2d1d4e6f284ad1b291c36404823d046e3faa0aec1c1038641e2064c16911960574782402381923c043868b6100451c3678090911ae917062e09015203239d40f490128d87447c8c8822f22c117060ac85c08d4343846b244c5898a12b47f78fdd1b35170685d8ea1216a07a485b44b389663eb2226c5550d761422220c5c108821132322c621102d16868d0950e8aff3e846c0816902a6367a295c0091926215c62b42d5876a0b543614525817a460228ec28f24990b560b7815905aa14741358d54898b37dc87a410b91424a3c926402182162e8c5008c4718a2008462444b7843e04fc78241979b5e065c1e482f088d7051c1dd80bf0a49118e2d090aa8873270c1dd43fd9b6e42141e4908087db3b946b183c91dd10e8602e80631c290e7e3fc92d90d0d0c9e4618e1c8417198419c820b106d0bd609a803285cf44e421c914082a33e5c7c883c11f25031e31180c6811f023c0a88315096d05462e88151011e0c3c44b42e5945e266422a91cf1da109e665584bd18a9093e22b90a6849b0c9c17883c1032f065c82f81971d263cba0fec32707be0f0c17841cb8a262812063c0c71d51064664b84bd19d105b633085910e19023e18a808e82cf51241be9204811f0c0404781639e2a0ce441b8661137e4ccc105408f811e172c0b1415fab320e8411340fda2be334a047c1910602023c07e8db90262057c0b382ab168613ac03e8f4902da362a0b3c4c506b213ac19a82e70ab9057e0c8808f01fa04c46dc83fd03b607740b385b9001a0d545a184eb00fa057c7c6814504d640047ae4167826236e42348e53168613ac03e81431f763ec46c583c9042d03f604781630602059c0e582ab049a242c1a38163011e03f4180862305fa157c78481cd05ea566424e8d9281fb023c0b182ab049a0bf4154819107fa088407e861f0abe085c22490d103fa0c3c0398b4513b6546c6af424d88d20e4421392cd251204d20e5c4c506b20cd4126890b049e11bc07f81cb10a224a48a2424f81a6119c7a1855e839711bc0e5424d86b20cd426283910fb611ac0e2894c82cf0d541a481630322023c0ed81dd00fa0934485830107fa093c04781dd03b60c040b384670ab2034c2508f271c61059e0478163049a242c0ee807d032218944fc91ef06020ff40b390010b2a4d0413c84a482cf059c120424f86da0bd49c092e708c509360ee84690722109c42a9289208906462e8816382c605442e783f482c7023c180816314be174a0b1c151049e0fd404785790cba0c04098839f0322058c05d84c500fa188c6c981cd19f5058e180816305fa15fc6c94163936215fc0b141918602023c1cf81910ea613120c8c08f060215e40a88131073e0fb415482210c3e0bf47128737049a064417243ed8602023c2bc8151103a04c41cf88410cba083c1ac833511da3a741f6818d028a19140b1921f252e007472f8c950e0e27347a843ed841e00b400d950d243e08d21cfd25b03b615542ac8cfb06921894436829b0d41093e2e9808f0af211a4180839f049e0fb49e295b10a56533c1f48e53104e4532295c3eb0a56187ca95835887db496c32e846903b6155467d83490c4a21b4421950c849f15e492d824f07da21549e28753098a150a42ac46913f222f21cfc01b005e0e7caac8791229a4d5c03b83f323e121061878a7690372dbc4ed8a7d168a2c8c44d951b1b651ef60098c9a86e31fe443083bb06e2141a2f2c8610dca538c20f42138cba3daa047c213011e1a542f2478986222ce22f2c311165d023e109808f042d084e18a82128bc7198430283310cfe1a1c868834112fe112427f853a8b930fcc71d42138b92023c10941f583ea176a2e4c30f011e178c2f285cb170e1e24330889f06022d8c0a384c307560cfc53e833910e616cc27685c92a36) (ReplayFast.packedGroup 6 0x44ea27bcf65070644ea218c4f700c213dc05f91430862117e7e69136886314fc8a08273227a10c406a83cf1be603d407580f322563b1c856840b071a152c22f453f84e644f421884f701aa02fc05d85c3028644dc89d83b7079e0224202802f003e37cc90180f501d60514856912b1d8e3fec1c6827d00be06ac94c44f784e644f44ac9139078224a489b449386d2228c1fd839d224617542ca825721b50e363b092ab21b50e0e0cc9071021e3dfa18ec95d22450c362c28008860f0db47fd42c98c3a450a160c6f902c239047b2427381ee03ec137c0bb1be642b40ddc6f902c206ea10acffb022b045481641bb86da3d920d2c02f2b5245141fc4181926217ea04ccaf114ba31045c382151a8a02641838d4a81330c340dd8cbf1882297404c8bf5042a35140c08d3b170e1a4c6a781a51a4e060ca728c9705661bcc3028d0f214618d42f684c30a2211e4125941f24920b248584215842a024c18681bb197e060469d8391084e09bc0e280130c3a1a4c4548d4f125e1b62137c1bb197e0854049830d0722109c212818109da463a10acb8714ba060469d809903222fd20d2c1a509fa352a0ddcb8701322fd452e8af1030234ec04e8191824a3ee40ea8382830302645fa8b87055e06446a294e50302352c0dd826f0b1906ee0c08d4b03223514578809917ea2e1c68794d51a4e0694620418195e202645fa8b87188206040dd8d2683032bc452e8b8701322fd41c68c4103223514a72809917ea2e1c1578a5d042a09cc6938183063a0604160431d824a2972160c2c10e321c8492286e109f6068c0cf87d6842b2e1c0c88d4529ca297404c8bf5055e09bc16087190e5631044ce87410c0e353c69381832569075e3c28492832308546938a5d01322fd45c38af11882060c18e81d71a96343c04c8bf5170e0c140c841d7842a349c04c8bf5170e29745788c41030636940eb872e87cf09dc073438d997e027491b818318810c76a0a8cbe842b0854139cc41170e2bc404c8bf50377343c52e83051f721c6439087250f0a1b5c400832919d2353c23f81bb263232fc0be9414842b2e1c52e8af101322fd46a58c4104a609cc687830d208a2ad41828fb907ba1c7c38c87c30e4a1cac2ee86d7042a17d419295891a9d09ce139830d99d202645fa8b872942343a139caf114ba32fc04e8b8708fe245490481250019075e38e93e8834b2bc41298b87055e11fc2b394e528061cbc3e084f71b49026652e8099197e2bc404e8c4103ae1c84370831d136e06940c18d2704e60ce472881d51a7509ce6208a5d013232fc5c382b1063a075c39086e1136e060c6938af1013a06940e8817d0e3e1c3c3d6808f133a353c3498d3b1a1e3e94674820308fe355c485827104e6325c286852f001a092c15084cb29960c3472088511012351465e88a8863b29740928b8683af2bc46208b870562023ca13409998822e1c158838d1a8a026452e808f29ca4ae438c872b03ae092c1de90b1063a05f40c183251a4e0fcc9d3850b0c6e18fc2438e6683af0264620808f0a7e349c1f386c503ae0fcc0be8eab0c7a18d42f792a5064a543417f453f9882023c95c8719248a026452e8183254a14fc2f883dd09f2143c33d88371a9d14fe0478c4125721c7c3d6838d1a8a158c2c4419194ba14fc1bc839119d2064410d453f94ba004c0e282011a4e4ae40c184790e3242c4922824b22f613ea1c6c09915e22974620808f133a2e1c10195230e321cac29f824b270242c4989817d0306349c0e283f3274e0e342858637090e0c94733453f811e2bc45c395230e3249142b986b503ae0f74693818309f6060623c8d0e813331046a58af104a629745c38709139a023c2a782032a46558415182a521621c7c38c85670ade05f40c1817f03021c3c3e1872b1a8a349c13885dd07de222c049809903360f749b784250a7e14341ca88c11ef91c266a58af10bea3c546a78c41011e094c10192b90e3219e438449d5868e18924e6cb8714ba098415482970c4a11a469d8c971c8631024dbc1a3013a2bc24d8c5d1001126be4d789c9024e2ca24d7cfe5024a280a4a8c595073125364f9812b178d11f6095847c898b13147d6493d968a080c55e490789964972476c5031e950d7e1af84090a9252ac05048878886221a465c49d2ad1230e23594e307761b94017935f1d5d22f66d689af22a1225e00e9354910b46dc70f83c923552206278853890ff13bc0818f9884a3094453e486da21246141358eee8eb3081c38941858e2606141038a7c8e270614575458da7960b0212cc2af043e09649f444d5965613543ac8ba70e2631bc2d98c710ad23c542fa858d1806558455547598eb231cc5558c030e2631bc32a82af0b1a087c10193e90e361c7c6528e68900f04940ea92628f7b0ca441144d598ea1d6426a478984a621fc96047598eb217446364759840e1634601871300d631ba389c5cb001231d434885cf18e516360478303174d153e101893a89ab1a4463943c79bf635cc1e983c71bc9104e26594d6882348b43ac8557135a118a207cd5b1ac208bc6ae42d5872e049420883792582003438f849d24321dac20782d51579104615883b5033a0664960925906450ffe07885d10b960f741ff8033193e2cdc62a8c971422085c6078ab72a46027438f876b0f86104c9c883790f790ffe07885d107fe)) (q (ReplayFast.packedGroup 6 0x1bdc7b24001800237cc001913f02e605a47b280bb06d90006001913f000210c4139913d01aa02ec07580f31d8e42b42a6800b226e102c002819d03323d94838838300e244ec278842b149a250a002c0eb1d8e09cc89e800b226e102c002913901ea44ac21890310d6e1dec4c380e32285002e0029139017e0d9c40b400581d63b1c07990ad000644fc0008273227a002c89b80050806101c89d8369075223b42789071033206a403781870202041c97b8ffa80df1b6c3bd8b8a800b09cc89e842d01e642b40758ec7000644fc000843101763ab43ba87730e961d6c35789531eca01bc00283af095a0c1a037c0eb1d8e03cc85689531eca035405d80a101460664278804780e241c2005c0f3215a03ac763843104e644f4205803f1d5a1dd43a58745125602e42468ffb091637347b240038002002c89c806f1d8e03a4076913704e644f420580f5225610c40019143130e1dcc357838c8007018c139913d085a102c02391350006171a023c0f3215a03d4895808301ca1ab41c64003807e09cc89e840b06ba10c4278804720e2140c89d89430eba1d14001830d0711011e139913d081603cc856843101aa066406c86c90202041424580471ec903b649480e8800703cc8568273227a10b421880d501762abca67854509e2116c3b986d50eb61abc051843312a6000c89d8f650a060e0c72090711d2a061a074c06f1d8e002c89c8001086202fc05e80b71be603a4856890101da210c0a08195226d050610080b7017e02f48568901225609cc89e803708620d740da86b10d6e1d2c3a2877b16fe05041c489870ca6169448d895a836b02dc05f80bd120244ac3e88267000d06562ca80091d7503b6201800100de3b1c139913d080e44ec20591372b2e02dc05f80bd01d242b448093891d7503a60e8800e8147035405d8953014210cc27b406f800203ac076800e80bf05547fd400fa15a0b046f9400b800202fc2db87f8800302fc000800b227201840a38c8d0b59002e05d80bd017e09cc89e91410a9642b442f8ec701e603e4005913b001e100c205913706d21c04421400f801644ec05d80bd017e09cc89e854b215a217c763808301e637cc02e80f9225610bc218800f04d6099c86d912312ba422c8a185d504fa234c3f9851b0bfa1de2007c0bb017a02fc139913d0a9642b442f8ec701e637cc217843101aa3c4c3e8400b84e644f42a590ad01f244ac05d80bd017e217c76380f31be610bc2188361080e002c7a386b10d5a1d2c39f89490a220f8a005c273227a101c21880d5017a09ac13390db2246422c2ea845c80034504000913900163b1c02f90ad01e603e400780a32275003e0798df301f244ac0078273227a10bc21880d500de116c3b988430d5e1f44133831c80df03e4895808300c609cc89e842f01aa02fc05d8403081606e489b912306d209dc1fd85d500de4a7c97c92ed116a06d47fd8df920e101be1b482570e02436a02fc00f0106018c139913d085e10c406a80bf035e017c03792ed0ee203a494f845b1be6100c203840b01ea44ec89b912b0096124a02fc00f04e644f4217843101d237cc07a912b04ee448c02f87750ee61d2c3ad86af037644ec1b08407129215241f184b120e213c40ca8ffa837709cc89e80bd0bce06e43b0908b21b506e6201840b11460da489b40e980da074405d81ba81cf232c89b400fa286003c89580f501f209ba007c08300c609cc89e842f0862035413e80e90ee21e940de8e79037244d410a90708017000489c8063228210c4139913d01de03b489590ad001e44ec044800b228609f4073400ba2760d8407690ad01de44ac0758df300c609cc89e9141086217d4005836f226d002e01c87e9080a1dd43b9800b047a1d143ad82770712396c5c2436fa276022407690ad01de44ac0318273227a10c41b783e722450dbe02880ef01d63564421400f84e644f4217843101aa118407680eb00c609cc89e842f01aa1dc41f2845e80034504000800f22760dbc76383e581d603bc895827d04ee450c891895d10850dbe8a08273227a10bc1b786b70ef6017a1b7d1410002003c89d836f016e0f946f980f501e644ac856827d04ee450c89188a30bce100c90d876112a6436c7b2879f03de3be21f2c00f227615bc89580f9215a0f940b08f648adf0dbc13e82772286448c451840305461f421f2c06d017615ba007c273227a10bc05d800f0ee61d6c35783e5225603bc07c80f51d8e42b420389531eca15be1b686f887cb09cc89e827b04fa44d48a183e5128613c42798faf20e1003e2188273227a035422d8407080a3b1c89b80ef225609f4007400184e644f48a0842f00023b1c07580ed00be37cc02e8273227a10bc06a877108bf39e437c81159d5641c202fc43104e644f406a8460800309cc89e9141085e10c406a80bf010600047fd805f03721e943b8845b0816117a000c08304e644f48a0842f01aa02fc05e80b7000242b407991e51be644ac02e856f1cf206f483881152269003e00791428adf10c4139913d01aa1dc422d80e90816450c1f2c00f226d028e6f98037225609cc89e8431017a028c1338843000f1b648914001810609cc89e9141085e10c405e856f0e7e01bc02e8001000e37cc07a912b028644ec20380a307ca09ac13385d521b6422c891456f886209cc89e80d50ee2116c203853f8286) (q (ReplayFast.packedGroup 6 0x15742b989a901e204541fb852f022e16541cd915906da12ca08bc57325de165a08ac61d115215cc8ee85430b2e033436c41138ae626a44548e9d1139043e0878e270b96188c30f8e25068e33ec01e84490a5e0882088c0330b2e026451e8a2f06f201b4401410f8c3e4342083c01b005e40049c14105902249ac1fc41018722174a07cc0bd0176029c17d40ed88d216542e58427009e4532074c2330b3d039e6e58db71ac638540cc806c81c7399457682031705037e21195331ca50366177811c81af023c18a954881ab299c57f93ad1e7d02e60938125160102ce0478dc281472c0c588851f16090286312924d0c6611945d8409b843e0002037c0330baa2d8c56b825300de537c0369209024a080c7a8406f96c6080c876406d947a0eac508405f9ebe3dc41198d8c80bb0eaca6f405b9c42096c87783c523ae19f48ec404d958a0134837805b169a01745e0808f0b9e306466e9523276e4fea02ec05d00b71744837804d809a16cc60c8bc100be172c2e88cdd19c2191c1858b4d0406016a02fc04d0b662f0466d801519c201762e78cdd169a13449fd404d99be01346708b4d04060c4460c82b1012e336c2e58cdd0c8e016e0818e68809b337c5a682030ba2336c45f8bc1074e3062023c99b2b5a0dda01fc20514e100ee1208f551f0608f46bf403996f20c0c5f4400f839223b402290d0801710646ea40078b2253da002c1c31205000e0e181de8003000c85680051be600040b9913f02d24dfc7b24001800a37cc00190ad0002002c89e855903be40f40078ec728ca100c1aa912b00721f443b08267000e436a01cc003215a0004005913d0ab2077c0e09135000a37cc1aa912b04f64d2c8a081a7001e3b1c06b805d01061ab43d2843d059100de098812d0226127a007c00b227a000c8568001252e37cc00781df0ab244fc0b9816926a63d92007d2971be6000c85681bf001e3fea005c0370016000c85681db252e37cc95993571eca006c0a781451ff500de0059297000642b400081df037e3fec0058df3001f053c9598f648017003c000800b226e01fc90e88428017000400583cf00fa37ca005c00b001f000c1aa90ac801700146f98ec72256003c3a280051be644ac763800b001f102c358875d0eea1f443b0898704ce436c8a1912303de257414b825f227617548e6400ba25637cc205803f0106000c856874b108608f40058f6500a6003c01b913926fe01747fd803911a601848a14039827a135201bcf650172122c097400f9eca01740178101021a043c7fd90710362234c8a1892722720d7421683b116fe0e24329856b183a1692005c003215a053c7fd800f2272002c9a0802f023216b41dd400f86ba0e242c28edd2681000e0018df3000b000403e400383a201b40b086f91eca0434001800526be051430480cf028d001603681d102de44fc007914102c23d9437c810d01be44e400290710262122c24e8d57226e026c01c835d025a503c0268ec703320d7c364840b2276100c2ce913c800b01b40e881611eca1be4086892c800701b40e8816f227e003c8a081611eca1be408680df0c7218f40018ec7006e011c16282eb056a232c89b805b00be44e4173803b022a45040d780df0332001201dc0cd026500160be91352282017401d825d22460a04002405f9d5641c40cc835f0a7d016e08688cb226e01b404d83cf227a503c982404780da07440b08f6526c21be201dc0e720e244d401b8083228201741af8e0d22761d2c3e986bd22460a244af9142800701b40e8816100063d92002c31b010a4bec18d808503120ccc9428f448007013490c86f88003001476380eb1be603bc89580032282017c8568273227a10c401d8001224500ee02e808707cd000600081fb017a0972002c0032282017c8568273227a152c217843101aa00ec22d87770dd607640028f6500be42b402d80bb0332011a01dc273227a102c0379136800b09cc89e80032282017c856854b085e10c406a803b033a001489b806f295a0282037c05b04e644f405f8403080e23ac89d405f80be3d940798df30002053c0058ffa80bf000402f806f03e20832037c0f301f2210a02fc0f901e6014c421405b8006000431f8509000202ec783400b822e4d02002c40b295a40c2001c00b000642b400080bb01d63b1c0518005226e09cc89e80eb1d8e102c07a912b0002000c856806f086240c435686b70da61dec4c3914300b6335469685c71ff63f24838405b81ea000c1ac40058006016c6f9805f227e03d4000835919aa0012051c1991e0e41c2037c1ad035644d466a8ffa80bf000c85680010c7a18e405d815902663fea02dc003215a017c000811725ed002e1378003800218f431c80bb01e637cc001913702663fec0b9814f0aaa3d9424e84e68007000c83880bb017a02fc42f8ec704e644f4205808301e637cc02e80b7120244ac000863d0c7210c40998ffb02e6053c0d88f6511a6450c059913504f6002c135870321b5002e139913d081610c4041805d11a6450c0008639017618f40998ffb006e016c3fb91390f9644ea001c0bb017a02fc42f8ec704e644f420580b7120244ac0798df300161f4435680030e7e15548d0828b09e201ba001c003227d002e00086390c7e02f4133800a80df250c89d400b8246448a002cffb125200046f9814f1eca0444465400382d2) (ReplayFast.packedGroup 6 0x3142988533034e4eb409a846f255603fa09ac9671b82034c78a829e818b172c00c800f031204d425f8e288187330c6958c4314c22bd404e81831d31006606280c10a86568c06280c10a86174401480b70032143c106814080c7018c06280c10a8617d4ad1402b818600a4113802b018a0edc05b801923fa00cc4ce89610cd624820afc28d02bd018e2e8800f00c606a40d385cb013205a4287805b032a44c20d4c5cb0313016c019926b26de069c007945700b600cc2ca8623265626241a883150311069e29885330441018e2fa805b001e189474e85cb08ce018c019954b035604d602d803310ae16543128e9d0b9617442a9803d026a0d640d380cd039a4d4418c8f0f093e1d3401141a78c4a119c2a14135a002154c4438345066a4d3c0b84063801e00f42fa8e9d0ba2189423385cb0132069c2a9813500c6552c2ca8857035206ae299810f1b820a7c3d041a990aa44c40b48463032e0d1433c8e20834f0c040478359176203960b480e50bee06761818bf881cb023ca7340638bea18942e581351d3a016c2e880ad1c920264229803d001e15140cc86770a661e84031833b0d120de484d40639c92143c072819d00c6226c5b78b4504462d8a0ceca1f14c228f41118a4881cb310c60a8c27044630aa031c2b100c62b746589241284d018ea2b8e910a1e060c031893d04062bd41118ad680c741a4952904f20ca018c21d80e50d2d06668988169032e17dc6618d2b14c22bd40c1809d04063a020cbcd2f14ca2be4a8c81832a4d06561588195198e354468b8d2f14ca226457c41958bee19e41ed4169913617dc5c7413582d249ac9be410f8a660cfc3d0405b807a003c23493c52066016cabd85d101be48ac27540df9ed2483a02dc5d101be00f481985cb08d2003c02d9533251204d427540ed929a2c3a02dd559072200f402d40df801e03b201ec0df0b2a043c01e40458d221d8a01ec5cb06aa0d4c01e800f06aa037c99681dd269a49ac91f954b06a6174406b85950b9601140ca83bf03121564208869115721c5476f418986ca06220cac00f01be4cb40ee934d008a0d54935923f06a6174406b859508ce18941b289270313231c73540458ba2172c04c80d706aa037c9968595001e49ac02285590c4a17d4493818706a6231a022c0df24d617442e5809901ae0d549968595001e01142ad862526de17d48df8187981e326c55b8b37022f15a4ab0404581be400435d800f0ba249acaa580d703ba4d3499685950b96080423385570c3a061c9be8117082226b464f80450cf620b20c3c467001e554a06fc5d101bd05a69be853d02d105ce2b481f50b4505be49e859e82d30dcc2cb41598c9a194c68b41418b96003c2fa89671e7600cc04c89a3127225d44598960825f15d42cb41178aae119c2348a0f0a1104161f683fd0336263a06fc35506a6037c01984690c4a3cec0ee807d03b604143ed40df81ae077403e85cb03b6003c01e80df0c4a11a423385570692554c16d88432702041c898885500e61b3a089d163220d041e8c29109047a387a06fc1dd00fa037c082c29b1085037e2e581dd00fa037c947884281bf076c00785cb007a04144cb861b08a2430422781dd00fa023c06f80ad23de210c113801d005a04b49a08117007636b455b41058186031430d403d83ba076c01e890f0c22183c01a8863041500f61a48904801f389c0078469007a0414083410fa6b25562082c355007b00f42b9800f020a4b340778597072a01da082c00f08d255641c885d12a5d00f60078573007a44a42e8805b88d254ba01ec00f08d24e249e285952452556402794cf00ed003e0078105007a016c9ff85d10092014c00d84eb0aba4bdc011405b820a003c01e93ff0ae6015c2e8812f0092014c08785cb1352051c089861d0ab2155c45490d1212e0ffc5a1805b1462151a01ec105021e00f209eca2f147a287c03683d4825f041433f860521a2045684b80f08227043c713810793f21892082c00f0ba2007408785cb0ae6165c64a804b072e2d0c8ef400fa43e003a070cc55156e284404e8c65020e247c59b400f801e174408785cb0ae6243407083ff0be24e04977803318aa2adc59b8a11013a080c2078eb1046e3ad2070c0e1021e24343128e270eca18a44fc80fe81c3003c2b9810f1352389c237861d115243441ff8295110e044a022ca11181e2cdc9578c7e807b15cc4d48104801f038408a85530aaa003c08785cb0ae607b43128e27121a03fc31480450a5e00f4408400f821e038408a85530c4a1554713800f121a03fc3148358801f174408785cb006602642b9859701c204542a995510aaa26a40a38e2709d61cf41c7849705c2243407f800f032e04660368668822b389c08a861d13f2157a08bc327131e36b40398d9d1e162b5a08ac10f0ae626a48688625022a47741fc926b0b2d045645492ef28d615cc08789a91152434474e811301c218942ac91c308a617442e5814700664e0c04c8359060215cc2cb80330ba243441ee88a92702092c334806d07562d8c16a8c268227276484b85972a7e0da46ab839a81c315cc08789a91c4e044c08a81170d3e208407088a8822f172c08a855b0c3a22a49c090d1022600f4454946b10620e6c08b41158226043c71385572479044e087855d0ac2187408a81cf0225045608785cb0ac21874454938121a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2740284011801e016c02285d10b96026402780111986479c57a809d001e172c00c837100b60146039809f03ca35a2008c5cb008a174404c81590ad217dc2d187bb0eae1ed43df8019005655cc02d800f27220f7471d8d7b023e00b400d801109720de4ab1404f80da298453289c100ba094c4fe402b8b9601142e880990032016c01e800f0c6e18ec31f847f0882013c052859703ca01440368a611422299409e81190bee114c30f802b1c79014600c85cb0ba200f4027863b090a11fc02d80a52706165c028800f03ca01546d18501020d029600c847f00b63c349d680190ba211fc27585950c7e00f400c8637088211fc31d85cb008a174404c805b0aba15842808453016a0384794813c809f18fc01e80190c6e110423f84870c76172c02285d10132016c007815f009e189422980a50aba14048f380c30b2a3bf406280e08187016c00785cb0c760064242847f007a02942ae91e70a02143c2e88045013205649c1859700aa2d0c1ef8110814b006423f80718ba213aa022c5cb00e2016c01982010cce0064800926b014a38ec239810d0a5a2d4c0228315018504360388667007a041e275855c81871a4433687e50efe497ca81818b091e12441be8e2f1cd22d1a052c05b007a003ca2592010abd01c602d801908fe003c0389209094901c602d8595006501be00c805b007a003cabd852d215e1a6c04f406399360eac689405d8c9a17dc0b9404f8b964cd4a77950c8057455c8ea8233079e446c2ca91ca8033006401e855d0ba213ac2e585d100c6006402d803d001e157c2ae86e508a6187431184b9009e00ac06b806f0632017405284a500e218dc755917312160bc40618099142229845248a65220228f2061cb530cda4bcc3f5875500e60f62052c5950cd101c608984a480df251c000405d8056018c2e58019007a157c372804f0c464d9c334402b80c6172c00c803d0abe1b94027855d0c46187400793b30ba2016c9c0806f050600ac24c849d0a4e041c047805d26ce0b841718033019a026403881991c7a43340c38155191d017677291a3074242fc8d4916d22fe465c21a81af1de500ae2e8803d0032172c03780630abe013c2ae862300b6003c02e802b00661654736815b094900aeaa086e5014a00ac5ce8591072e125c6c981ab05e6041a02ec5d1007a00642e5806f0abe1b94027855d00b6003c02e80a5173a164424b81a8814b026410c859526a238ac25280cd031e0bc45308a65032a09d202ec5d1003200f42ae831905c60c042e5806f0abe1b9402784b908a6016c0198b530cda080471587e50fd6497c3aa814102ce065c1ec404f803200f42ae84b90abe003c2e586e50ba2018c02d80a5009e0864037810f060201745ce84a504024d447158483019a499c0868b530cda1f943f5925f0f7205047948ea3075628ec3d18a3e80bb174400c803d0aba043c18085cb009e01bc007855f0c3a086402d849926ce149c1708033019a02643af80710332030c0c3805d04e9043e01e80190b96013c2af862300b6043c019926d06b1056e31b863f0906056a087c5d1007a00642e5804f00de157c052855d00c6016c04c806d01ae043c6c98b9d1d5638ac79b410f8932041c86c859711264b92083c665129d01be2af861d22e61a3433088a0809f01bc03185d1007a00642af8623009e0c64421835920024b3c0968d9280df018c2e8803d0032157c311804f0632210c00d935f00a6364a027c0a5003200f42af861d001e4ecc2e585d100b6023c083801d0036013c0198597013218ec31a84a522e6149c30082630332030c0c383ab00de309a027c1070036023c0528019007a157425c800f0abe172c37285d100c6016c100859300a6013c48c863722e6043a089c3451e1d041e0838201011e029400c803d0aba12e42e5855f0dca1744031805b001e4d9c2528637090645cc8e1810f832604345a9866d0fca497c3df81411e523a8c1d58a3b142e28cca268a3e821b02640368f29021d041e0528019007a157c31185cb0ba2018c02d802b1dda165c5ff80110c7a18d4421810d068a0bfa052c019007a15742af862300c6016c2ca8397093a470c08383b5014a00340b0840e820f0e5c00c803d0abe016c2e580630ba2165401980990c4600ac2ae849d092e0e3c2c8861d001e06a401d81ab0c72035c083811323da228434641138ba2165406b816d05de41d40b4811304061a920d5c641122e253a0d4c31903ee3a5a0d3cd8d096235c20cbc1610ecd06565308a4907c2287a0c4c8370631059e348800d058611c20a0c6910315043e42a818681ff2eec5488bfb17ae2ed45f08bc907c2059a062c1fd0279018e00c803d2552157a00cc01901fe018c0e7931113a9018e2e880c50b960264031800f00b600648f380ff021e0c042878e491036030c2b48141032e558455e8ad713962b720a0cc2718563c7c60a410f8ba203142e5809901fe1fe4031800f007a0d6431180d705fa22140c340ff8032003c71485cb097d006600c8533007a043c0a080ff207624a409a40ff803203fc0d385d10311050600c80ff0ba2069c0a08189916e0c6448241418ba200f430e952e821f016c2e893ad231a05d44c18b9d09d503fe2e881a70a66016c01e810f1e2a15844b384eb02da04d407f93ad13062e7209ad2ab242d03162e5805b0066006401e800f2a96) (ReplayFast.packedGroup 6 0x2bf458483ab036e06e458041b78cea18dc25041b3824219d431b84a124b606cc0db89e48367174433a86431f66496c09589ef13ce06cc4f083ab037312f41c089fe836f496c05c41b58d2600aa0d9cb09025627b20d8c9c3076d06be00785d2835b080c56941a989c206a20d5cb65127e2d7a0d4c4cd09a9069696080c0833b25dc73f419b8a22292a064c53322d2561a032c96701a61a24147862480830194064819b02a60102032c065207208f443e419b819237fa0ccc2910a39065e184809a8327170485e901b029a3e320c7ca1d1b1e28a482889e510ca28aa0c4c58511b105ce157934682c30e448228e4d00a605820b6d43b07f505a634980c082cf15943e28207277d058601b84a682bf360c7d483d31f55056e10382c305ee075c3904159903a0dfc1c08a15024a2cea003c055281e04b40039404828324a48dd413d9d4e428a09bc0571c05047e0958477030620ac41d8f7a82330494a0c4115801e184a089c3110ba2085a088c111011e2eb41818b308223302459882d902224ae438c872514160ac464981130b7e496c25c857918be176426a411385b2324c5d687bd272904461018ab0821f0ee4026410d86724f72061c84d1bc100ae0868b75018603f45bc85d116e62cbc1078115021e17c42f58297270217d430e861f00560c5c421900b2239043e07e8b790ba22dcc0868b7514ea4e6c3d886ff041e38140878b2f018618f42c08111054201cc1228219043e2c1c18b93dd10861c1c94b8112822b043407e8b790ba2043c5978b7316ea29d408a80730df5045608882a1021a03f45bc886114ea17441078e05021e2dd40618219043e2c1c18b859f10864a5c2f381138b8a3ada088c0fd16f217445b9810d16ea29d49cd87b10dfe38140878249165d030e061810f811e0c2458340c381862dd4086c0fd0b9e2de2061c0fd16f2030c2e88b728187030444d8a7504a616142b480fd16f238149cd8e5b0f4e17d42fb87250f662dec0618f15160d041e9cd891b20b100ae58385850b3229d4702820f04562194015821f0782438a07ec0fd062a419c0868b75020e15cc302867f0b66434403a8b07043e000408784fd16b636844978b2f0db20d441d588670cd1043e08a8032820f226c18a89d320ce04345ba864714ea15b43df872d0ad2191c06081071f16094c19187d90bbe05f40c1847307ba14345b3410d8b962dcc4a0801481fb2dcc07e8014820f030453a8f150bea191c04785b31136094c2b485db0f821f9ca18866c81fb03042c290671e2a17d453a85b31136094c1bd40db867e196419c85b310e6296a021c2090ace0ac412992b92162527c38f871900861c3c3e1872b1f8e55942ed85df2626036c0cd8409051210dc0d9929a81cb094c04792c10f120e9438c40e18562082495c871f0e321f0c39588150cf25532061cd9928b2208a060cb1d014b02940478303173102964fb80fd014a013426d85a91639029658e80c3163a039461a81070182023c0528c310c8e19b43f2925f01c20b0a052c5cb014903060728c35020e02945cc864b061619b43f2925f018230c42b8805b04024f4c58e40c181ca030458e41079dce03f661a80e58ba202960528c35180e13846178015163a2a7404786910c5e30dc3f2893f0cda191c61840a5985e02942e78c31163a081c04789f7024a0b0c38f87ad27362a72070c12513ed03161bf82070ffe1f12060cc351732087c325830329e623944738015185e031459a82d7036e2a749f4871f0dfa1ee43488243054a0a8c197873901821afc61985f91c6d0316354871b0fde080433682cf0972393426d40c1986a2e6410f864b060653cc060832505a61c6c061c203153903065cc8303186a192c54e93e90e461fbc348866d186e12e4302833121a218dc08188db01e1029658e8015186a173c6188b9929e60c0c7f4406fa6c21e4a008c8df0a5a01bc00881db154e0774ac280d2802301bc29683872af602949dc885309761a3431b833d1b82141c0c68137111e00b400887071152069427540a5814a11bcabd40a58a5a01bc6e09079014a06241ac40a58c4255ea037c52d019e01bcabd843f0f3101be1c280cf017e034429688370f3210fc22582930ab61a3431b844d069a0d3c016801b0dea480c800884280db0b0c39d808f173d018e2d7809880bb030443c803480b744a40194051a3fe0d3483c404f9c9a0e442c984a7112600da022c60f12ce14dc359403d841626fca86402b83e6246c76740198c3a4ee2008c68f05b5003e01e80190ba2003c1c3806f09d5003e015800f0ba201142e580990032016c027801100ba266483a806300a20eac35c8b630256479c56b809d01fa0032028c5f700a101762e885cb008a026402e800f00b6006402783710056479c0368ca1168a09e449e8cab1b7a3052036c15900da023c332878b05ca0df405280b50ad205cc2d195310f6a04ac92f877f28924c941018ad6816b023c0ce889a814b023c072406d82b202940368cef02d244c42fb837d2ae2086a052cceb161a226c67a8c4280db15a40b985a308aa54c43da837d0256497c3bf8fb68023004402ec00f008a17442e588550132014610b81868023003c02285d10b96026400883ab20ea2b5c68985f70ad22d8c6c88bd5011e55846134011801e01142e8801100b6331c00c85cb0132013c1b891e715f2)) (q (ReplayFast.packedGroup 6 0x7547e14069806e017c01584c724b601a494b84ab02be063c69b85110cb227448a483de831f3efc826814d21a9057e01b803b0056131c92d8357207a014499692031a6e24cc3614069806e00ec02f802b098e496c034815f00460cb42538357242a01441db83911a6e12a41078e47047a447a034d2d126be052483c802d2002033469b822500d1057e09880370056131c92d802300a234dc648818e80bf017c234805f05a200ea083d369020d052e800803b25fe496c9af92ab01fd017e0af814b006e496c269930100be173c0cb8f5d00de16ec4d783ab043e446401890e4832f080c7908f8d047a08bc6c5900d1edd064e3a1813b02ee1c9a0c7cd8b1b5204fc0374173935e23fc6c541658982131c026415f8262052e0a5889702be1fb40298e4c82bf052c44b803724b64d8403d832d0faa054c722820302761e4c38b4153806e00ec92d8357207a485411283b70989052e250925b0076517403d80fe820f56b42ae40f392ce493205cc20f1e2e3d7409f813a806f173c01b404180460d5c020406f8172279409489c480bf0d4401d403f94ce29a41948a7e806f135401b925b00e600fc02f821f00de24a403e846b09564aa405e80f3045640bc0b281531fad01be090803b24b601bc114802d26be03fe1a9802280df37f40b281531b8e4da46cb405f960604944f3403f89aa01cc01b803b0602496c02f806f01fe503c1dd88970452041c10f8b0313ce2f3426e81d5007e375c366835724be50947d64107912e04c426a81b31bfa19c47a684dd000e376c0158e4d250503fe0398d8b09ba19c45e6821f1af208acace809ba07a008a037c4d505fa24a494b807d10a24aac23584ab255202f4079822b032601bc10f822f179a13747ae406f9eda3dbc1e68f6680bf017c01d84d500e6496c01b8b03043e0c0453886fb001e2d7202fc4d500e600dc01d830124b6017c4f3821f055e0afc10189b880bf467426a8073006e00ec180925b00be04c46c584d7177a195410f81731af2042ca758329182d017e01b803b0602496c02f8a8704060b0c007871f27e62f3a02fd25b00761ba426a8073006e0c0410f82af1f720afc38f87190402080c37e8725048e0a841a9803b0602496c259810b15321ef456c403f83aa38e201bc4d5006e2d7c92d8bd100be32a201bc03b0602496c5e884d500e601bc5af8a391f721c7c3d6807b01364d8407f803700a6393401f83531b9d03fe5af8a39024a0c041bc83911a0a258c56a409b96be129c1bc83911a0a116456a407b92522144253406f96be28e47dc87210d4e049426a8131199e135c6c5817b255207440ea856119f9017e2e880c51a0901060208fac807f081c0d6403b80de017c2e8803b16ba159492d8b03043e13548ff8b650cea18d47d9820f14e200fc488810710ca1e9c3d8889b0f661c446cc85f50bda092c03a826d21ca0a841e1884300f6437201dc5d100be01bc04d8fb324b603fc015919d041e00ec0cb8afd0276104a01dc229112e00ea07fc69300be01bc04d8fb323fe496c59c8b11027e0eac26588c3207e4d847d8403b845239b41158ef1003a02f48fe803a80bf017c10385d10376026c33a8637093e04c4107830f1ea9017e2e88111037601bc04d86750c6a18dc7d991ff24b6052c24f919d0262083c0db803b0ff221841dd86e5028e4b6401882ab2776007c0af90f3232617ac02f8077031e3c6c181884101fd052e2e8811100de3ecc8ff925b02962f3c5f88be30756145c265830f234e1fe48dc414b837601bc33a86370296127c26941d7843e0c0c00041bd837a38120ddc5d1037604447d994e324b647fc03d806f036f083c0db8bcf15a60c24a5941b7875606dc107813b099644620ddcfb329c6496c8ff807b037601bc2b2858506f2026c33a8643041e04ec2c587a70f621ecc391873b17222e5c1e383ab0c46169c4ab8de483770c140dd41bd8d26038a0ddc2af00de15941bc809b1fc501ee3f8807b00fe06e69378358836f0c1426591a683670b1c6fa83d10796452a018c3bb028e00c47e0406f8ba206cc037809b1f6647fc92d820f036e34445fb8d3d01c60c0c88284c3193106de107869317ca1c9c0db8303220a32141e683c307a2440c87f8f8f1bc106de5f28d3115c60abc1049344836719d431b81b30a46127c02a8fb324b617448ce820f025a23f40169033045206d61aa88428367467409885d1041e026c92d81b326d20a1a0d9d321007502a61fd8e3a80df3ecc5998fb3036606d492d8b0b01522d4433a86370a46496c8ce806e836b3ecc8ff81b5171106ce7d98b5e81533ecc5af925b1f6619d431b809b23fe2e244eb8b0b091604c409f902509823c5c287851f133614245b5409b8152026c7d985ba815304840db409b81360c240d9409b8cea048431b84a1037206cc7d991ff24b6026c10f80010d3a01d44508e6d04523bc400e802d06b238bc9ab8fd9159e43a41298cec813706e40d98fb324b6026c34e8075114239b41148ef1003a00b41ac93571fb202a42fb919510da0ca454b40a9913602a456583291dc1052e7d991ff24b6087c181800100ea2284736822b04523bc405e80cd01a20074016803106b2494403f8541077e47cc0a59357059906e60d986750372130409f819706122db481341b98252049c4e741b38cea04843218fb324b617440d98b031616) (q (ReplayFast.packedGroup 6 0x49e10780850112020c0438e851d9a3b4c7598eab0a0a04ec739894f05963b12086c5b90e6e06e4056400b810a020c043808f00163b348b2907680170ef400580cd066e1b9c091400b877a023c0428083021a53d40b586e7031a3e740918e8900165542086c085010625fc3838487003a06340578e88820f0224043810700562614060897d1fb61cc43e1909d20e60e8c2e68978820f041c34988fa820f174408386931155041e04480871fb61cc434987c3132a41244d240c7817226ac34989808173021404180b9018e229447b8fdb0e621ccc387876b0dc220f485281a3129604848a2886901ab0de40448083010e3f1c4c8938f072224da063c0c701a9036e09381a281ab202c0428083010e07540d086dd0e5621d4191832105660ab41928871021a493418b85b50ba2036a063c0d5020e04dc0638141026200ec04388ad1c5a0c5c10583bd1eed050623f88ad1e2a0c5c10586172665031e06a8107010a031a09bc10701060642083c8131fb60ac4397871d284e4fa4047880e81ab20140428849018f426408c40b990b600ac4178083010e080c01d8125291502ce00a869500561614702808f0c5e1f940d480a3811e19b480b8627277d018619a90d28077023c187830900764a5c3fa921f255601f4428801d003602f405d8225031a08fc4e2403b86120c3c180808f138a02e401d8d93133602cc0398daf26be052400d80bb00ed00ee059808f0612035c180803b01720c3c0398061207a173c11580c680c3271425c84e30aaa4da45818b0100de363440081a70f0636143aa806107ae4ee41c080a3161217341b840c780e60c24047830f138a02e406b83010076031c27185550ab24da45818b0100de20046bc81a70f0e08c46c286e31aee050c11d80d5026e1082063d21500e60c2418780d7011e2c0c2e785d1161604ec10783ab028e379205cc0d7060200ec04788970262127405c84e3207a485405987cf044a06c406382348173023c9b08851112e138c3e78157011e0c3c184802b138a04ec0ea85cd045208e2055c1a50055026e79b81951422287c5298457235902062c18b2280f71f7464583cf21ed01a62f68e330be1017e15d802a80af4ae40604051844e4d447764041830e026201fc695005500de40e82051e4100c63528a7c804353445c68d168007173c2e8803f000600dc010803102ca496c25588510b7602e201fc037004200c40b2925b000612ac01f80250ba221443fa89b1075602e478c903e807f174401b80210062059492d80030956083c01f813f037a3fd201fc003041e00dc010803102ca496c255813b004a3fd4428807d0fea446455784b1031d000e2e8803100060e64107925b006e000c010803f00821b94292822b0c461312020d465029100fe107803b0ce20084018800324b600fc12a8747077500fe2698111148e444c295869318b900c60188003007e015c2ca930c807f00c42e887d5094d00c602084a710a2174402f803724b64d8401886a3007e014472280210325017e44b940f24b64d84010815280a3008401b925b005634dc263904d027e27140ea90d502be0142020c03b06a20102027ca550a2e066a020c9290076013c02086710b9e496c010894f0456320c04d4041809e24a4010803724b60104259404fa4b61ba2020d369242a3f34262403f807600c41a29078806300ec1a88021006211fc6d385390902496c01f8fbd044a010444b84a6807f0084018847f0a7246842408483007e00dc991925b2b5a01042628ff3094d010601b925b2b5a000c4949323098a042c2e68619151a089201fc20f25fe165425340318076269c01b925b2b5a000c24f880d094204b401890930a1a1124800835100f623f47e68c53098900c6250849f0042000c9068006804300ec4d6803b06a6158401880210006003c4d988fd08fe4c42018c03b004201ec01b925b0dd2033406781b10b9e003c1a8820f04561312010d25b020e173c001803724b600fc0128143028e00c4a7183bb0dca02fc00f80ab02620084020879300dd00fe098803724b600fc2dd804f233a0102027cb3318c252845d7404180e6132c6c5403f807600fc954813101fd00fe01d8131007e4a5c07f403f8262000c92d803f288a08a401d892900062544020403f807604c401b925b009e46742b0825500820d341ab959f021615fc45e805f007d013e01d8131006e496c9558e6d04aa008c02784b706ae2e94260817280bf2aa4a508a82809f01bc2dd821f027e40147ff8ffd1ce207a480140038006013c94b918b2ab1013e027925b0076000c08380fe809f496c01d80370006041c0a5805f10a204c472683531c8a04ec3c98dd314d5000e001885100061f7c0348003000a4a5c01b925b2b5a017c01584c7009e19644948141051611241ef853b138a1fec27f813f11361e2c0f1900e809f4744557854100fe112420f40038076496c03495ad01fe00dc02f802b24b601a404091a1009e083cad68003032d013e0278130810306b4098808102c106b6107803724b601a4ad6805f0056503c44b8153032d01a6034925b008e017c01586a3026200dc01d84c7068a0d4c83c818f0a2e28c49e389dc80a300dc01d802b098e0d5c0288d37123901a601b803b00be00ac263925b00d24d8409888970f9e3934428819706ae40f41128fac832f131c72287430276) (ReplayFast.packedGroup 6 0x65400784ed237d01d60d481a08087003c03b85971e2a00d42e8807501a218dc800812d0085034606686890d0e0cf48d088d680ef01d478a80350ba2003c06685cb00a201c431d863d0c6a508c35086890d0e452419e80df2342410c8fe8077189e00cc1a7834b013200ec07380e9000101d603880750c6a1a1c06f8689067a007c78a80350ba2003c06685cb00a235948d08c4f110e0d2c9158593115e00cc04c803b06ca05bc00040759e2a006c2e8800f019a01c42cb889310ae4114068833d23f603c431285a100ea0d0a0d0c315007d03c61a7834b1b25034600788930ba21a2403ac637008713b4251403f807e39a40214071801e15cc33f807100ea165c97786d927fe24ba03ac07117a619fc1cb839101e21c1c01681fb205a0d1ca9f8d570d061482038cbd30c0a19fc2b9800f00e2165c0f786d90e0e24bc1d980f080e3003c30285d100e22f4c081857310ce19fc2e585e300ea445c068938906a200eca8440d1882e1494a22825c819b0334068833b0c22517a0cdc69101c5065e93590010911065695589290b2d028e0cb8695011e1a4405181951a05028e047819b0d2206a433686490c8e2b640d582090145066e0078691032a342a0cbc695011e16cc49f81a90cda18ac32486471ace0fc456a8d0d001e520c89241958c9207aa021c6950181002e00580428327002c976418f88a21a140f3418780121a4459c808f1822284c7b184d482bb080caa141578b7a0dfc3f0413b8d260252079c36310b102de05b815d067a493430f8190816f02dc43c818701e604dc09d844302ad061e00186730556173c05b88790216055c07b818682af063c32c91490cee173c05b89f10b0a083c09390c703264a5c494828510a209340ab41938cee049c01d80c2816f063c2e786592b0200f407980b708de0aac0c8896b0d0a45ca0c8c0030ce60d62079cdc1006a03ca0c7c003031e07742aa813a831f19642e78585041e21e408581370fea00d445c8842830f16140b2c20f108505860e381c920f1057e33988c682af28cc5228a410d3228620a9c4d728d9052e01d884e8293138c00141378ce6000a093c095024e04dc004413ba1d6370483c412b96de02645248cf71856335c8f4865302562f743be901e826f174463f412791e6003c004403d86723c5418b803c812b320409381371a5e04ec04a87e524be052c6918b71040e05220a5c13b026e34bc09385cb16e2052c0198a4b0b52336402d82f5020215cc2ba8e7e82972dc409b8d2f024e04ec04a87e524be08040a4d2b9185904ee09b8d2f011e0c2c5f041378b9e01cc56f85d11a4634a49cd87b10e4604dc5f0808f16e2548c6164137861251fa093c4cb19f1046687485c504d243c2086c89b040e351a083cd2b14c2310cac88d1281b704ac4918945173e42243c3405f805653cc02f40d58a6a14dc11040a9a4d6400405440c7919e0b0a044c08f17be0c0c5b7407b80f6232409d4087a73602643768603049652bc31240858022040a041d03d0cb5002e042808701aa020c0058107021a0222005c00b01b6020c0428087002a031c047889b216223c206dc0830016021404380db002a023c34885b311f642c445540db81aa041c0868083010a021c044c895216223a2041c0d50016022400a88c50c96043404181a90cd9022606d800b010a02240438691020e081c44688ab1e2a20dc2d985f50a1e226ca5f948c820f002c34880d501b60214044808712da265478a88370b6624fc2fa850f13160e8c2b494bf0bc1035600780d50106002c34a891309c2172c083410d80160c2c46240db801602140438119011e1a4408688ab0d2a261400780db040e42c447d411982320356005830b01a9046608c800f0016021404386950056216c10190b101810466005801501b50436005808f010624fc0d48107a0520e8a06dc00b0d22265434a801112f10356005808f062221c2041c1070fca1efc396800b01aa41cc06d80150b66020a06acfdf1129020e005872d0e16020c04380d51f8e1a4445541078fca041c43a870b0106021c8478848820f003c00587e50e5a3f6c01f40db91363f6c47840d590923f6c42240c7a7261dbc83940b98eda1cca005c00b0172000c27180c7110600ec40f8125021a2372063c0030972031c40580030972031c01d8129021a204a063c0c70dbe1c743c080d502561244318803b057903564008888818f021404180da8173002c05c80c7134221a483987c70e22020c04389bc818f229441e8869010a020c04388f71fb61cc4399870f0ed61b847e390a51322252c06a907d002502e60078990801700ec05c800b018e25cc452883d100e23da063c0c7024e0224042811909f2143c8f190c90106259441b810710490466042879d0dc61cd408c8fdb1025049e042888910f611e428892e10f2e1e3448385cf074504368858fda818f223404288e31fb61ccc3708119105102e60058085011225a44aa8479005613ec3ce80c10e6a3f6a005c0b90016031a083c1911175002e08385d1000619cc2e7866f0746388c00583f3021a049c30e8e53017631ac1c541278c66410403b863b00361722086c0890106021c7698423077a187475f8eca8017083c04280830016043409383bd026e05247418e8104623a220a4c4870c76408c28286bb0bd6050630f8358826f048c154852520c5)))) (q (q (ReplayFast.packedGroup 6 0x29400180090d2600ec523923b0f621c8c16192b90252029404184e31801002601d90830222002491d87b10e4602aa065c5cf0149031e0528c8504263182060c693190902ae15c818a814b029405580c10b0a061c00a40c1801e0442055c189014a04440028114814b029459b40a9864a5532052c0a9142202940078c890226412c0038c6501b61352054c0a5001e008c82540a5942219440478ab7022208240048c9f2096303c95c80e10e3e326c3d6870f010e4e6c234809918aa21ac376409b826243f40ac8f54811b00ec046858500120e0444d92c902b502360028ceb010b139c0014081a70e1d0203cc447001e0106002865900822d5432c8b6308ea00ac32f809900f22d141278b3680f3196453e86610cbe02640288b630c8601e43d587b727362e04038889b20222cda03cc65914fa1984587802b0cbe026432186370e5e1e5c03c889b0ad22c8c7478da507ba05f4286808113b501e632c8b630c6a181482085eb1f2a2dba029cbf91a260d6c47a4041810a010403886590cbe02643308bc7043e190c6758acd0ad24fa438f8999208d010604286590cbe026403c86610c8601c4029821f011a309c26a8ad7040601cc020408d855e11d40468aa318861f349f4408d88ea087c0468ab715ea0eac2b486cb0f6a169a046c47500760abc10195230bb21c645ee856914c1014e5ea8b9f00762fe42b48a8f00a61c64a9140858cb20214672865900763424045c9711879021604286590cbe059c04c40858cb219845f48bd50076081c5e380ed018d01e632c810280bf16d478a404da1d204641328ed8805b41149b3808a800b01e40118079000a013402f8085011606a4007802c8117016c17a83910339021602f8079009a400404292ff2089021603c8085000a02342c9808a811b008c03c405f80e201e2026c079001e01e40428005011a008c01d86950066080401580c1009a017c39087850136043c52084451435026e0158677024e047c504408d800e01e2045d0010ea6065ca7e408580f2003c03c80710cbe190c03c8005000e1a5401580c1062a01340d4866d0b521f8c5118a4f20d62942041ce0500af015c015407993c601e440c8729006a182c079861918fa275203cc93f1031011e06e8400800b199c00280470c16174a023c1a9000a3c5400a8c0d00221a547028047005501be3448633176101660908058808f2f8c62580c0805b1a5407e804d062a02947c585a9137628240848a34800b0044003802d000e199c04280050402004434a80fd009a0c4c161884710ed00b634a80fd02520132002c033002201bc1ca80050c6e008c01a802d26ae0d2434584ff0106108a016c0070cce0214098801109de001431b863f090e00b4023808d068a024401d90c3029a409a016c351068e14a4345803501a9001603785910066001c008866709de0e540028661008e00b41a88078805b199c0038033010a01bc00884ef0b2200140458661072a04c4046835326ae40f40168ec11e420242016c25d04c200b42e4408d8cce1da2045c4150d0218cc6e04005806600440378641000a0d1c696850d0a12105c0c78624800b00cc00380110cce01bc2779573072a0fbc48b80470d160c64002807986aa01e40b8400582620d64002828680df00cc0038667010a00442cb863b0c6a1054045808d0d1601bc01195ac80df01bc01185f280df165c31a85710aee04c4333956b045a032c0378091807621fa046c33906920d146e092cf02e203ac26c408b802213a203fc47f24d64004054912d206901de9e992b9172501763f2925f00b31a54055404f809e29540e58a3e80a7194c3784051843e2c3a020c03b0aa20912014c00b01c9009e01d92528047174403b833f0b96014c011935120021e3a011c00f067e001c08185cb00a6010401380230cc200a419c813100a2164409980ff05f101460288fac805301fc05f8220804f00a4013805880833f444949297004601c4330916b001e172c0038103011e01fc07b80f50c4a17d40ca8593084e3b040198de90081014e31e81950c7e008c02e807f017e0884330800f0b96022c2ca863f00a6008c00381030cc20cfc31f811d056e0e7c78a91bf028a05ca045c023001e001c081863f0b96198419f811d00ba01fc1558fac80bb003c04680910a1a017203fc33f10ba034a011c661001e172c0038103067e02ec1a088d523b6187c29b81c3039a0bb417f8f0f0c7a01fc7d68053004501fe948807f0b2d01de007800709d1010e1c7812e800f010c1c8839700e2003c2e585d10b22445c02d800700ee18dc31f847f092e033424a808b03fe08ac41b885d10f2468490381cd00fe008a03bc00f0ba2001c27684a0800f010c2e585d1222e0e441c78071001e126c24e8cd3019a00ec4948897000e089c33085ff06325422021c00f008625bc2e884ec80eb0c64463405380a6508a021c0430c3a034419c85cb0086183c0078071019a017419e85d1027a555403b80df22920d241a280e9173a08049d680750076026a074c0d10692010c307800f00e2033402e833d2aaa037c4c188512075037e63e922a81a3010c00780cd0c1e01dc6d5868b0a7607342e5805101a217442c980df01cf13b425340df80ee224c0f040d18b2e18f42e8861f05fe1da203bc00f00e2010c2fa85cb0c6a190c32c859700764b6410080750082) (q (ReplayFast.packedGroup 6 0x3c01f80a30fca497c3ca804900b60e4440881c522b6026c1ee84f5005500b6024802d007e028c3f2925f0166005418a803300b20bd2019c04901660054035807e805b02cc01f80a30fca497c00a8315005a00cc10080c0805b01240168014809302cc18a804881831a5402b40b3801e0052035c47f11b6199c2764015800a00543a480050d2201ac05187e524be0c5400a80e31fda2e0a055d14500550056348801501461f9492f808f000a16140558aa501c64ae453f40ab81660054055808f01461f94317870b0f5200142c280e30422226c4ad858f08d22e241bc842728861bb2055c01501461f943d480050b0a066c9c940a98a0e00aa052cd57005501d623f88e1228a398416f8379122e01d42c3409b8056541428994bc80930124004408b800e36e2044c37d0011021e68483f51702021c0458ce4810f2bac5c0803b187a295c09292c10e421b8438f870f01360224389820f010e32ec485809d002e3adc0d1827105420c6c1a28eb8810f026c004808700e60a146bb409b9a6a022604485b317de2bac5c08713041e3424157803b284e1c6439286050cae267c04c81f9043e009c12c90e7064a0cc431a85eb10c2437c257859b27ad02265758b811a8e342461e883f0562295c01d942701121c6404c872b01521ca2044c6530ad22e041588aeb131a1c4ca13854f022e057438f871905460a942fc817f03061c3c3e18bdd032609c42ef847b0eb602741f14087970200ec004812110a201cc389820f05861c843538087005611fc71a81b11a1237942658deb02f605e42f481d1027212c464585530155021e2788a57187a21bc0c18db080eb158c5564025823a210a00cd19f233213cc83f40138076000c27180a5010e004c00c800902be4c8c8af87f900ea19cc2e690f3041e026a009c0a50a6214cc7e8801303323f3a009c003252e021c03a80190012138c33992ab004a022401d807d243e214402680bd003a054412f8013013700dc04d4089800619cc001808700320024271803b10a23c840a84087800601d4271832a80eb01d40018673014a006400484e3050a021c2e787f8810f083c01d8131018600dc4c740758112000c05284e30aaa1644043819500e9022600180a50032002421385cd252e1fe404440a58cb21a2c3b280198032000a04ac209058500662a98018811300ec0af40878cb23de463d813280eb00ec33980b080d312042bd82e880bb0db40a28483094900fe18a806b0012003c01f8049800a199c34a927f021e352201fc06b062a199c00485cb007e15cc02d926b2002362402e8049112604b2024c59524d615cc8a2806925de012403a861d0b3a434202ec06b007e172c2b9805b24d636242ca8667001e0c5426f8009063213b4231403f80d6001c2e59441001e0c54043803f0722411409092892aba10948c784b900ba19b201fc06b000e003c153806b062a003c00385cb288200cc100803e810f01ac00385cb2882003c18a95130c6600cc10081a9007d0216302868680d700242708691000a00545f8864b062a01ac61f8f5914b101ae00280152715017e1bf8008805700ac052806a805700ac0608084809f4a5c95587f514423d52015c02b0182022418b8003011e17442e7803d009e14e4004812500be1c340398207010e21443ea8de080bf00247cd849d10a210e48cf8e1d078a46a2027c5390012013c5218073040e38749559106807b0c5c105805f007900ae0608089062e00ac34981630129030604480090006138c18b808f026201cc14e80879afe009449492a902a101ae0448c2b00d6348401180c080d7021c04c8add16de0224047820900d5021e56e8b6f0112023c49f8095185650440078d2104124ae438f87ad0e1e021c0708d2a810f003c690866315ba1d4404391c0818b11f405bc3810011022605280cb018e02dc69080b717be2b7410480cd01124f4c38f87ad0e1e002410480c51d0e32c4695808788d2021a066c0b715ba2f7c104808927a6059c38f80990f5a504433b865f024e03147438cb10de634aa065c0b7014a003c68e80cb000e04ea065c0b7001e504400780710b9634ac04c85690255031e05b8b6f014b001405240b7800612e400480b709c6031c4e88b0516962d6414e8801027e00ec3c386d12171031e00180b709c6002425c80c7179628cc66482af0076174472c838119e5031e0638003001212e4a5085d117b6081c0a540c7800602dc2718009097228945df829d018d02de00480030972034406680cb012a02dc06d85d117b5036e04a80b701b617445b440db812a02dc0bb85d1148503460048b59179633c45198fb903aa049401d8e3e819b1a4c00480030972032e0158a4117b20494063c03b1f7204fc39086a7217103060079410814b1a4404a40839b7200143164009819a03041588083014a000c01d84d509c603442a28009135e4b0438c87210e4a1e1406a80db062e032c06388011419036e04180a509aa138c5d2880113c10356327832924a9030604180a50006138c4d7803b09aa03340048c0b13ea300440087871ada029410380c081a3002405280cb13623262066c00901962cca060c5cd022102ae6f690a902aa3fda041c0a50b9e020c00480c11931020e4d880a4801302942e88111014a000c0048693010629ac01584e309aa2ca49cd87af0f0a20044e440838222) (ReplayFast.packedGroup 6 0x12c1f785d1041e00cc3088009000a004417d874f008237442848685032200ec3fa81050e86030a020c47f09cd00e628a80010cb2227c30f806e80671d1c4924027800a000432c916a800b000432c8605010a0cc40028891208217ac14a8f39024500160008659066218ec4bf80010cb20cc41a380010ba2083c32c84290662001430280111cc60d14421400785620abc0354005809607e2000c04b0022000494788a10d120104003844680030004038804b0ba50006002804b0132005c2b4802701ee014406580cd021200ec32a82b3000200e403c80c7006617d42ed87c10f9211d407540398096001c2e940278096026400b8569004e001c043810f277e01da013c079002200ec01380b500b6030408888f500a500ce34386890c66073c1a5897a804f00ec02580990ad20014101802701ea01ac08b893b0bea0a843438a9b00dd009e02580990caa4fa438f87190f721c94013832520ae3662002c04b01320014070811300fe03a407293e90e3e1c643d687252736208c043832500e2001c019807920ae045a002c04b0022401c049806900e20024003807922d6012c04c8011018a0df400280510212449c2ca90d6800b01a400480110096001c062837d000a00e4a798152800b00440258069000e0014062c0790132031410f839f020e13940819154800b0024267806900120df4049803b000a3a2a049c04b013201a4003820129de08a418c803b0126014400040938406075c02d4069821a021c025809927b2021c02580990aca01a402880cb019a00ec32a82b30b1220d43d387250f6603ac16b84af1e6501a6043803b0f8a01a203bc03b117e01a695c806a80cb03840898076809700442e587290672173c014c20f021a00ec18c84ed0bfe4412009c8e1225d0046008802900d211a4032801307d233ea009c00f0026012c03282a100d2021c00b80490ace024c08683ac80cb004c02580d301d5012e009803b0096014c0348017001e021c06982a1001201941bc884b0f621bfc086824880cb00a42348f3b001e556407784472b02032403240d3805201a4009800f010e005c2b3839325761ed42fa860b0132194c2d1809587560022025c013001e021c03480171ad6012a040c20927960252025c04b00d2004c00b800f010e536c009806a8097004c0078087041200a479d801100d2005c0478661067e31ecac080d30e0a029c07792bb0bea182c04b821d055a0f743c8810106d500a6009800f010e01a400b85670096004401580db01c2039406f807f0102023c014408188f252640744069809600440158013001e021c04080e101be1b1c072847901d2082477d80130cbe02646df87192811012e0088403009601e4ac080690c0a0dd4198897f22b901a6008802b0026005c1f0804b01f201e403486870a1e13d43cb87ab001e021c3559393040e031a034c013002200ac00b804b0bea0f84007808729c21f043d5840310964e4c10380fe809700440158013001e021c02585f50c16181404c801707c253843e087ab10660022025c0110806004c007804b2042005a025c0130096197c0d7404b802606bc34484030baa004486595810056004c007808700120dfc1f08403041e043488792d31f9a1ebc03491150eda0e74a38804b0792379a08cc4570011022e07487fd00fd0016002808a810f00140434115800a2ff2028c00500a100c60028030822700142064021800a0082036c00500d900e6002803882230014128410f800a1d6204cc00501310436002818482130014a984107800a266207fc0051c0d03f600288f881f300148f440f7800a229a07ac00511a103ce002883881e3001461340ed800a3402075c00516c503a60028bb881cb001455e40e1800a2d1206fc0051955036e002893481ab001450f40d1800a2702066c0051645032e0028b0e818f00145aa40c5800a2f1a060c005159902d60028ae68167001457c40a3800a331a04fc0051889026e0028d16811b00146a1407f800a305203ac005154501ae0028b9e80c700145c7405b800a2a3a02cc00513f901560028a6480a7001456b4049800a29f201fc00513b500b60028a3c802f01540028c4315ea226c0198087041200fc029802b00b2012495c871f0e1e29840168cc31216005c836809f24120a8409294b71cbd0156002889b15ea00cc04382091886012495c871f0f5a00fc029802b00b2256c04c8d1308fe1c6439282b1005a35444d1846907de0fac71a8ccd0c1a088406a87db17f216ac2d8857d152601d402a80f880b3001457a889b0066021c1048a61018a33aa029c00511362bd401980870412310c02492b90e324914530802d1aa213c40c192a50cf6041a024c005016900fe0168d4080670014019800f1a7d00ce002802d0d263542016c02d000e001401f889b006634fc67580b500a500fe011802c8067003c016c005010e02d4086802d1a7e00146218005002200ac530889b2572060c38f8719254a1eb49228107064a48ec2878062805b001408680b5010e226c53089a30a8a023462192b90e3e1c643d6872b2476026449f865f10b21ca43058bf9064a0c7c0be8183005611fc1c2850d00de0374a25401588fe00aa002c015005a00143338071001e49fa002c015001e00141018032800b003c0028909040200ce18a803f01461f9492f80c0800b00140168573062a))) (q (ReplayFast.packedGroup 6 0xec0008aaf05b601dc00e4005801a001c0098003001e49a424b85d1041e19bc311801506b200144214015800e000c009800f24d2125c0a4903d0049003e00780070026000c49485cf29c61744107849d092e19bc01c894f0369003e00385cf0026538c001803d0cba24a424e84970292174401c903d023a003c1a4816a801f001c13f820f0cba00ec3208b7702364d0400780a48027001c009801b026a004e00380130156173c0018673029200ec0008881002a01140a181470776033c0178f23003100560038149002602ac0008881000619cc01d801501f617440ef820f037e003a00ac007002a000c33980130c461e6c02e8d92802b001c00186730b9e188c1ac88a10029004e00380030b9e503c1dd88970ce600ec02280130452005600380030ce6174431181648027001c00186730076173ca0783bb008a225c0a485d10c46083c03082271085003e026899301c6144c702400d8b9e001e000800d000e0054009800b0086008401182c50cc61e2c007810d041e021c006801710a224a40554017802e00cc9c98ddd0f620424391806c8047004c01d800b0632003c107810d1eaa214401840218086132400380130016010c00786ed0dde043412583dd00560084035806500c6033402480cb007e011c3fe80b9271d008600780870e3e1c643d6872b0b1e017c04580a2800f008c00980070166147c024800b007600da003c013001e008c23c800b0086001c37788cd021a0f74331802100d61c64922918909f601540c1809e804311e403180cd007e032c28f91c6800f004c0078087004611e40058017021a001c03180cd007e147c0c194d32461001e00780870ace009c0478021000e4a9c0354027801e020404340238026014c078800d01d6003c043820900161cec39086e1005a060c30a81a3033e12d406f40138086172c0098663119a005c043927f004601ba009c0590086009c01480170dde0f74015805108f2004c93f40298086172c0868087007601ca013c5190096021c086802900be163c3d880710e46046401340298052012e2e5804380964d9c2e9800f001a010c2768e4c8087174c00680430776012c000800f0132260c028809500b249fc101805b1d79012e00685d3001e012c276804e8097015c2e9800d00ce417403380010ba6003c440804b125217fc0198e4680cf174c00784ec80af00342e9800f0b2a039a009c04b09ea1e5c38e80070025007600a80a8801b04c402b80011ee6015c00684ef050a00cc0818d8a801b020c02b800100b241bc28c805b001a05d439b80af015a4eb400e80bd04ba022479a405b80b2016c04e851880af003c02b820f021a002c033813106a24aec2e985b5050a271a033c00f041e043400580fd073204c47ab405780ae083c00780570e9a020c04840578002015c93f805700ce080c02c406780ae00ec000906f1e7a3b2202bc03b001e002c0868ec8809b37847f8814f1ea900e6107803b00723aac79b874300d1006602b8019006a209a022c0750089006e00186730076052495492970fea214403e892905fa4aac90f8359017602fc00e801b031a12943838f37002a01344dd87431f0e019a03bc057104e01048d4908109e6468a03ac0751c2601048cb4075801200d470a407180b21464038805b00be1b02039d27f000e025a038d27f04120162037c169013d01ae01d82c2808b466c70c80452349016e000929280b30004798405780ae46b201bc0d100ea3b8c029400b8016003c0418003007600dc107805908d20a1409b85cf220637842f2804121fd016640e808307324ff405b815700be049450a400b8292002c06b806b001e021c02d810d041e017c87e8929006300cc6f0400b829206bc0078149041e043418c808700d6016c02f80310cc601642c787af0f621db438888cd0292003c043805f00d600044858017001602749c782710bae3b0a035c149001e11a403781dd1ca6050c035406f829211a40908e61001e157c991806b80d605240078351257601642e9406b80760a14086820f00d343fc6f080412205016e070812501a901663018059024a002a02cc149002e17d400780870092033440a87c10f563a1a005c149007e052406880f3001e021c00b80d70016016202bd1b509e64212028c11501d9013e00a84a080973ed404685110135011e070800f00be021a004c3c1001101161e2800880830f240044035879e0022019c073001100ae1f9802a804f023c02b402380760b72002c0051141004e01d9426802300ec058400585320362000c0010096008c01e85d28003012c0008659218e3de40858035000a00440138033067a088429d80850d0e011c8a483490c3a000c339803b0012174410791ef0072107c009929710a2013c0e9804d06ca26d201cc5e91252364a019c0030ce61964008924d1b560502013c0030ce6196401d804b218e00242e880bf26e6492c03e8443118e17a41a48d92800b000400280028027083c03d4005806600040028013004e19642e8804b007211fc6e8850c80730044273403380020014009802702c214dc28540278cb203740b64013800217440098001004e11b43228659008a0282013c027000a000432c889f0ba2012c008851500721894308810b041e011405d803310be029c0c88181031e374428440338072189400086590a2a011405d80030ce6) (q (ReplayFast.packedGroup 2 0x3e5a004c929255201f490f8f911f2e02fc00f8009077e3e4a000c0070ba2000410780070006156407d81df207a1fd42e78623037e070442188b1045500060038001000a1744954820f0c460d6442188ef0021003e6bf80411f25001600380030ce6001c0098149001a538c0029297242205d420e841b0176) (ReplayFast.packedGroup 1 0x380030ce6001c00280030002002c273400180760014098800d001200046bf8f97001e538c3728f91006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36420 : (runProg 6 (evenMask 217) (s36420,get4 s36420 0) p36420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h94 h96 h100 h107 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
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
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s36420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3942,Z7221,(R u1 Z3 1)⟩,⟨Z864,(R (R Z4991 u78 78) u100 100),Z864,Z864⟩,⟨Z1923,(R (R Z5522 u93 93) u100 100),Z1923,Z1923⟩,⟨Z2851,Z6818,Z2851,Z2851⟩⟩,⟨⟨Z194,(R Z4274 u90 90),Z7355,Z194⟩,⟨(R u7 Z1143 7),(R (R Z5208 u86 86) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z5686 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3255,Z6918,Z3255,Z3255⟩⟩,⟨⟨Z387,(R Z4473 u100 100),Z7525,Z387⟩,⟨Z1394,(R Z5317 u90 90),Z1394,Z1394⟩,⟨Z2334,(R Z5800 u107 107),Z2334,Z2334⟩,⟨Z3517,Z7038,Z3517,Z3517⟩⟩,⟨⟨Z605,Z4667,Z7691,Z605⟩,⟨Z1726,(R Z5406 u90 90),Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z6739,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3710,Z7114,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4084 u78 78),Z7250,(R u65 Z25 65)⟩,⟨Z943,(R Z5011 u78 78),Z943,Z943⟩,⟨(R Z1973 u118 118),(R (R Z5552 u93 93) u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 Z2914 120),Z6848,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z269,(R Z4300 u90 90),Z7400,Z269⟩,⟨Z1182,(R (R Z5231 u86 86) u93 93),Z1182,Z1182⟩,⟨(R (R Z2185 u110 110) u122 122),Z5715,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3326,Z6935,Z3326,Z3326⟩⟩,⟨⟨Z440,(R Z4508 u100 100),Z7567,Z440⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5336 u90 90) u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2415,Z5826,Z2415,Z2415⟩,⟨Z3569,Z7056,Z3569,Z3569⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4715,Z7747,(R (R Z676 u30 30) u46 46)⟩,⟨Z1763,(R Z5430 u93 93),Z1763,Z1763⟩,⟨Z2633,Z6756,Z2633,Z2633⟩,⟨Z3754,Z7141,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4118 u78 78),Z7275,(R u1 Z43 1)⟩,⟨(R u20 Z987 20),(R Z5029 u78 78),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u71 Z2010 71),(R Z5579 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6870,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4344,Z7447,(R u71 Z324 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5268 u86 86) u107 107),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2246 12),Z5746,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3388,Z6955,Z3388,Z3388⟩⟩,⟨⟨Z519,Z4564,Z7594,Z519⟩,⟨Z1598,(R Z5368 u90 90),Z1598,Z1598⟩,⟨(R Z2452 u107 107),Z5849,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3632,Z7074,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4935 u78 78) u86 86),Z7778,(R u71 Z739 71)⟩,⟨Z1819,Z5466,Z1819,Z1819⟩,⟨Z2655,Z6775,Z2655,Z2655⟩,⟨Z3805,Z7173,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4235 u86 86),Z7303,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5052 u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2055 u56 56),(R Z5667 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3057 121),Z6895,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4388 u93 93) u107 107),Z7495,(R u7 Z340 7)⟩,⟨Z1374,(R Z5292 u86 86),Z1374,Z1374⟩,⟨(R u12 Z2262 12),Z5772,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3456,Z6992,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z557 12),(R Z4616 u107 107),Z7627,(R u12 Z557 12)⟩,⟨(R u1 Z1672 1),(R (R Z5386 u90 90) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6720,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3668,Z7095,Z3668,Z3668⟩⟩,⟨⟨Z811,(R (R Z4954 u78 78) u100 100),Z811,Z811⟩,⟨Z1879,Z5487,Z1879,Z1879⟩,⟨(R Z2745 u61 61),Z6796,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3854,Z7195,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4058 u78 78) u90 90),Z7228,(R u1 Z12 1)⟩,⟨Z882,(R (R Z4995 u78 78) u100 100),Z882,Z882⟩,⟨Z1931,(R (R Z5526 u93 93) u100 100),Z1931,Z1931⟩,⟨(R u120 Z2855 120),Z6829,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4279 u90 90) u107 107),Z7359,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5214 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2131 u107 107),(R Z5691 u100 100),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6922,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4478 u100 100) u107 107),Z7530,(R u1 Z401 1)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5321 u90 90),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5805 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3527,Z7042,Z3527,Z3527⟩⟩,⟨⟨Z623,Z4675,Z7713,Z623⟩,⟨Z1735,(R Z5411 u90 90),Z1735,Z1735⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6743,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3716,Z7122,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4091 u78 78),Z7254,(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R Z5015 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R Z5560 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6852,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4310 u90 90),Z7408,(R (R Z294 u78 78) u86 86)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5248 u86 86) u100 100),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2194,(R Z5720 u107 107),Z2194,Z2194⟩,⟨Z3339,Z6939,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z456 12),(R Z4520 u107 107),Z7572,(R u12 Z456 12)⟩,⟨Z1566,(R (R Z5353 u90 90) u100 100),Z1566,Z1566⟩,⟨Z2426,Z5831,Z2426,Z2426⟩,⟨Z3579,Z7060,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z707 7),Z4730,Z7751,(R u7 Z707 7)⟩,⟨Z1770,(R Z5446 u100 100),Z1770,Z1770⟩,⟨(R Z2638 u52 52),Z6760,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3776,Z7147,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4199 u86 86) u93 93),Z7282,(R u65 Z64 65)⟩,⟨(R (R u20 Z996 20) u52 52),(R Z5034 u78 78),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨(R u71 Z2018 71),(R (R Z5654 u100 100) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z6880,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4350,Z7455,(R u71 Z328 71)⟩,⟨Z1347,(R Z5272 u86 86),Z1347,Z1347⟩,⟨Z2250,(R Z5753 u107 107),Z2250,Z2250⟩,⟨Z3428,Z6963,Z3428,Z3428⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4582,Z7604,(R (R Z544 u76 76) u107 107)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5373 u90 90) u107 107),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u64 Z2462 64),Z5862,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3644,Z7078,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4940 u78 78) u90 90) u100 100),Z7799,(R u71 Z746 71)⟩,⟨Z1825,Z5472,Z1825,Z1825⟩,⟨Z2665,Z6782,Z2665,Z2665⟩,⟨Z3818,Z7180,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4247 u86 86),Z7313,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R (R Z5194 u86 86) u90 90) u93 93),Z1082,Z1082⟩,⟨(R u120 Z2070 120),(R (R Z5672 u100 100) u107 107),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u64 Z3077 64),Z6900,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4399 u93 93),Z7502,(R u7 Z344 7)⟩,⟨Z1378,(R Z5297 u86 86),Z1378,Z1378⟩,⟨(R (R Z2291 u76 76) u107 107),Z5781,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3471,Z6996,Z3471,Z3471⟩⟩,⟨⟨(R u12 Z561 12),Z4623,Z7639,(R u12 Z561 12)⟩,⟨(R u65 Z1692 65),(R Z5391 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6724,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3674,Z7100,Z3674,Z3674⟩⟩,⟨⟨(R u1 Z825 1),(R Z4958 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1898,Z5492,Z1898,Z1898⟩,⟨Z2764,Z6801,Z2764,Z2764⟩,⟨Z3861,Z7199,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4064 u78 78),Z7238,(R u1 Z16 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5000 u78 78) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5531 u93 93) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u120 Z2860 120),Z6839,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4286 u90 90),Z7379,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5221 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5696 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6926,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4486 u100 100),Z7541,(R u65 Z421 65)⟩,⟨(R u20 Z1409 20),(R Z5326 u90 90),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2402,(R Z5810 u107 107),Z2402,Z2402⟩,⟨Z3534,Z7046,Z3534,Z3534⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4687,Z7727,(R (R Z649 u78 78) u93 93)⟩,⟨Z1755,(R (R Z5419 u93 93) u100 100),Z1755,Z1755⟩,⟨(R u116 Z2589 116),Z6748,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3722,Z7129,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4096 u78 78),Z7264,(R u65 Z33 65)⟩,⟨(R u20 Z972 20),(R Z5020 u78 78),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u7 Z1987 7),(R Z5567 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6859,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4322 u100 100),Z7419,(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R (R Z5252 u86 86) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z5730,Z2207,Z2207⟩,⟨Z3375,Z6946,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4535,Z7584,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R Z1578 u32 32),(R (R Z5357 u90 90) u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2435,Z5838,Z2435,Z2435⟩,⟨Z3594,Z7064,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4922 u78 78) u86 86),Z7756,(R u7 Z716 7)⟩,⟨Z1788,(R Z5450 u100 100),Z1788,Z1788⟩,⟨(R u116 Z2644 116),Z6765,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3783,Z7154,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4216 u86 86),Z7294,(R u65 Z68 65)⟩,⟨Z1028,(R Z5038 u78 78),Z1028,Z1028⟩,⟨(R u71 Z2023 71),(R Z5658 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),Z6887,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4364,Z7476,(R u71 Z332 71)⟩,⟨Z1361,(R (R Z5278 u86 86) u107 107),Z1361,Z1361⟩,⟨Z2254,(R Z5757 u107 107),Z2254,Z2254⟩,⟨Z3439,Z6975,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z549 12),(R Z4592 u107 107),Z7612,(R u12 Z549 12)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5377 u90 90),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u64 Z2474 64),Z5871,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3651,Z7083,Z3651,Z3651⟩⟩,⟨⟨Z758,(R (R Z4944 u78 78) u90 90),Z7814,Z758⟩,⟨Z1833,(R Z5476 u107 107),Z1833,Z1833⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6786,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3824,Z7184,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4255 u90 90),Z7322,(R u20 (R u12 Z158 12) 20)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5199 u86 86) u90 90) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2078 u100 100),(R (R Z5676 u100 100) u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u116 Z3106 116),Z6904,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4407 u93 93),Z7512,(R u71 Z364 71)⟩,⟨Z1386,(R Z5305 u86 86),Z1386,Z1386⟩,⟨Z2295,(R Z5789 u107 107),Z2295,Z2295⟩,⟨Z3491,Z7001,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z565 12),Z4636,Z7648,(R u12 Z565 12)⟩,⟨(R u65 Z1700 65),(R Z5396 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z6731,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,Z7104,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z845 65),(R Z4962 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,Z5498,Z1903,Z1903⟩,⟨(R (R Z2770 u118 118) u125 125),Z6807,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3866,Z7205,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4076 u78 78) u100 100),Z7243,(R u65 Z20 65)⟩,⟨Z917,(R Z5004 u78 78),Z917,Z917⟩,⟨Z1954,(R Z5544 u93 93),Z1954,Z1954⟩,⟨Z2869,Z6843,Z2869,Z2869⟩⟩,⟨⟨Z264,(R Z4295 u90 90),Z7385,Z264⟩,⟨(R u71 Z1172 71),(R (R (R Z5226 u86 86) u93 93) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,(R Z5701 u100 100),Z2166,Z2166⟩,⟨Z3317,Z6931,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R Z4494 u100 100),Z7548,(R u65 Z428 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5331 u90 90) u93 93) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2408,Z5817,Z2408,Z2408⟩,⟨Z3563,Z7050,Z3563,Z3563⟩⟩,⟨⟨Z654,Z4702,Z7742,Z654⟩,⟨(R Z1759 u100 100),(R Z5424 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2613,Z6752,Z2613,Z2613⟩,⟨Z3738,Z7133,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4113 u78 78),Z7268,(R u1 Z39 1)⟩,⟨(R u20 Z978 20),(R (R Z5024 u78 78) u107 107),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u7 Z1995 7),(R Z5572 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6865,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4334 u107 107),Z7438,(R u71 Z319 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5257 u86 86) u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2242,Z5737,Z2242,Z2242⟩,⟨Z3382,Z6950,Z3382,Z3382⟩⟩,⟨⟨Z493,Z4548,Z7590,Z493⟩,⟨(R u96 Z1586 96),(R (R Z5362 u90 90) u100 100),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2448 u107 107),Z5843,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3610,Z7070,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4928 u78 78) u86 86) u107 107),Z7763,(R u7 Z723 7)⟩,⟨(R Z1814 u100 100),Z5462,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2648 116),Z6770,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3789,Z7162,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z87,(R Z4224 u86 86),Z7299,Z87⟩,⟨Z1047,(R Z5046 u78 78),Z1047,Z1047⟩,⟨Z2048,(R (R Z5663 u100 100) u107 107),Z2048,Z2048⟩,⟨(R u121 Z3045 121),Z6891,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4376 u93 93) u100 100),Z7490,(R u7 Z336 7)⟩,⟨Z1369,(R (R Z5284 u86 86) u107 107),Z1369,Z1369⟩,⟨(R u12 Z2258 12),Z5767,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3447,Z6982,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z553 12),(R Z4602 u107 107),Z7619,(R u12 Z553 12)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5382 u90 90) u107 107),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2498,Z6716,Z2498,Z2498⟩,⟨Z3661,Z7089,Z3661,Z3661⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4948 u78 78) u90 90),Z7829,(R Z782 u32 32)⟩,⟨(R Z1843 u52 52),Z5481,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6790,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3835,Z7190,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4266 u90 90) u100 100),Z7334,(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1135 7),(R (R Z5203 u86 86) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R Z5681 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3220 64),Z6909,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4416 u93 93),Z7518,(R u71 Z368 71)⟩,⟨Z1390,(R Z5312 u86 86),Z1390,Z1390⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5795 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,Z7016,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z570 12),Z4651,Z7669,(R u12 Z570 12)⟩,⟨Z1712,(R Z5401 u90 90),Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z6735,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3694,Z7109,Z3694,Z3694⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4973 u78 78) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z5504,Z1919,Z1919⟩,⟨Z2837,Z6812,Z2837,Z2837⟩,⟨Z3887,Z7216,Z3887,Z3887⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4054 u78 78) u86 86),Z7222,(R u1 Z5 1)⟩,⟨(R u20 Z875 20),(R (R Z4992 u78 78) u100 100),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1924,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1924,Z1924⟩,⟨(R u120 Z2852 120),Z6819,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4275 u90 90),Z7356,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5210 u86 86) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z5687 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3256,Z6919,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z389 1),(R Z4474 u100 100),Z7526,(R u1 Z389 1)⟩,⟨(R u20 Z1396 20),(R (R Z5318 u90 90) u107 107),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2336,(R Z5801 u107 107),Z2336,Z2336⟩,⟨Z3519,Z7039,Z3519,Z3519⟩⟩,⟨⟨Z609,Z4668,Z7693,Z609⟩,⟨Z1729,(R Z5407 u90 90),Z1729,Z1729⟩,⟨Z2556,Z6740,Z2556,Z2556⟩,⟨Z3712,Z7118,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4086 u78 78) u107 107),Z7251,(R u65 Z26 65)⟩,⟨Z956,(R (R Z5012 u78 78) u107 107),Z956,Z956⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5553 u93 93) u107 107),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6849,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z270,(R Z4306 u90 90),Z7401,Z270⟩,⟨(R u20 Z1183 20),(R (R Z5233 u86 86) u93 93),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2186 u122 122),Z5716,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3327,Z6936,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z443 12),(R Z4510 u100 100),Z7568,(R u12 Z443 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5338 u90 90) u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2418,Z5827,Z2418,Z2418⟩,⟨Z3570,Z7057,Z3570,Z3570⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4716,Z7748,(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1764 u100 100),(R Z5443 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2634 u52 52),Z6757,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3756,Z7142,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4120 u78 78),Z7277,(R u1 Z44 1)⟩,⟨(R (R u20 Z992 20) u52 52),(R Z5030 u78 78),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨(R u71 Z2012 71),(R Z5582 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,Z6871,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),Z4346,Z7449,(R u71 Z325 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5269 u86 86),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2247,Z5748,Z2247,Z2247⟩,⟨Z3390,Z6958,Z3390,Z3390⟩⟩,⟨⟨(R Z540 u76 76),Z4568,Z7596,(R Z540 u76 76)⟩,⟨(R Z1605 u93 93),(R Z5369 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2453 u107 107),Z5852,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3633,Z7075,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4936 u78 78) u86 86),Z7782,(R u71 Z740 71)⟩,⟨Z1820,Z5467,Z1820,Z1820⟩,⟨Z2656,Z6776,Z2656,Z2656⟩,⟨Z3806,Z7175,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4236 u86 86),Z7308,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5053 u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2058,(R Z5668 u100 100),Z2058,Z2058⟩,⟨(R u121 Z3059 121),Z6896,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4391 u93 93),Z7496,(R u7 Z341 7)⟩,⟨Z1375,(R Z5293 u86 86),Z1375,Z1375⟩,⟨Z2280,Z5773,Z2280,Z2280⟩,⟨Z3458,Z6993,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z558 12),(R Z4618 u107 107),Z7633,(R u12 Z558 12)⟩,⟨(R u1 Z1674 1),(R (R Z5388 u90 90) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z6721,Z2507,Z2507⟩,⟨Z3670,Z7096,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),(R Z4955 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z5488,Z1893,Z1893⟩,⟨Z2757,Z6798,Z2757,Z2757⟩,⟨Z3858,Z7196,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4059 u78 78) u90 90),Z7229,(R u1 Z13 1)⟩,⟨Z889,(R (R Z4996 u78 78) u100 100),Z889,Z889⟩,⟨Z1937,(R (R Z5527 u93 93) u100 100),Z1937,Z1937⟩,⟨(R u120 Z2856 120),Z6832,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4280 u90 90) u107 107),Z7364,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5215 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R Z5692 u100 100),Z2136,Z2136⟩,⟨(R (R Z3260 u125 125) u128 128),Z6923,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4480 u100 100) u107 107),Z7533,(R u1 Z402 1)⟩,⟨(R u20 Z1403 20),(R Z5322 u90 90),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5806 u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3528,Z7043,Z3528,Z3528⟩⟩,⟨⟨Z625,Z4679,Z7715,Z625⟩,⟨Z1743,(R Z5413 u90 90),Z1743,Z1743⟩,⟨(R (R Z2584 u52 52) u58 58),Z6744,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3718,Z7123,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4092 u78 78),Z7256,(R u65 Z30 65)⟩,⟨(R Z968 u84 84),(R Z5016 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5564 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6856,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4311 u90 90),Z7412,(R Z295 u78 78)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2196,(R Z5723 u107 107),Z2196,Z2196⟩,⟨Z3341,Z6940,Z3341,Z3341⟩⟩,⟨⟨Z459,Z4524,Z7578,Z459⟩,⟨Z1568,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1568,Z1568⟩,⟨Z2429,Z5833,Z2429,Z2429⟩,⟨Z3589,Z7061,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z710 7),Z4731,Z7753,(R u7 Z710 7)⟩,⟨Z1773,(R Z5447 u100 100),Z1773,Z1773⟩,⟨(R u116 Z2640 116),Z6761,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3778,Z7148,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4200 u86 86) u93 93),Z7283,(R u65 Z65 65)⟩,⟨Z1023,(R Z5035 u78 78),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z5655 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6884,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4354,Z7470,(R u71 Z329 71)⟩,⟨Z1349,(R Z5273 u86 86),Z1349,Z1349⟩,⟨(R u12 Z2251 12),(R Z5754 u107 107),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3430,Z6965,Z3430,Z3430⟩⟩,⟨⟨(R Z545 u107 107),Z4583,Z7605,(R Z545 u107 107)⟩,⟨(R u96 Z1637 96),(R Z5374 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2463,Z5864,Z2463,Z2463⟩,⟨Z3645,Z7079,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4941 u78 78) u90 90),Z7802,(R u71 Z748 71)⟩,⟨Z1827,(R Z5473 u107 107),Z1827,Z1827⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6783,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3821,Z7181,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4248 u86 86),Z7314,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R (R Z5196 u86 86) u90 90) u100 100),Z1088,Z1088⟩,⟨Z2071,(R (R Z5673 u100 100) u107 107),Z2071,Z2071⟩,⟨(R u64 Z3090 64),Z6901,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4400 u93 93),Z7504,(R u71 Z361 71)⟩,⟨Z1379,(R Z5301 u86 86),Z1379,Z1379⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5784,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3472,Z6997,Z3472,Z3472⟩⟩,⟨⟨(R u12 Z562 12),Z4624,Z7643,(R u12 Z562 12)⟩,⟨(R u65 Z1694 65),(R Z5392 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),Z6725,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3675,Z7101,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z827 1),(R Z4959 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1899,Z5493,Z1899,Z1899⟩,⟨(R (R Z2766 u118 118) u125 125),Z6802,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3862,Z7202,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4067 u78 78) u93 93),Z7240,(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5001 u78 78) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5536 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2862,Z6840,Z2862,Z2862⟩⟩,⟨⟨Z247,(R Z4288 u90 90),Z7380,Z247⟩,⟨(R u71 Z1167 71),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5697 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6927,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4487 u100 100),Z7542,(R u65 Z422 65)⟩,⟨(R u12 Z1410 12),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2404,(R Z5812 u107 107),Z2404,Z2404⟩,⟨Z3546,Z7047,Z3546,Z3546⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4688,Z7737,(R (R Z650 u78 78) u93 93)⟩,⟨Z1756,(R Z5420 u93 93),Z1756,Z1756⟩,⟨(R u116 Z2590 116),Z6749,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3733,Z7130,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4100 u78 78),Z7265,(R u65 Z34 65)⟩,⟨(R u20 Z973 20),(R (R Z5021 u78 78) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1990 7),(R Z5568 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6860,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4324 u100 100),Z7428,(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R (R Z5253 u86 86) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2209,Z5732,Z2209,Z2209⟩,⟨Z3376,Z6947,Z3376,Z3376⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4540,Z7585,(R (R Z490 u76 76) u90 90)⟩,⟨Z1579,(R (R Z5358 u90 90) u100 100),Z1579,Z1579⟩,⟨Z2437,Z5839,Z2437,Z2437⟩,⟨Z3595,Z7065,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4925 u78 78) u86 86) u100 100),Z7759,(R u7 Z719 7)⟩,⟨Z1790,(R Z5452 u100 100),Z1790,Z1790⟩,⟨(R u116 Z2645 116),Z6766,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3784,Z7155,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4218 u86 86) u107 107),Z7295,(R u65 Z69 65)⟩,⟨Z1032,(R Z5040 u78 78),Z1032,Z1032⟩,⟨Z2030,(R Z5659 u100 100),Z2030,Z2030⟩,⟨(R u57 Z3032 57),Z6888,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4366,Z7479,(R u71 Z333 71)⟩,⟨Z1363,(R (R Z5279 u86 86) u107 107),Z1363,Z1363⟩,⟨(R u12 Z2255 12),(R Z5759 u107 107),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3441,Z6976,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z550 12),(R Z4594 u107 107),Z7613,(R u12 Z550 12)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5378 u90 90),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2485,Z6713,Z2485,Z2485⟩,⟨Z3653,Z7084,Z3653,Z3653⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z4945 u78 78) u90 90),Z7823,(R u12 Z759 12)⟩,⟨Z1836,(R Z5477 u107 107),Z1836,Z1836⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6787,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3825,Z7185,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4256 u90 90),Z7326,(R u20 (R u12 Z161 12) 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5200 u86 86) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2083,(R (R Z5678 u100 100) u107 107),Z2083,Z2083⟩,⟨(R u116 Z3117 116),Z6905,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4408 u93 93),Z7513,(R u71 Z365 71)⟩,⟨Z1387,(R Z5306 u86 86),Z1387,Z1387⟩,⟨Z2310,(R Z5790 u107 107),Z2310,Z2310⟩,⟨Z3500,Z7003,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z566 12),Z4643,Z7649,(R u12 Z566 12)⟩,⟨(R u65 Z1701 65),(R Z5397 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z6732,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3690,Z7106,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z847 65),(R Z4964 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,Z5499,Z1905,Z1905⟩,⟨(R Z2771 u125 125),Z6808,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3868,Z7209,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4080 u78 78),Z7244,(R u65 Z21 65)⟩,⟨(R u20 Z921 20),(R Z5005 u78 78),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1957,(R Z5545 u93 93),Z1957,Z1957⟩,⟨Z2877,Z6844,Z2877,Z2877⟩⟩,⟨⟨Z266,(R Z4297 u90 90),Z7387,Z266⟩,⟨(R u71 Z1174 71),(R (R Z5227 u86 86) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R Z5703 u100 100),Z2171,Z2171⟩,⟨Z3318,Z6932,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R Z4495 u100 100),Z7551,(R u65 Z430 65)⟩,⟨Z1461,(R (R Z5332 u90 90) u93 93),Z1461,Z1461⟩,⟨Z2411,Z5819,Z2411,Z2411⟩,⟨Z3564,Z7052,Z3564,Z3564⟩⟩,⟨⟨Z657,Z4703,Z7743,Z657⟩,⟨(R Z1760 u100 100),(R Z5425 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2625,Z6753,Z2625,Z2625⟩,⟨Z3739,Z7134,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4114 u78 78),Z7271,(R u1 Z40 1)⟩,⟨(R u20 Z981 20),(R (R Z5025 u78 78) u107 107),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u7 Z1996 7),(R Z5573 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6866,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4335 u107 107),Z7439,(R u71 Z320 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5258 u86 86),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2243,Z5741,Z2243,Z2243⟩,⟨Z3384,Z6951,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z497 12),Z4552,Z7591,(R u12 Z497 12)⟩,⟨(R u96 Z1588 96),(R Z5363 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2449 u107 107),Z5845,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3611,Z7071,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4930 u78 78) u86 86),Z7767,(R u7 Z725 7)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5463,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 Z2649 116),Z6772,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3791,Z7163,Z3791,Z3791⟩⟩⟩,⟨⟨⟨Z88,(R Z4227 u86 86),Z7300,Z88⟩,⟨Z1049,(R Z5047 u78 78),Z1049,Z1049⟩,⟨Z2052,(R Z5664 u100 100),Z2052,Z2052⟩,⟨(R u121 Z3046 121),Z6892,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4380 u93 93),Z7491,(R u7 Z337 7)⟩,⟨Z1370,(R Z5287 u86 86),Z1370,Z1370⟩,⟨Z2259,Z5768,Z2259,Z2259⟩,⟨Z3449,Z6983,Z3449,Z3449⟩⟩,⟨⟨(R u12 Z554 12),(R Z4603 u107 107),Z7620,(R u12 Z554 12)⟩,⟨Z1659,(R (R Z5383 u90 90) u107 107),Z1659,Z1659⟩,⟨(R (R Z2501 u110 110) u128 128),Z6717,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3663,Z7090,Z3663,Z3663⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4950 u78 78) u90 90),Z7831,(R u96 Z794 96)⟩,⟨(R Z1844 u52 52),Z5482,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6793,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3837,Z7191,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4267 u90 90) u100 100),Z7340,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1137 7),(R (R Z5204 u86 86) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),(R Z5682 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 Z3221 64),Z6911,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4419 u93 93),Z7522,(R u71 Z369 71)⟩,⟨Z1391,(R (R Z5313 u90 90) u93 93),Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5796 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3509,Z7022,Z3509,Z3509⟩⟩,⟨⟨(R u12 Z572 12),Z4655,Z7672,(R u12 Z572 12)⟩,⟨Z1718,(R Z5402 u90 90),Z1718,Z1718⟩,⟨(R u121 Z2547 121),Z6736,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,Z7110,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4975 u78 78) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1920,Z5505,Z1920,Z1920⟩,⟨(R Z2848 u56 56),Z6813,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z3918 u93 93),Z7217,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4055 u78 78) u86 86),Z7223,(R u1 Z7 1)⟩,⟨(R u20 Z877 20),(R (R (R Z4993 u78 78) u100 100) u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1925,(R (R Z5524 u93 93) u100 100),Z1925,Z1925⟩,⟨(R u120 Z2853 120),Z6823,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4276 u90 90),Z7357,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5212 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z5688 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3257,Z6920,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z392 1),(R Z4475 u100 100),Z7527,(R u1 Z392 1)⟩,⟨(R u12 Z1397 12),(R Z5319 u90 90),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2339,(R Z5802 u107 107),Z2339,Z2339⟩,⟨Z3522,Z7040,Z3522,Z3522⟩⟩,⟨⟨Z620,Z4671,Z7696,Z620⟩,⟨Z1731,(R Z5408 u90 90),Z1731,Z1731⟩,⟨Z2560,Z6741,Z2560,Z2560⟩,⟨Z3713,Z7120,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4087 u78 78) u107 107),Z7252,(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R Z5013 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5555 u93 93) u107 107),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6850,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z271,(R Z4307 u90 90),Z7405,Z271⟩,⟨(R u20 Z1194 20),(R (R Z5234 u86 86) u93 93),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5718 u107 107),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3328,Z6937,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z452 12),Z4516,Z7569,(R u12 Z452 12)⟩,⟨Z1553,(R (R Z5339 u90 90) u93 93),Z1553,Z1553⟩,⟨Z2423,Z5828,Z2423,Z2423⟩,⟨Z3572,Z7058,Z3572,Z3572⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4719,Z7749,(R (R Z678 u30 30) u46 46)⟩,⟨Z1765,(R Z5444 u100 100),Z1765,Z1765⟩,⟨(R Z2635 u52 52),Z6758,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,Z7145,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4191 u86 86) u90 90),Z7278,(R u65 Z62 65)⟩,⟨(R (R u20 Z994 20) u52 52),(R Z5031 u78 78),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨(R u71 Z2013 71),(R Z5586 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z6874,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4347,Z7450,(R u71 Z326 71)⟩,⟨Z1341,(R Z5270 u86 86),Z1341,Z1341⟩,⟨Z2248,Z5749,Z2248,Z2248⟩,⟨Z3425,Z6959,Z3425,Z3425⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4571,Z7599,(R (R Z541 u76 76) u107 107)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5371 u90 90),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2454,Z5855,Z2454,Z2454⟩,⟨Z3635,Z7076,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4937 u78 78) u90 90),Z7784,(R u71 Z742 71)⟩,⟨Z1822,Z5468,Z1822,Z1822⟩,⟨Z2657,Z6779,Z2657,Z2657⟩,⟨Z3808,Z7176,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4238 u86 86),Z7309,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5056 u78 78),Z1077,Z1077⟩,⟨(R u120 Z2059 120),(R Z5670 u100 100),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3069 u107 107),Z6897,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4393 u93 93),Z7497,(R u7 Z342 7)⟩,⟨Z1376,(R Z5294 u86 86),Z1376,Z1376⟩,⟨(R (R Z2289 u100 100) u107 107),Z5777,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3469,Z6994,Z3469,Z3469⟩⟩,⟨⟨(R u12 Z559 12),(R Z4619 u107 107),Z7636,(R u12 Z559 12)⟩,⟨(R u1 Z1675 1),(R (R Z5389 u90 90) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),Z6722,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3671,Z7097,Z3671,Z3671⟩⟩,⟨⟨(R u1 Z817 1),(R Z4956 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z5489,Z1894,Z1894⟩,⟨Z2758,Z6799,Z2758,Z2758⟩,⟨Z3859,Z7197,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4060 u78 78) u90 90),Z7232,(R u1 Z14 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4997 u78 78) u100 100),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5528 u93 93) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u120 Z2858 120),Z6833,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4283 u90 90),Z7372,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5216 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R Z5693 u100 100),Z2151,Z2151⟩,⟨(R (R Z3261 u125 125) u128 128),Z6924,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4482 u100 100),Z7539,(R u65 Z415 65)⟩,⟨(R u12 Z1404 12),(R Z5323 u90 90),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5807 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3530,Z7044,Z3530,Z3530⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4685,Z7717,(R (R Z646 u78 78) u93 93)⟩,⟨Z1744,(R Z5414 u90 90),Z1744,Z1744⟩,⟨(R (R Z2585 u54 54) u58 58),Z6745,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3719,Z7124,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4094 u78 78),Z7259,(R u65 Z31 65)⟩,⟨Z969,(R Z5017 u78 78),Z969,Z969⟩,⟨(R u7 Z1984 7),(R Z5565 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6857,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4315 u93 93),Z7413,(R (R Z297 u78 78) u86 86)⟩,⟨Z1235,(R (R Z5250 u86 86) u100 100),Z1235,Z1235⟩,⟨Z2198,(R Z5724 u107 107),Z2198,Z2198⟩,⟨Z3372,Z6941,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4532,Z7581,(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1574 u32 32),(R (R Z5355 u90 90) u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2430,Z5834,Z2430,Z2430⟩,⟨Z3591,Z7062,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z713 7),Z4732,Z7754,(R u7 Z713 7)⟩,⟨Z1779,(R Z5448 u100 100),Z1779,Z1779⟩,⟨(R u116 Z2642 116),Z6763,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3780,Z7152,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4208 u86 86) u100 100),Z7287,(R u65 Z66 65)⟩,⟨Z1024,(R Z5036 u78 78),Z1024,Z1024⟩,⟨(R u71 Z2021 71),(R Z5656 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),Z6885,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4356,Z7473,(R u71 Z330 71)⟩,⟨Z1355,(R Z5275 u86 86),Z1355,Z1355⟩,⟨(R u12 Z2252 12),(R Z5755 u107 107),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3433,Z6972,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z547 12),Z4584,Z7607,(R u12 Z547 12)⟩,⟨(R u96 Z1638 96),(R Z5375 u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2472,Z5865,Z2472,Z2472⟩,⟨Z3647,Z7081,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4942 u78 78) u90 90),Z7808,(R u71 Z749 71)⟩,⟨Z1829,(R Z5474 u107 107),Z1829,Z1829⟩,⟨(R u116 Z2694 116),Z6784,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3822,Z7182,Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z141,(R Z4252 u86 86),Z7317,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5197 u86 86) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u120 Z2072 120),(R (R Z5674 u100 100) u107 107),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6902,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4403 u93 93),Z7506,(R u71 Z362 71)⟩,⟨Z1384,(R Z5302 u86 86),Z1384,Z1384⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5785,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3473,Z6998,Z3473,Z3473⟩⟩,⟨⟨(R u12 Z563 12),Z4627,Z7645,(R u12 Z563 12)⟩,⟨(R u65 Z1695 65),(R Z5393 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2522 57),Z6726,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3677,Z7102,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z840 65),(R Z4960 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1900,Z5494,Z1900,Z1900⟩,⟨(R (R Z2767 u118 118) u125 125),Z6803,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3863,Z7203,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4068 u78 78) u93 93),Z7241,(R u1 Z18 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5002 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5540 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2865,Z6841,Z2865,Z2865⟩⟩,⟨⟨Z261,(R Z4291 u90 90),Z7383,Z261⟩,⟨(R u71 Z1169 71),(R (R Z5224 u86 86) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5698 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6928,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4490 u100 100),Z7546,(R u65 Z424 65)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R (R Z5329 u90 90) u93 93),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2406,(R Z5813 u107 107),Z2406,Z2406⟩,⟨Z3547,Z7048,Z3547,Z3547⟩⟩,⟨⟨(R Z651 u93 93),Z4691,Z7740,(R Z651 u93 93)⟩,⟨Z1757,(R Z5421 u93 93),Z1757,Z1757⟩,⟨(R u116 Z2602 116),Z6750,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3735,Z7131,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R Z4103 u78 78),Z7266,Z35⟩,⟨(R u20 Z975 20),(R (R Z5022 u78 78) u107 107),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u7 Z1992 7),(R Z5570 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z6863,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4328,Z7436,(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R (R Z5254 u86 86) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,Z5733,Z2210,Z2210⟩,⟨Z3378,Z6948,Z3378,Z3378⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4545,Z7588,(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 Z1584 96),(R (R Z5359 u90 90) u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2441,Z5841,Z2441,Z2441⟩,⟨Z3596,Z7068,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4926 u78 78) u86 86),Z7760,(R u7 Z720 7)⟩,⟨Z1791,(R Z5453 u100 100),Z1791,Z1791⟩,⟨(R u116 Z2646 116),Z6767,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3786,Z7158,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4220 u86 86) u107 107),Z7297,(R u65 Z70 65)⟩,⟨Z1044,(R Z5041 u78 78),Z1044,Z1044⟩,⟨Z2035,(R Z5661 u100 100),Z2035,Z2035⟩,⟨(R u57 Z3033 57),Z6889,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,Z4368,Z7483,Z334⟩,⟨Z1364,(R (R Z5280 u86 86) u107 107),Z1364,Z1364⟩,⟨Z2256,(R Z5760 u107 107),Z2256,Z2256⟩,⟨Z3443,Z6977,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z551 12),(R Z4595 u107 107),Z7614,(R u12 Z551 12)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5380 u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2487,Z6714,Z2487,Z2487⟩,⟨Z3656,Z7085,Z3656,Z3656⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4946 u78 78) u90 90),Z7826,(R u12 Z771 12)⟩,⟨(R Z1839 u52 52),(R Z5479 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2719,Z6788,Z2719,Z2719⟩,⟨Z3830,Z7188,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4259 u90 90) u93 93),Z7329,(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5201 u86 86) u90 90),Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R (R Z5679 u100 100) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6906,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4414 u93 93),Z7515,(R u71 Z366 71)⟩,⟨Z1388,(R Z5308 u86 86),Z1388,Z1388⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5791 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,Z7011,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z567 12),Z4644,Z7654,(R u12 Z567 12)⟩,⟨(R u65 Z1703 65),(R Z5398 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6733,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3691,Z7107,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z5501,Z1911,Z1911⟩,⟨Z2825,Z6810,Z2825,Z2825⟩,⟨Z3875,Z7211,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4082 u78 78),Z7245,(R u65 Z22 65)⟩,⟨(R u20 Z922 20),(R Z5006 u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1963,(R Z5549 u93 93),Z1963,Z1963⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6845,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z267,(R Z4298 u90 90),Z7392,Z267⟩,⟨(R u71 Z1175 71),(R (R Z5228 u86 86) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,(R Z5704 u100 100),Z2177,Z2177⟩,⟨Z3319,Z6933,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R Z4500 u100 100),Z7557,(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5333 u90 90) u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2412,Z5821,Z2412,Z2412⟩,⟨Z3566,Z7054,Z3566,Z3566⟩⟩,⟨⟨Z663,Z4704,Z7744,Z663⟩,⟨(R Z1761 u100 100),(R Z5427 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2629,Z6754,Z2629,Z2629⟩,⟨Z3741,Z7138,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4115 u78 78),Z7273,(R u1 Z41 1)⟩,⟨(R u20 Z982 20),(R (R Z5027 u78 78) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1997 7),(R Z5575 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6868,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4336 u107 107),Z7440,(R u71 Z321 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5266 u86 86),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2244,Z5742,Z2244,Z2244⟩,⟨Z3385,Z6952,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z500 12),(R Z4556 u107 107),Z7592,(R u12 Z500 12)⟩,⟨(R u96 Z1589 96),(R Z5366 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2450 u107 107),Z5846,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3613,Z7072,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4931 u78 78) u86 86),Z7769,(R u71 Z733 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5464 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2651,Z6773,Z2651,Z2651⟩,⟨Z3801,Z7164,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4228 u86 86),Z7301,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5049 u78 78),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2053 u56 56),(R Z5665 u100 100),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3048 121),Z6893,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4383 u93 93),Z7493,(R u7 Z338 7)⟩,⟨Z1372,(R Z5290 u86 86),Z1372,Z1372⟩,⟨(R u12 Z2260 12),Z5769,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3451,Z6986,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z555 12),(R Z4608 u107 107),Z7623,(R u12 Z555 12)⟩,⟨(R u1 Z1663 1),(R (R Z5384 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6718,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3665,Z7091,Z3665,Z3665⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4951 u78 78) u90 90),Z7834,(R u96 Z804 96)⟩,⟨Z1871,Z5484,Z1871,Z1871⟩,⟨(R (R Z2743 u54 54) u61 61),Z6794,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3840,Z7192,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4268 u90 90) u100 100),Z7347,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1139 7),(R (R Z5206 u86 86) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),(R Z5683 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3231,Z6912,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z370 71),(R Z4420 u93 93),Z7523,(R u71 Z370 71)⟩,⟨Z1392,(R (R Z5315 u90 90) u100 100),Z1392,Z1392⟩,⟨(R Z2321 u61 61),(R Z5797 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3512,Z7026,Z3512,Z3512⟩⟩,⟨⟨Z599,Z4659,Z7688,Z599⟩,⟨Z1723,(R Z5403 u90 90),Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z6737,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z7111,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4977 u78 78) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1921,Z5508,Z1921,Z1921⟩,⟨(R Z2849 u56 56),Z6814,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3931,Z7219,Z3931,Z3931⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4056 u78 78) u86 86),Z7227,(R u1 Z11 1)⟩,⟨(R u20 Z879 20),(R (R Z4994 u78 78) u100 100),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1928,(R (R Z5525 u93 93) u100 100),Z1928,Z1928⟩,⟨(R u120 Z2854 120),Z6826,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4278 u90 90) u107 107),Z7358,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5213 u86 86) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z5689 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6921,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4476 u100 100),Z7528,(R u1 Z398 1)⟩,⟨Z1398,(R Z5320 u90 90),Z1398,Z1398⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5803 u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3524,Z7041,Z3524,Z3524⟩⟩,⟨⟨Z621,Z4672,Z7699,Z621⟩,⟨Z1734,(R Z5410 u90 90),Z1734,Z1734⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6742,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3715,Z7121,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4088 u78 78) u107 107),Z7253,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z5014 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5557 u93 93) u107 107),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2939 57),Z6851,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z286,(R Z4308 u90 90),Z7407,Z286⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5247 u86 86) u100 100),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5719 u107 107),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3337,Z6938,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z453 12),(R Z4518 u107 107),Z7570,(R u12 Z453 12)⟩,⟨Z1564,(R (R Z5352 u90 90) u100 100),Z1564,Z1564⟩,⟨Z2425,Z5830,Z2425,Z2425⟩,⟨Z3574,Z7059,Z3574,Z3574⟩⟩,⟨⟨Z705,Z4720,Z7750,Z705⟩,⟨Z1767,(R (R Z5445 u100 100) u107 107),Z1767,Z1767⟩,⟨(R Z2637 u52 52),Z6759,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3775,Z7146,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4196 u86 86),Z7280,(R u65 Z63 65)⟩,⟨(R (R u20 Z995 20) u52 52),(R Z5032 u78 78),(R (R u20 Z995 20) u52 52),(R (R u20 Z995 20) u52 52)⟩,⟨(R u71 Z2016 71),(R Z5653 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6878,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4348,Z7452,(R u71 Z327 71)⟩,⟨Z1346,(R Z5271 u86 86),Z1346,Z1346⟩,⟨(R u12 Z2249 12),Z5752,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3427,Z6961,Z3427,Z3427⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4576,Z7601,(R (R Z543 u76 76) u107 107)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5372 u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2459,Z5858,Z2459,Z2459⟩,⟨Z3641,Z7077,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4938 u78 78) u90 90) u93 93),Z7798,(R u71 Z745 71)⟩,⟨Z1823,Z5471,Z1823,Z1823⟩,⟨Z2658,Z6780,Z2658,Z2658⟩,⟨Z3809,Z7178,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4240 u86 86),Z7310,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R (R Z5193 u86 86) u90 90),Z1079,Z1079⟩,⟨(R u120 Z2064 120),(R Z5671 u100 100),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3071,Z6898,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),(R Z4395 u93 93),Z7500,(R u7 Z343 7)⟩,⟨Z1377,(R Z5296 u86 86),Z1377,Z1377⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5778,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3470,Z6995,Z3470,Z3470⟩⟩,⟨⟨(R u12 Z560 12),(R Z4620 u107 107),Z7637,(R u12 Z560 12)⟩,⟨(R u65 Z1689 65),(R Z5390 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6723,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3672,Z7099,Z3672,Z3672⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4957 u78 78) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z5490,Z1897,Z1897⟩,⟨Z2761,Z6800,Z2761,Z2761⟩,⟨Z3860,Z7198,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4063 u78 78),Z7234,(R u1 Z15 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4998 u78 78) u100 100),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R Z1946 u46 46),(R (R Z5530 u93 93) u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2859 120),Z6835,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4284 u90 90),Z7377,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5220 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5694 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3263 u125 125),Z6925,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4484 u100 100),Z7540,(R u65 Z418 65)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5325 u90 90),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2401,(R Z5809 u107 107),Z2401,Z2401⟩,⟨Z3531,Z7045,Z3531,Z3531⟩⟩,⟨⟨(R Z647 u78 78),Z4686,Z7723,(R Z647 u78 78)⟩,⟨Z1746,(R Z5417 u90 90),Z1746,Z1746⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6747,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3721,Z7125,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4095 u78 78),Z7261,(R u65 Z32 65)⟩,⟨(R u20 Z971 20),(R Z5019 u78 78),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1986 7),(R Z5566 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z6858,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4316 u93 93),Z7417,(R (R Z298 u78 78) u86 86)⟩,⟨(R u57 Z1239 57),(R (R Z5251 u86 86) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,Z5726,Z2204,Z2204⟩,⟨Z3373,Z6942,Z3373,Z3373⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4534,Z7582,(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1577 u32 32),(R (R Z5356 u90 90) u100 100),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2431,Z5837,Z2431,Z2431⟩,⟨Z3593,Z7063,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4921 u78 78) u86 86) u90 90),Z7755,(R u7 Z714 7)⟩,⟨Z1787,(R Z5449 u100 100),Z1787,Z1787⟩,⟨(R u116 Z2643 116),Z6764,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3782,Z7153,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4212 u86 86),Z7293,(R u65 Z67 65)⟩,⟨Z1025,(R Z5037 u78 78),Z1025,Z1025⟩,⟨(R u71 Z2022 71),(R Z5657 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3030 57),Z6886,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4362,Z7474,(R u71 Z331 71)⟩,⟨Z1358,(R Z5276 u86 86),Z1358,Z1358⟩,⟨Z2253,(R Z5756 u107 107),Z2253,Z2253⟩,⟨Z3437,Z6973,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z548 12),Z4588,Z7608,(R u12 Z548 12)⟩,⟨(R u96 Z1640 96),(R Z5376 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u64 Z2473 64),Z5868,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3649,Z7082,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4943 u78 78) u90 90) u107 107),Z7812,(R u71 Z751 71)⟩,⟨Z1831,(R Z5475 u107 107),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6785,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3823,Z7183,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4254 u90 90),Z7320,(R u20 (R u12 Z155 12) 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5198 u86 86) u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u120 Z2076 120),(R (R Z5675 u100 100) u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u116 Z3105 116),Z6903,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4404 u93 93),Z7508,(R u71 Z363 71)⟩,⟨Z1385,(R Z5303 u86 86),Z1385,Z1385⟩,⟨(R (R Z2294 u76 76) u100 100),Z5788,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3475,Z7000,Z3475,Z3475⟩⟩,⟨⟨(R u12 Z564 12),Z4631,Z7646,(R u12 Z564 12)⟩,⟨(R u65 Z1698 65),(R Z5395 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2525 57),Z6727,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3679,Z7103,Z3679,Z3679⟩⟩,⟨⟨(R u65 Z843 65),(R Z4961 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,Z5497,Z1902,Z1902⟩,⟨(R (R Z2769 u118 118) u125 125),Z6806,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3864,Z7204,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4074 u78 78) u100 100),Z7242,(R u65 Z19 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z5003 u78 78) u107 107),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1951,(R (R Z5542 u93 93) u107 107),Z1951,Z1951⟩,⟨Z2868,Z6842,Z2868,Z2868⟩⟩,⟨⟨Z263,(R Z4292 u90 90),Z7384,Z263⟩,⟨(R u71 Z1171 71),(R (R Z5225 u86 86) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,(R Z5700 u100 100),Z2164,Z2164⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z6929,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4492 u100 100),Z7547,(R u65 Z427 65)⟩,⟨(R u96 Z1427 96),(R (R Z5330 u90 90) u93 93),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2407,(R Z5816 u107 107),Z2407,Z2407⟩,⟨Z3550,Z7049,Z3550,Z3550⟩⟩,⟨⟨Z653,Z4695,Z7741,Z653⟩,⟨Z1758,(R (R Z5422 u93 93) u107 107),Z1758,Z1758⟩,⟨(R (R Z2611 u118 118) u122 122),Z6751,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3737,Z7132,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4108 u78 78),Z7267,(R u1 Z36 1)⟩,⟨(R u20 Z976 20),(R (R Z5023 u78 78) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1993 7),(R Z5571 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6864,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4332,Z7437,(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R (R Z5256 u86 86) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z5736,Z2212,Z2212⟩,⟨Z3380,Z6949,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4547,Z7589,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1585 96),(R (R Z5361 u90 90) u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2443,Z5842,Z2443,Z2443⟩,⟨Z3608,Z7069,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4927 u78 78) u86 86),Z7762,(R u7 Z722 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5457,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 Z2647 116),Z6769,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3787,Z7160,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4221 u86 86),Z7298,(R u65 Z71 65)⟩,⟨Z1046,(R Z5045 u78 78),Z1046,Z1046⟩,⟨Z2041,(R Z5662 u100 100),Z2041,Z2041⟩,⟨(R u57 Z3034 57),Z6890,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4374 u93 93) u100 100),Z7489,(R u7 Z335 7)⟩,⟨Z1365,(R (R Z5283 u86 86) u107 107),Z1365,Z1365⟩,⟨(R u12 Z2257 12),Z5766,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3446,Z6978,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z552 12),(R Z4596 u107 107),Z7617,(R u12 Z552 12)⟩,⟨(R u96 Z1649 96),(R Z5381 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2489,Z6715,Z2489,Z2489⟩,⟨Z3658,Z7087,Z3658,Z3658⟩⟩,⟨⟨Z773,(R (R Z4947 u78 78) u90 90),Z7827,Z773⟩,⟨(R Z1842 u52 52),(R Z5480 u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2735,Z6789,Z2735,Z2735⟩,⟨Z3833,Z7189,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4260 u90 90) u93 93),Z7333,(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1132 7),(R (R Z5202 u86 86) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z5680 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3211,Z6907,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z367 71),(R Z4415 u93 93),Z7516,(R u71 Z367 71)⟩,⟨Z1389,(R Z5309 u86 86),Z1389,Z1389⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5794 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,Z7012,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z569 12),Z4648,Z7662,(R u12 Z569 12)⟩,⟨(R u65 Z1704 65),(R Z5399 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6734,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3692,Z7108,Z3692,Z3692⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4972 u78 78) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z5502,Z1914,Z1914⟩,⟨Z2836,Z6811,Z2836,Z2836⟩,⟨Z3881,Z7212,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4083 u78 78),Z7249,(R u65 Z23 65)⟩,⟨(R u20 Z926 20),(R Z5010 u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5550 u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6847,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z268,(R Z4299 u90 90),Z7398,Z268⟩,⟨Z1177,(R (R Z5229 u86 86) u93 93),Z1177,Z1177⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5707 u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3321,Z6934,Z3321,Z3321⟩⟩,⟨⟨Z436,(R Z4506 u100 100),Z7561,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5334 u90 90) u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2413,Z5822,Z2413,Z2413⟩,⟨Z3568,Z7055,Z3568,Z3568⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4707,Z7745,(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1762 u100 100),(R Z5429 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2632,Z6755,Z2632,Z2632⟩,⟨Z3750,Z7139,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4116 u78 78),Z7274,(R u1 Z42 1)⟩,⟨(R u20 Z984 20),(R (R Z5028 u78 78) u107 107),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u71 Z2007 71),(R Z5576 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z6869,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4340,Z7446,(R u71 Z322 71)⟩,⟨(R Z1312 u58 58),(R Z5267 u86 86),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2245,Z5745,Z2245,Z2245⟩,⟨Z3386,Z6953,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z503 12),Z4560,Z7593,(R u12 Z503 12)⟩,⟨Z1597,(R Z5367 u90 90),Z1597,Z1597⟩,⟨Z2451,Z5848,Z2451,Z2451⟩,⟨Z3620,Z7073,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4933 u78 78) u86 86),Z7772,(R u71 Z736 71)⟩,⟨(R Z1817 u107 107),Z5465,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2652,Z6774,Z2652,Z2652⟩,⟨Z3803,Z7167,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4232 u86 86),Z7302,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u86 86),(R Z5050 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2054 u56 56),(R Z5666 u100 100),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3055 121),Z6894,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4384 u93 93),Z7494,(R u7 Z339 7)⟩,⟨Z1373,(R Z5291 u86 86),Z1373,Z1373⟩,⟨(R u12 Z2261 12),Z5770,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3454,Z6988,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z556 12),(R Z4614 u107 107),Z7624,(R u12 Z556 12)⟩,⟨(R u1 Z1666 1),(R (R Z5385 u90 90) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6719,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3666,Z7092,Z3666,Z3666⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4952 u78 78) u93 93),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1873,Z5486,Z1873,Z1873⟩,⟨(R (R Z2744 u54 54) u61 61),Z6795,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3841,Z7194,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4272 u90 90),Z7354,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1141 7),(R (R Z5207 u86 86) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R Z5685 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3254,Z6913,Z3254,Z3254⟩⟩,⟨⟨Z386,(R Z4472 u100 100),Z7524,Z386⟩,⟨Z1393,(R Z5316 u90 90),Z1393,Z1393⟩,⟨Z2332,(R Z5798 u107 107),Z2332,Z2332⟩,⟨Z3515,Z7037,Z3515,Z3515⟩⟩,⟨⟨Z602,Z4660,Z7690,Z602⟩,⟨Z1724,(R Z5404 u90 90),Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z6738,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3708,Z7112,Z3708,Z3708⟩⟩,⟨⟨Z859,(R (R Z4978 u78 78) u93 93),Z859,Z859⟩,⟨Z1922,(R (R Z5521 u93 93) u100 100),Z1922,Z1922⟩,⟨(R Z2850 u56 56),Z6815,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z3939 u107 107),Z7220,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36420 ok36420)
