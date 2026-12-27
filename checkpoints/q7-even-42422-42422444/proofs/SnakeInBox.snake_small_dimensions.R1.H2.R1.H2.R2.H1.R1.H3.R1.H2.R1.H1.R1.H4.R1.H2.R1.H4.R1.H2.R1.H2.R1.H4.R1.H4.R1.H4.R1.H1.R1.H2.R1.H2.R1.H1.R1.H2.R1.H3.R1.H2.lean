import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s26524 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 810742494416699416) (lf 155659) (lf 155659)) (node (lf 129204361715875) (lf 125356405981236) (lf 129204361715875) (lf 129204361715875)) (node (lf 101553901283135817486237712) (lf 7010429357724455305228) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1657386792661942320)) (node (node (lf 647215) (lf 1080976068271767576) (lf 647215) (lf 647215)) (node (lf 12148170915) (lf 918836583665827898) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 7010483406417541988374) (lf 135804116066455) (lf 135804116066455)) (lf 3293443)) (node (node (lf 14362534034) (lf 119857237147676) (lf 14362534034) (lf 14362534034)) (node (lf 69823216705583) (lf 125359358771296) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 7231979454286396899370) (lf 53332690018385) (lf 53332690018385)) (lf 3211591)) (node (node (lf 11208532131) (lf 1053934678895558696) (lf 11208532131) (lf 11208532131)) (node (lf 1477229061658452036) (lf 8855464088253328293964) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 1974503) (lf 3408241))) (node (node (node (lf 1597603) (lf 12080021528) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 8486457135990288580660) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 6272586616372495335436) (lf 6107619411) (lf 6107619411)) (lf 2023635)) (node (node (lf 14026940557) (lf 1008926169741606936) (lf 14026940557) (lf 14026940557)) (node (lf 99517749035156) (lf 8634058113476532584506) (lf 99517749035156) (lf 99517749035156)) (node (lf 48933972287513) (lf 7674728322658879438870) (lf 48933972287513) (lf 48933972287513)) (lf 3326231)) (node (node (lf 102814874558611) (lf 7896161312436369653788) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 963882476215304264) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 8191246185913173721150) (lf 1859683) (lf 1859683)) (lf 3211601)) (node (node (lf 55528357404677) (lf 9371756731943835041836) (lf 55528357404677) (lf 55528357404677)) (node (lf 8634058124478226456714) (lf 8855419057754612645974) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 129207851638955) (lf 3391869))) (node (node (node (lf 188423) (lf 102259413696536) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 8633913996089433210934) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 7010555458514021908492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023655)) (node (node (lf 12013723795) (lf 6862945485923151052828) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 15435874376) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610245001371) (lf 6125057710773940551712) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 1279039888305586188) (lf 8855211866882985787432) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 97926090784102505085681668) (lf 1026938369496236104) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13134604257418382426180) (lf 3391835)) (node (node (lf 88859811084653856798556166) (lf 918828887084433452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713499443340) (lf 8855491120846208843872) (lf 112713499443340) (lf 112713499443340)) (lf 1957999) (lf 12214255623))) (node (node (node (lf 1663115) (lf 15704342552) (lf 1663115) (lf 1663115)) (node (lf 11216124826914795094032) (lf 1053942375476953142) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232641372183) (lf 7305631310497920057364) (lf 52232641372183) (lf 52232641372183)) (lf 208915397509228)) (node (node (lf 954848892909928580) (lf 8486313007608072929308) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325099) (lf 126458065109076) (lf 12819325099) (lf 12819325099)) (node (lf 105785658223678075989245982) (lf 7231916400593078714404) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309873)) (node (node (lf 6375858207) (lf 112161460944936) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 1080989262411497544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15504007367) (lf 3506533)) (node (node (lf 1333091880732508196) (lf 8634103141776224976940) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040730831) (lf 936836691678330912) (lf 16040730831) (lf 16040730831)) (lf 140203907735727) (lf 837755296490422296)))) (node (node (node (node (lf 548883) (lf 94562832187416) (lf 548883) (lf 548883)) (node (lf 8633913991695816810634) (lf 139650057355316) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132505178595533) (lf 7674512144379207122956) (lf 132505178595533) (lf 132505178595533)) (lf 16174948529)) (node (node (lf 1695889) (lf 1026937269984591896) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 1035930175722291258) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 7305658333195195957270) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162383)) (node (node (lf 2214797335) (lf 128653330300956) (lf 2214797335) (lf 2214797335)) (node (lf 140200551866551) (lf 139653010145376) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457315920) (lf 8781541985277836836906) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342663)) (node (node (lf 11476983971) (lf 8412670153098246389800) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 8265105231896812109908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175112361) (lf 3506545))) (node (node (node (lf 2483134469) (lf 1008905279020367896) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 8265105214304626065460) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 7453178237092054122508) (lf 14295916691) (lf 14295916691)) (lf 1728691)) (node (node (lf 11879587985) (lf 1053965465221333016) (lf 11879587985) (lf 11879587985)) (node (lf 3691307031) (lf 8486529196882861523002) (lf 3691307031) (lf 3691307031)) (node (lf 14564384981) (lf 7674755344256643710998) (lf 14564384981) (lf 14564384981)) (lf 3326235)) (node (node (lf 837755303000948874) (lf 8855392004271011168284) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 13624729795) (lf 1035940071326974024) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 8781623061066245931070) (lf 7181492323) (lf 7181492323)) (lf 3391829)) (node (node (lf 95119098552453) (lf 8043618180232095678508) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388921925) (lf 8855464093750886432854) (lf 44535388921925) (lf 44535388921925)) (lf 129207784521898) (lf 3506557))) (node (node (node (lf 11275468932) (lf 1008908577555300376) (lf 11275468932) (lf 11275468932)) (node (lf 12819226795) (lf 116560447045686) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 7010438369321756573716) (lf 117112149942421) (lf 117112149942421)) (lf 17114783959)) (node (node (lf 7748434236364146507923) (lf 8043537106642709839900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421721) (lf 116561923440716) (lf 3691421721) (lf 3691421721)) (node (lf 120410617757850) (lf 7010555469509138186272) (lf 120410617757850) (lf 120410617757850)) (lf 3424553)) (node (node (lf 88521223348365) (lf 7822230227550390878248) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377247941) (lf 1008926169741606984) (lf 125908377247941) (lf 125908377247941)) (lf 13134604257418382180388) (lf 3277151)) (node (node (lf 100617059377319) (lf 1080958476085690412) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465223) (lf 9372026982006338224234) (lf 5436465223) (lf 5436465223)) (lf 69826438324327) (lf 14227767303))) (node (node (node (lf 112709673787525) (lf 116553870278680) (lf 112709673787525) (lf 112709673787525)) (node (lf 132503030833297) (lf 8855355989767643299894) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215052822) (lf 7231862348601457147924) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 14093884496544902529086)) (node (node (lf 1237015) (lf 819740898920677404) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 119861129461846) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862871) (lf 8781505953182282924068) (lf 140202833862871) (lf 140202833862871)) (lf 3522869)) (node (node (lf 10625473221738958618640) (lf 123156577386536) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 117661570228418) (lf 1144040757645852744) (lf 117661570228418) (lf 117661570228418)) (lf 16040911015) (lf 3424615)) (node (node (lf 11879653543) (lf 819754093060210740) (lf 11879653543) (lf 11879653543)) (node (lf 14966972615) (lf 855777395541000234) (lf 14966972615) (lf 14966972615)) (lf 140203773452495) (lf 954848888546885656)))) (node (node (node (node (lf 1204357) (lf 981879282806915096) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 981883680853655604) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353681) (lf 6051207673089068548108) (lf 132506252353681) (lf 132506252353681)) (lf 1007715)) (node (node (lf 113261375783050) (lf 1144030862041055256) (lf 113261375783050) (lf 113261375783050)) (node (lf 1482805) (lf 8043699252721969889338) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 7453250300183650320406) (lf 53332287348821) (lf 53332287348821)) (lf 3293455)) (node (node (lf 5972893717) (lf 954848888547246108) (lf 5972893717) (lf 5972893717)) (node (lf 139650796044470) (lf 139653278580836) (lf 139650796044470) (lf 139650796044470)) (node (lf 123710025179297) (lf 7674728336952530599984) (lf 123710025179297) (lf 123710025179297)) (lf 3490121)) (node (node (lf 15235113123) (lf 8855446054063609479208) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 8634103163766457532500) (lf 129206509478091) (lf 129206509478091)) (lf 1925227) (lf 3473779))) (node (node (node (lf 1351813) (lf 1144013269854748696) (lf 1351813) (lf 1351813)) (node (lf 7449485359) (lf 9371909858729212428340) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 7010483400919983849484) (lf 14698569923) (lf 14698569923)) (lf 958517)) (node (node (lf 1543675923) (lf 1053967664244621336) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 8634112156672061128762) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 7231844337501482516506) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 981886983751221386) (lf 8855464061865049227292) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235375299) (lf 981901273039798344) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 8191327255104513048646) (lf 15369789603) (lf 15369789603)) (lf 3539285)) (node (node (lf 6641602578041397330052) (lf 11543314476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928551661581) (lf 8486529214475047567450) (lf 59928551661581) (lf 59928551661581)) (lf 7315742797) (lf 3408255))) (node (node (node (lf 1376400) (lf 589848) (lf 1376400) (lf 1376400)) (node (lf 16040583343) (lf 125356540198966) (lf 16040583343) (lf 16040583343)) (node (lf 117112082825364) (lf 7010456383720266088468) (lf 117112082825364) (lf 117112082825364)) (lf 16577650871)) (node (node (lf 46732801155093) (lf 7527046286976412385308) (lf 46732801155093) (lf 46732801155093)) (node (lf 171527438237736) (lf 125358016593996) (lf 171527438237736) (lf 171527438237736)) (node (lf 69825498701915) (lf 7969849211738563002400) (lf 69825498701915) (lf 69825498701915)) (lf 3244331)) (node (node (lf 2214846487) (lf 9371756729744811786280) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839618) (lf 1080983764853276744) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 125909249589412) (lf 3408225)) (node (node (lf 1035927981128999074) (lf 8855355984270085161004) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6375989323) (lf 720657312494387220) (lf 6375989323) (lf 6375989323)) (lf 110621361578709332299202606) (lf 15301959780))) (node (node (node (lf 112711552835717) (lf 126450682888216) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080961229026295952) (lf 117660227125306) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610110881943) (lf 8781505944386189901844) (lf 122610110881943) (lf 122610110881943)) (lf 140203773386943)) (node (node (lf 47832447000599) (lf 102265050841116) (lf 47832447000599) (lf 47832447000599)) (node (lf 1532077) (lf 128657222615126) (lf 1532077) (lf 1532077)) (node (lf 140202699612367) (lf 7231979452087373643814) (lf 140202699612367) (lf 140202699612367)) (lf 3391803)) (node (node (lf 10805805200) (lf 131952670539816) (lf 10805805200) (lf 10805805200)) (node (lf 1035945575865442498) (lf 8043735291414593568844) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 131407143526567) (lf 3391851)) (node (node (lf 1450153) (lf 8043618184630142189620) (lf 1450153) (lf 1450153)) (node (lf 62127843434569) (lf 999913474338046032) (lf 62127843434569) (lf 62127843434569)) (lf 9372026984762365821102) (lf 1080949679992307736)))) (node (node (node (node (lf 1335435) (lf 1080958476085461016) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292772) (lf 1144013269854912564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1080987069898653840) (lf 7453160222693544607756) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 811059)) (node (node (lf 5436088337) (lf 1035945568885194776) (lf 5436088337) (lf 5436088337)) (node (lf 11363716796102272647188) (lf 8412670162993851039802) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348761) (lf 7969849206241004863510) (lf 53332287348761) (lf 53332287348761)) (lf 3211543)) (node (node (lf 50031738740763) (lf 1053928081825792028) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 131957099724906) (lf 1597507) (lf 1597507)) (node (lf 123709958062240) (lf 7969876249829001691198) (lf 123709958062240) (lf 123709958062240)) (lf 3342667)) (node (node (lf 55528894275619) (lf 7822230229749414133804) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314800843) (lf 9371981933915436531796) (lf 129207314800843) (lf 129207314800843)) (lf 109412288167125515646877738) (lf 3449251))) (node (node (node (lf 13221601413) (lf 963870381587218456) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 8855419039062914973748) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 7010501415318493364236) (lf 46734814781461) (lf 46734814781461)) (lf 8523800631)) (node (node (lf 10403094675) (lf 1080992560946429976) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 14362001480) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696389844703002650) (lf 7010528444612839030810) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3293473)) (node (node (lf 15944730714125) (lf 774711499716657192) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 1080980466318344264) (lf 46734412161093) (lf 46734412161093)) (lf 15772442819) (lf 3473751)) (node (node (lf 8412526040113757855876) (lf 125355869110316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912724082885) (lf 8855464099248444571744) (lf 114912724082885) (lf 114912724082885)) (lf 7584194605) (lf 123151744958471))) (node (node (node (lf 614411) (lf 14630469656) (lf 614411) (lf 614411)) (node (lf 11215841098488869093392) (lf 139650191573046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587159) (lf 6051252713483388846100) (lf 48934106587159) (lf 48934106587159)) (lf 1007723)) (node (node (lf 117110136283283) (lf 6715425576528734748700) (lf 117110136283283) (lf 117110136283283)) (node (lf 32439015923739) (lf 117661971955796) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364418591) (lf 8191246169420499304480) (lf 69825364418591) (lf 69825364418591)) (lf 3522861)) (node (node (lf 4228112411) (lf 8264979106917989695528) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 1053965465221333064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13208400242012121219110) (lf 3375461)) (node (node (lf 26940786663461) (lf 8486484153190006341676) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 855771897982861344) (lf 7449862223) (lf 7449862223)) (lf 132507192090831) (lf 1144031961552699403))) (node (node (node (lf 7527046286980775231620) (lf 954875276826345496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959857203) (lf 126456320278586) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 8781541973183208931348) (lf 122609976631495) (lf 122609976631495)) (lf 140203706269886)) (node (node (lf 84023517546408279848181766) (lf 10469572636) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1417373) (lf 125358956118106) (lf 1417373) (lf 1417373)) (node (lf 1144037465621479630) (lf 7674728331454972461094) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3309887)) (node (node (lf 15033704592) (lf 963862685005971496) (lf 15033704592) (lf 15033704592)) (node (lf 48933703852101) (lf 9371900864724097204300) (lf 48933703852101) (lf 48933703852101)) (lf 131407143297191) (lf 3285391)) (node (node (lf 90068884478223274941366282) (lf 116560312827956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 6051198665889813790732) (lf 62128917192781) (lf 62128917192781)) (lf 62129856716849) (lf 918826688060915736))))) (node (node (node (node (node (lf 286731) (lf 819749693805658136) (lf 286731) (lf 286731)) (node (lf 129205167022243) (lf 126455917625396) (lf 129205167022243) (lf 129205167022243)) (node (lf 101553901350691461298487312) (lf 7231790286609372577804) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1657386792527724592)) (node (node (lf 81605370723245044590002182) (lf 963886874261880856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 954865381221662778) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 7305631311597431685142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3318163)) (node (node (lf 117659959222418) (lf 123155772080156) (lf 117659959222418) (lf 117659959222418)) (node (lf 11732412989545260630046) (lf 126458870415456) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018337) (lf 7453340383171314171946) (lf 53332690018337) (lf 53332690018337)) (lf 3227975)) (node (node (lf 11476967587) (lf 7822338313941447966760) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 8634112166567665778764) (lf 1663051) (lf 1663051)) (lf 16175128745) (lf 3441009))) (node (node (node (lf 873787397950750852) (lf 98960878764056) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11611234445) (lf 8855392017465150701620) (lf 11611234445) (lf 11611234445)) (node (lf 14430150867) (lf 7010456379322219577356) (lf 14430150867) (lf 14430150867)) (lf 2023603)) (node (node (lf 1319057) (lf 1035947767908483096) (lf 1319057) (lf 1319057)) (node (lf 1499191) (lf 8855419042361449857082) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 7674737329858134196246) (lf 53332287234073) (lf 53332287234073)) (lf 3195163)) (node (node (lf 120407060603027) (lf 8043735265026314502172) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 981896874993221704) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 7969930293024530235454) (lf 6913040483) (lf 6913040483)) (lf 3244369)) (node (node (lf 88253503491431971867082756) (lf 100067101294636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634058123378647646346) (lf 8412724221582542372950) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 130857656139978) (lf 3416479))) (node (node (node (lf 319495) (lf 954865381221548056) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 9371783759039157452854) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486509076) (lf 7231979437793722482700) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2023639)) (node (node (lf 14161207443) (lf 92369446043676) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 15704342600) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122060489244874) (lf 7305649331493499338784) (lf 122060489244874) (lf 122060489244874)) (lf 3260711)) (node (node (lf 86322065875085) (lf 9371720700947792756776) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 1035945568885194824) (lf 117111747289283) (lf 117111747289283)) (lf 13134604257418382426148) (lf 3440987)) (node (node (lf 88859811120685952419553286) (lf 963864884029227052) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114362968211596) (lf 9372026976508780085344) (lf 114362968211596) (lf 114362968211596)) (lf 62129856929895) (lf 12214255627))) (node (node (node (lf 1155085) (lf 16107044888) (lf 1155085) (lf 1155085)) (node (lf 97318524526761) (lf 1080963973643829302) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038939215151174) (lf 7674566191972782178324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2089087)) (node (node (lf 954862087519248530) (lf 8855247889082935050268) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824107) (lf 128657088397396) (lf 12550824107) (lf 12550824107)) (node (lf 123710025195735) (lf 7674638258362913259556) (lf 123710025195735) (lf 123710025195735)) (lf 3391797)) (node (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1144039658134208584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15504007335) (lf 3539301)) (node (node (lf 11342766245) (lf 8855464070661142249516) (lf 11342766245) (lf 11342766245)) (node (lf 13893198023) (lf 972865488294707232) (lf 13893198023) (lf 13893198023)) (lf 140203773485287) (lf 10469212184)))) (node (node (node (node (lf 548899) (lf 918828887084204056) (lf 548899) (lf 548899)) (node (lf 8633913990596238000266) (lf 918833285130944564) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353741) (lf 7969660049559096819724) (lf 132506252353741) (lf 132506252353741)) (lf 132507124760752)) (node (node (lf 1433739) (lf 1035944469373550616) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 1053944574500208698) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 7969741119849947774998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211535)) (node (node (lf 48930482233367) (lf 131951865233436) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200551866543) (lf 126459138850916) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457315872) (lf 7231979457584931782704) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408201)) (node (node (lf 12013854883) (lf 8043744278822639026216) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 9371909876321398472788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1876137) (lf 3359091))) (node (node (node (lf 4630814725) (lf 1026919677798285336) (lf 4630814725) (lf 4630814725)) (node (lf 3288719403) (lf 8412679166894570913844) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 7674539165976971395084) (lf 14698602707) (lf 14698602707)) (lf 135255098540210)) (node (node (lf 14027071633) (lf 1080987063388209176) (lf 14027071633) (lf 14027071633)) (node (lf 34638307680295) (lf 8634103149472806371386) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272279) (lf 6051252716781923729434) (lf 15101272279) (lf 15101272279)) (lf 3440925)) (node (node (lf 981870491076804746) (lf 9371900838335818137628) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161600707) (lf 1053954470104891464) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 7969885260326791331908) (lf 15504023779) (lf 15504023779)) (lf 3424597)) (node (node (lf 99517145063557) (lf 8412553061706957799468) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388921869) (lf 9371972927815693402198) (lf 44535388921869) (lf 44535388921869)) (lf 1071985919098699946) (lf 3539325))) (node (node (node (lf 1179780) (lf 1026922976333217816) (lf 1179780) (lf 1179780)) (node (lf 16040452267) (lf 117659958689846) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 5903651739295679725588) (lf 119311307415701) (lf 119311307415701)) (lf 17114783927)) (node (node (lf 1220629) (lf 8633832917002489233436) (lf 1220629) (lf 1220629)) (node (lf 3691323417) (lf 117661435084876) (lf 3691323417) (lf 3691323417)) (node (lf 999919527894007962) (lf 7969786161343779700768) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522857)) (node (node (lf 10805813397) (lf 7896017203845363302440) (lf 10805813397) (lf 10805813397)) (node (lf 117111747289221) (lf 1026940568519524424) (lf 117111747289221) (lf 117111747289221)) (lf 15369789637) (lf 3318163)) (node (node (lf 127005875314855) (lf 7822338316140471222316) (lf 127005875314855) (lf 127005875314855)) (node (lf 6376005711) (lf 666609718516678668) (lf 6376005711) (lf 6376005711)) (lf 69826438324303) (lf 14227767307))) (node (node (node (lf 112710479126669) (lf 117653516124184) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030800529) (lf 12482838586) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441748167) (lf 7010528441314304147476) (lf 119311441748167) (lf 119311441748167)) (lf 14093884496544902398014)) (node (node (lf 30238247673875) (lf 7527091322972686172188) (lf 30238247673875) (lf 30238247673875)) (node (lf 102816351084699) (lf 123159664394326) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862863) (lf 7674728330355460833316) (lf 140202833862863) (lf 140202833862863)) (lf 3178809)) (node (node (lf 87046200935750735069642768) (lf 125355600674856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 126457663250626) (lf 1080992560946430024) (lf 126457663250626) (lf 126457663250626)) (lf 16577781959) (lf 3457383)) (node (node (lf 1384615) (lf 7822239241346715402292) (lf 1384615) (lf 1384615)) (node (lf 16040714439) (lf 936853183950094398) (lf 16040714439) (lf 16040714439)) (lf 9372026984762366017742) (lf 1026906483658555416)))) (node (node (node (node (lf 1335429) (lf 1008900880973791256) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 1026919677798449204) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670284) (lf 6272568601973985820684) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1007699)) (node (node (lf 1187857) (lf 981902372551442456) (lf 1187857) (lf 1187857)) (node (lf 3557187621) (lf 8855355991966666555450) (lf 3557187621) (lf 3557187621)) (node (lf 48934106603593) (lf 7010555464011580047382) (lf 48934106603593) (lf 48934106603593)) (lf 3326223)) (node (node (lf 5972959257) (lf 963856087936204828) (lf 5972959257) (lf 5972959257)) (node (lf 139650796044462) (lf 128658296356966) (lf 139650796044462) (lf 139650796044462)) (node (lf 123710025113761) (lf 7305793463174249873470) (lf 123710025113761) (lf 123710025113761)) (lf 3195211)) (node (node (lf 8338730055520019054755) (lf 9371954888128416448552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 8855464092651374805076) (lf 120410282221763) (lf 120410282221763)) (lf 61030076604459) (lf 3506547))) (node (node (node (lf 1613957) (lf 12214255640) (lf 1613957) (lf 1613957)) (node (lf 3154468903) (lf 8265123228703135580212) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 7231844329804901122060) (lf 14698569875) (lf 14698569875)) (lf 2023543)) (node (node (lf 1812111379) (lf 1080989262411497496) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 9371999934020294885434) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 7305631313796454940698) (lf 52232909840411) (lf 52232909840411)) (lf 3211553)) (node (node (lf 1286173) (lf 8634112140179386712092) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 1008922871206674504) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 8781623065464292442182) (lf 15772475619) (lf 15772475619)) (lf 3359063)) (node (node (lf 8412526040113757855906) (lf 112161729380396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12249124497688531386436) (lf 8855464095949909688410) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7315742765) (lf 3441023))) (node (node (node (lf 106507) (lf 13690830872) (lf 106507) (lf 106507)) (node (lf 8781505959783715651750) (lf 126456051843126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118761551593620) (lf 7231817312605183361044) (lf 118761551593620) (lf 118761551593620)) (lf 2023641)) (node (node (lf 46732801187861) (lf 7822194192156302082076) (lf 46732801187861) (lf 46732801187861)) (node (lf 171527438139416) (lf 126457528238156) (lf 171527438139416) (lf 171527438139416)) (node (lf 53332690034719) (lf 8191210140623480274976) (lf 53332690034719) (lf 53332690034719)) (lf 3260715)) (node (node (lf 4228128799) (lf 100066832859176) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 1144034160575987784) (lf 954875284410613892) (lf 954875284410613892)) (lf 1892455) (lf 3440993)) (node (node (lf 1035927981531660455) (lf 8412670155297269645356) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7449731147) (lf 891794098334777364) (lf 7449731147) (lf 7449731147)) (lf 110621361574202983892762670) (lf 15435874315))) (node (node (node (lf 6346382602072256233604) (lf 128649974579224) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080961228892078224) (lf 119859250413626) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804250415303) (lf 7453367392674450538516) (lf 135804250415303) (lf 135804250415303)) (lf 140204243271902)) (node (node (lf 84022336846697872777953286) (lf 837755297430192156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1532061) (lf 131955757547606) (lf 1532061) (lf 1532061)) (node (lf 140202699579599) (lf 7305766428382346068006) (lf 140202699579599) (lf 140202699579599)) (lf 3473723)) (node (node (lf 123156108116112) (lf 139649252048936) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535120453701) (lf 8412670172889455689804) (lf 44535120453701) (lf 44535120453701)) (lf 127008828350631) (lf 3441003)) (node (node (lf 1400875) (lf 8486340042399976734772) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 5534689831825006821388) (lf 62128917192783) (lf 62128917192783)) (lf 9372026984762097385646) (lf 1144000075715018776)))) (node (node (node (node (lf 1597579) (lf 1144008871808172056) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 7822338320538517733428) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 7674521151578461880332) (lf 1728595) (lf 1728595)) (lf 679987)) (node (node (lf 5436219409) (lf 1053959967663112216) (lf 5436219409) (lf 5436219409)) (node (lf 12148170917) (lf 8855392020763685584954) (lf 12148170917) (lf 12148170917)) (node (lf 48934106505241) (lf 8191210135125922136086) (lf 48934106505241) (lf 48934106505241)) (lf 3227927)) (node (node (lf 85231410240267290920763402) (lf 1080949679992668188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 139653681234026) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 8781532989073698357310) (lf 123709957996704) (lf 123709957996704)) (lf 3457357)) (node (node (lf 55528357437477) (lf 7896017206044386557996) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314768067) (lf 8855491114249139077204) (lf 129207314768067) (lf 129207314768067)) (lf 131407411962059) (lf 3187075))) (node (node (node (lf 11074183301) (lf 1035927976698888216) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 9371954894725486215220) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486623812) (lf 7010528436916257636364) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7986798679)) (node (node (lf 12013707411) (lf 1144046255204073496) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 14630469704) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696388194831515674) (lf 7231979445490303877146) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227941)) (node (node (lf 18143888187405) (lf 7822194198753371848744) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505183301) (lf 1144030862041055304) (lf 55530505183301) (lf 55530505183301)) (lf 15772442787) (lf 3490135)) (node (node (lf 1368103) (lf 126455380754476) (lf 1368103) (lf 1368103)) (node (lf 114362968260804) (lf 8634112177562782056544) (lf 114362968260804) (lf 114362968260804)) (lf 7315693645) (lf 123151744958475))) (node (node (node (lf 1155211) (lf 15033171992) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795126824) (lf 918834384642572342) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 52232775721031) (lf 6125039689778361270292) (lf 52232775721031) (lf 52232775721031)) (lf 1007707)) (node (node (lf 117108525670533) (lf 98966515908636) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751532957909034) (lf 119860995244116) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105784551419033653416149022) (lf 7010528450110397169700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178801)) (node (node (lf 6375596059) (lf 8633913988392851816488) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839556) (lf 1144037459110920264) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 13208400238163494748198) (lf 3391845)) (node (node (lf 2751782949) (lf 8855419034664868462636) (lf 2751782949) (lf 2751782949)) (node (lf 14027448523) (lf 855771898385514528) (lf 14027448523) (lf 14027448523)) (lf 132507192090799) (lf 1144034160575987719))) (node (node (node (lf 253969) (lf 963882476215304216) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 128655343566906) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068487) (lf 7674755343157132083220) (lf 135804653068487) (lf 135804653068487)) (lf 1148553160883421374)) (node (node (lf 84023517546408279781031942) (lf 112160655638556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102266662387868) (lf 126458467762266) (lf 102266662387868) (lf 102266662387868)) (node (lf 1144037465621446862) (lf 7674737338654227218470) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3350935)) (node (node (lf 2617548835) (lf 1008898681950765096) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095364) (lf 8265105227498765598796) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 135805189808295) (lf 3309935)) (node (node (lf 90068884532267569981440010) (lf 117659824472116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192777) (lf 6124985642184786214924) (lf 62128917192777) (lf 62128917192777)) (lf 62129722499121) (lf 963862685005709336))))) (node (node (node (node (node (lf 548875) (lf 837764092583575576) (lf 548875) (lf 548875)) (node (lf 6862972516324592599178) (lf 128654940913716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553901350691461298454544) (lf 7305577262904345001996) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16175194321)) (node (node (lf 1187979) (lf 981901273039798296) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 981886979388538938) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 6272631657866327261206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3482023)) (node (node (lf 14362787991) (lf 125354795368476) (lf 14362787991) (lf 14362787991)) (node (lf 11732696719070564040734) (lf 128657893703776) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332689952801) (lf 8191210146121038413866) (lf 53332689952801) (lf 53332689952801)) (lf 3260743)) (node (node (lf 12013838499) (lf 8412634124301227360296) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 8855491109851092566092) (lf 58829979623499) (lf 58829979623499)) (lf 1892521) (lf 3457393))) (node (node (node (lf 1089541) (lf 954862082686615576) (lf 1089541) (lf 1089541)) (node (lf 11611185293) (lf 9371900851529957670964) (lf 11611185293) (lf 11611185293)) (node (lf 14698586323) (lf 7231817308207136849932) (lf 14698586323) (lf 14698586323)) (lf 1859795)) (node (node (lf 1450129) (lf 1080983764853276696) (lf 1450129) (lf 1450129)) (node (lf 4228309031) (lf 9371927876426256826426) (lf 4228309031) (lf 4228309031)) (node (lf 12691792317210438467608) (lf 7969885235038023893014) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3277083)) (node (node (lf 120409073885339) (lf 8412670146501176623132) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 1008918473160097864) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 8191291221909447508030) (lf 7181475939) (lf 7181475939)) (lf 3342673)) (node (node (lf 99517145063587) (lf 819749695013699628) (lf 99517145063587) (lf 99517145063587)) (node (lf 8634058124478159274122) (lf 8486511197877514797142) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 130857656139946) (lf 3441021))) (node (node (node (lf 581639) (lf 963872580610506776) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 12214403126) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 7969849200743446724620) (lf 119311307530437) (lf 119311307530437)) (lf 2023607)) (node (node (lf 12013756563) (lf 756690504137375772) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220062870) (lf 16107044936) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122060489244826) (lf 6272640670563140157472) (lf 122060489244826) (lf 122060489244826)) (lf 3309863)) (node (node (lf 10537361557) (lf 98967321215016) (lf 10537361557) (lf 10537361557)) (node (lf 125907840311491) (lf 1053959967663112264) (lf 125907840311491) (lf 125907840311491)) (lf 13134604253569890156580) (lf 3490139)) (node (node (lf 88859811120685952352403462) (lf 1026915279751938092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 8855491123045232099428) (lf 1695823) (lf 1695823)) (lf 69826572574827) (lf 589835))) (node (node (node (lf 42334217805837) (lf 17046683672) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849709) (lf 7822338321638029361206) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151126) (lf 7969714097152671875092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69826438225983)) (node (node (lf 954862087049461892) (lf 9371756723147742019612) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276715) (lf 131955623329876) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195727) (lf 7231979450987862016036) (lf 123710025195727) (lf 123710025195727)) (lf 3424565)) (node (node (lf 53328528777241) (lf 117659019165736) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 1053968763756265544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577847527) (lf 3359079)) (node (node (lf 11342766245) (lf 8855491092258906521644) (lf 11342766245) (lf 11342766245)) (node (lf 14966972619) (lf 972865488697360416) (lf 14966972619) (lf 14966972619)) (lf 140203773485263) (lf 85766739034136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857684640038936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695749628042) (lf 954862082686779444) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085556881) (lf 8191020978444014092300) (lf 123709085556881) (lf 123709085556881)) (lf 974947)) (node (node (lf 1695883) (lf 1053958868151468056) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 1080966172667084858) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 8191102048734865047574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 5972893719) (lf 139648446742556) (lf 5972893719) (lf 5972893719)) (node (lf 140200551833775) (lf 128658162139236) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401054597152) (lf 7969849220534656024624) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424585)) (node (node (lf 15235080355) (lf 8486466136592473571368) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 8412724220483030745172) (lf 113813212455107) (lf 113813212455107)) (lf 1974441) (lf 3391859))) (node (node (node (lf 1155205) (lf 1035926877187244056) (lf 1155205) (lf 1155205)) (node (lf 3288719399) (lf 8486466143189543338036) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 6051252709085342334988) (lf 14430134467) (lf 14430134467)) (lf 958565)) (node (node (lf 14027202705) (lf 1144037459110920216) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 8855464078357723643962) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 6125039693076896153626) (lf 15101272277) (lf 15101272277)) (lf 3490077)) (node (node (lf 981886983818403978) (lf 8043744272225569259548) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 15235342531) (lf 1080976068271767624) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 7969930297422576746566) (lf 15772459235) (lf 15772459235)) (lf 3473749)) (node (node (lf 125906229469349) (lf 8855274919476792344620) (lf 125906229469349) (lf 125906229469349)) (node (lf 42336231399437) (lf 9372026971011221946454) (lf 42336231399437) (lf 42336231399437)) (lf 7584194667) (lf 3359103))) (node (node (node (lf 11275468932) (lf 1053944574500093976) (lf 11275468932) (lf 11275468932)) (node (lf 12819226791) (lf 119858981978166) (lf 12819226791) (lf 12819226791)) (node (lf 118761551708356) (lf 6051225691885624573972) (lf 118761551708356) (lf 118761551708356)) (lf 16577781975)) (node (node (lf 29139004497941) (lf 6641602571436743295004) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557105689) (lf 119860458373196) (lf 3557105689) (lf 3557105689)) (node (lf 1826911) (lf 7231979448788838760480) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 720662262378037388) (lf 8043591156435308150824) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311429) (lf 1035947767908483144) (lf 125907840311429) (lf 125907840311429)) (lf 15369789605) (lf 3342687)) (node (node (lf 819750800968704162) (lf 8412634126500250615852) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 7449747535) (lf 666609718919331852) (lf 7449747535) (lf 7449747535)) (lf 110620845065368920025317422) (lf 15033171975))) (node (node (node (lf 112711552868493) (lf 123151745351704) (lf 112711552868493) (lf 112711552868493)) (node (lf 797232803100295312) (lf 112162668904506) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748119) (lf 7305703368091958116372) (lf 119311441748119) (lf 119311441748119)) (lf 140204310388959)) (node (node (lf 47830433718291) (lf 7822239228152575868956) (lf 47830433718291) (lf 47830433718291)) (node (lf 855786745484361882) (lf 125358687682646) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245099727) (lf 8191246171619522560036) (lf 122610245099727) (lf 122610245099727)) (lf 3277113)) (node (node (lf 10625756950164884619280) (lf 126455112319016) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 126458200121538) (lf 1144042956669141064) (lf 126458200121538) (lf 126458200121538)) (lf 15503777959) (lf 3506535)) (node (node (lf 11879653541) (lf 102266661453876) (lf 11879653541) (lf 11879653541)) (node (lf 16040845519) (lf 936857582399258694) (lf 16040845519) (lf 16040845519)) (lf 9372026984762366017710) (lf 1035913683047514136)))) (node (node (node (node (lf 1597573) (lf 1026915279751708696) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1035926877187407924) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080978823360118928) (lf 6493929530858903093260) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1007667)) (node (node (lf 3288473613) (lf 1008923970718318616) (lf 3288473613) (lf 3288473613)) (node (lf 3557187605) (lf 9371864826031473524794) (lf 3557187605) (lf 3557187605)) (node (lf 48934106603545) (lf 7305766419586253045782) (lf 48934106603545) (lf 48934106603545)) (lf 3195157)) (node (node (lf 1269787) (lf 1026906483658915868) (lf 1269787) (lf 1269787)) (node (lf 139650796011694) (lf 131956831289446) (lf 139650796011694) (lf 139650796011694)) (node (lf 123709622460577) (lf 7453367415764194721854) (lf 123709622460577) (lf 123709622460577)) (lf 3244363)) (node (node (lf 1351717) (lf 98967589650476) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 8634112170965712289876) (lf 129206375243971) (lf 129206375243971)) (lf 109412288176133265261609034) (lf 3539315))) (node (node (node (lf 10000375941) (lf 100060390408216) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 8412697181293080428596) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 7305631306099873546252) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523800679)) (node (node (lf 1812127763) (lf 1053968763756265496) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 13690830920) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 7674566195271317061658) (lf 50033349713947) (lf 50033349713947)) (lf 3244321)) (node (node (lf 18143888236565) (lf 8855473069064303984668) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 1026937269984591944) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 8191327260602071187536) (lf 15504007363) (lf 15504007363)) (lf 3408215)) (node (node (lf 8412490009117514285188) (lf 116559775957036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124496039062568972) (lf 9371999951612480929882) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7584194661) (lf 3473791))) (node (node (node (lf 221195) (lf 14227767320) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 128655075131446) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 7305604288900155785236) (lf 1761367) (lf 1761367)) (lf 2015448)) (node (node (lf 83417800140907063963435012) (lf 8412490002516081475612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 131955086458956) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 8781505950983259668512) (lf 69825498701911) (lf 69825498701911)) (lf 3309867)) (node (node (lf 6375612447) (lf 819747495990444072) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878448541828) (lf 1026943867054456904) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 61029808136231) (lf 3490145)) (node (node (lf 1035927981531652258) (lf 8855392013067104190508) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6375989319) (lf 720658412006014998) (lf 6375989319) (lf 6375989319)) (lf 132507192090855) (lf 112155286896647))) (node (node (node (lf 7526974222789667537028) (lf 131948912115736) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 7674728321559367811092) (lf 119311441649815) (lf 119311441649815)) (lf 140204243271870)) (node (node (lf 84023517438318590189256710) (lf 7822257242551085383708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482925) (lf 139652339056726) (lf 1482925) (lf 1482925)) (node (lf 1008928926708973774) (lf 7969849215037097885734) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244351)) (node (node (lf 15033704604) (lf 918826688061177896) (lf 15033704604) (lf 15033704604)) (node (lf 48933166964805) (lf 8634031101774372962380) (lf 48933166964805) (lf 48933166964805)) (lf 135805726941383) (lf 3457387)) (node (node (lf 58827831877675) (lf 12080185396) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395977) (lf 5682263784414951669772) (lf 53331750395977) (lf 53331750395977)) (lf 9372022478413690945710) (lf 11274616856)))) (node (node (node (node (lf 1335443) (lf 819754091852234776) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 8855355988668131672116) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839167571) (lf 6051225687487578062860) (lf 5839167571) (lf 5839167571)) (lf 111830139851395718072385586)) (node (node (lf 1187981) (lf 1080981565829988376) (lf 1187981) (lf 1187981)) (node (lf 12148170901) (lf 9371900854828492554298) (lf 12148170901) (lf 12148170901)) (node (lf 53332287332425) (lf 8781505945485701529622) (lf 53332287332425) (lf 53332287332425)) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 7822338307344378200092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 139654083887216) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976446263456) (lf 7674737351848366751806) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490125)) (node (node (lf 55528894308389) (lf 8043591158634331406380) (lf 55528894308389) (lf 55528894308389)) (node (lf 8043708269824413548682) (lf 9371999948313946046548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 131407411962027) (lf 3219847))) (node (node (node (lf 13221666949) (lf 1144014369366392856) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 8486529193584326639668) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623764) (lf 7305676342096147333132) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 7986798647)) (node (node (lf 14161191059) (lf 6346436651858344083484) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 15033172040) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245066955) (lf 7969849208440028119066) (lf 122610245066955) (lf 122610245066955)) (lf 3162407)) (node (node (lf 1279039888305635348) (lf 7895981175048344272936) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55531042054213) (lf 981902372551442504) (lf 55531042054213) (lf 55531042054213)) (lf 8634112179769926238370) (lf 3277145)) (node (node (lf 56628540153895) (lf 131952938975276) (lf 56628540153895) (lf 56628540153895)) (node (lf 936861435992506508) (lf 8855473106447699329120) (lf 936861435992506508) (lf 936861435992506508)) (lf 7315693613) (lf 11543085063))) (node (node (node (lf 1269899) (lf 15301640216) (lf 1269899) (lf 1269899)) (node (lf 91882494582086001678942224) (lf 1008906378532159542) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775720983) (lf 7010483405318030360596) (lf 52232775720983) (lf 52232775720983)) (lf 1007675)) (node (node (lf 117110136283269) (lf 810733699665920028) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104751532957909018) (lf 123159530176596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664121374) (lf 7305676355290286866468) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211569)) (node (node (lf 4228112407) (lf 9371783751342576058408) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 1035953265466703944) (lf 1630279) (lf 1630279)) (lf 13208400242012120989734) (lf 3424613)) (node (node (lf 3288670247) (lf 8412724198492798189612) (lf 3288670247) (lf 3288670247)) (node (lf 14027448519) (lf 891800695001890848) (lf 14027448519) (lf 14027448519)) (lf 140203907735783) (lf 774704900767711256))) (node (node (node (lf 647185) (lf 1008918473160097816) (lf 647185) (lf 647185)) (node (lf 12282405043) (lf 131953878499386) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 5903651740395191353366) (lf 122609976533143) (lf 122609976533143)) (lf 3187075)) (node (node (lf 118209782145171) (lf 116558702215196) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (node (lf 1144036915530088654) (lf 7969885243834116915238) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3547567)) (node (node (lf 2885984291) (lf 1026913080728682536) (lf 2885984291) (lf 2885984291)) (node (lf 1477229061188665412) (lf 8412724216084984234060) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 9076870067985174806694) (lf 3342703)) (node (node (lf 129204361732267) (lf 119858847760436) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843385361) (lf 6272559594774731063308) (lf 62127843385361) (lf 62127843385361)) (lf 1657386792662171728) (lf 1008898681950502936))))) (node (node (node (node (node (lf 286739) (lf 11543085080) (lf 286739) (lf 286739)) (node (lf 8633859947400709554314) (lf 131953475846196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573325) (lf 7453151215494289850380) (lf 123709085573325) (lf 123709085573325)) (lf 16175194289)) (node (node (lf 1433745) (lf 1008922871206674456) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 1026922976333332538) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 6493992586751244533782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195149)) (node (node (lf 1677910037) (lf 126454307012636) (lf 1677910037) (lf 1677910037)) (node (lf 96114251522628260181950494) (lf 131956428636256) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332287299617) (lf 8781505956480817807402) (lf 53332287299617) (lf 53332287299617)) (lf 3293511)) (node (node (lf 15235063971) (lf 8265096200508301541416) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 9372026965513663807564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1974501) (lf 3482023))) (node (node (node (lf 1409392645) (lf 963869282075574296) (lf 1409392645) (lf 1409392645)) (node (lf 792728653582860428) (lf 8043744285419708792884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 7305604284502109274124) (lf 14295916739) (lf 14295916739)) (lf 1859763)) (node (node (lf 1712273) (lf 1144034160575987736) (lf 1712273) (lf 1712273)) (node (lf 4228309015) (lf 8855446063959214129210) (lf 4228309015) (lf 4228309015)) (node (lf 123709622509781) (lf 8781541974282720559126) (lf 123709622509781) (lf 123709622509781)) (lf 3293467)) (node (node (lf 120409073868947) (lf 8486457122796149047324) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1026932871938015304) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 8191327250706466537534) (lf 6778806339) (lf 6778806339)) (lf 3375445)) (node (node (lf 125905692565667) (lf 102266124582956) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 8855446079352376918102) (lf 1679437) (lf 1679437)) (lf 130857655943338) (lf 3473789))) (node (node (node (lf 11342585989) (lf 981886979388424216) (lf 11342585989) (lf 11342585989)) (node (lf 11745452199) (lf 112162400469046) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 8781505939988143390732) (lf 119311307530389) (lf 119311307530389)) (lf 17114783975)) (node (node (lf 14161240211) (lf 7527028272577902870556) (lf 14161240211) (lf 14161240211)) (node (lf 3691421737) (lf 17046683720) (lf 3691421737) (lf 3691421737)) (node (lf 122060489179290) (lf 7010528447911373914144) (lf 122060489179290) (lf 122060489179290)) (lf 3326247)) (node (node (lf 10537361549) (lf 7527082322370501181480) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182403) (lf 1144031961552699464) (lf 125908377182403) (lf 125908377182403)) (lf 107598678076771388835266596) (lf 3162463)) (node (node (lf 100616656707747) (lf 1053936877918814252) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436465227) (lf 9372026978707803340900) (lf 5436465227) (lf 5436465227)) (lf 69826572574823) (lf 1138760))) (node (node (node (lf 80999653353768227677749252) (lf 112155286896664) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390276241) (lf 8412634131997808754742) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511405016791359471638) (lf 6493992585651732906004) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 14093884496544902529118)) (node (node (lf 954862087519248516) (lf 100066027552796) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015911276699) (lf 139652204838996) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862875) (lf 7969849213937586257956) (lf 140202833862875) (lf 140202833862875)) (lf 3473717)) (node (node (lf 53328528777233) (lf 119858042454056) (lf 53328528777233) (lf 53328528777233)) (node (lf 118211393151171) (lf 1080990361923141704) (lf 118211393151171) (lf 118211393151171)) (lf 16040911047) (lf 3408231)) (node (node (lf 11879653543) (lf 100067638165556) (lf 11879653543) (lf 11879653543)) (node (lf 16040714443) (lf 999887086058979360) (lf 16040714443) (lf 16040714443)) (lf 140203773485231) (lf 918820090991050776)))) (node (node (node (node (lf 1138821) (lf 963864884028997656) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 963869282075738164) (lf 1417261) (lf 1417261)) (node (lf 132505178579089) (lf 8781316788803793485836) (lf 132505178579089) (lf 132505178579089)) (lf 974899)) (node (node (lf 1695919) (lf 1080980466318344216) (lf 1695919) (lf 1695919)) (node (lf 6863008549520194945170) (lf 7822338323837052616762) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 6494019608349008805910) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 2214797333) (lf 918820090991411228) (lf 2214797333) (lf 2214797333)) (node (lf 105015844192430) (lf 131956697071716) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025179345) (lf 8781505959779352690736) (lf 123710025179345) (lf 123710025179345)) (lf 3457353)) (node (node (lf 12013887651) (lf 9371927866530652176424) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 8855446078252865290324) (lf 120410416455883) (lf 120410416455883)) (lf 131956832239784) (lf 3424627))) (node (node (node (lf 1220741) (lf 1080962874132037656) (lf 1220741) (lf 1220741)) (node (lf 4228259887) (lf 8855401024664405458996) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 6125039685380314759180) (lf 14430134419) (lf 14430134419)) (lf 958549)) (node (node (lf 1204243) (lf 1035953265466703896) (lf 1204243) (lf 1204243)) (node (lf 65425170161703) (lf 9371972912422530613306) (lf 65425170161703) (lf 65425170161703)) (node (lf 123159866687700) (lf 7010483408616565243930) (lf 123159866687700) (lf 123159866687700)) (lf 3522845)) (node (node (lf 8043618171440365453450) (lf 8855401011470265925660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161633475) (lf 963886874261880904) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 8781587036667273412678) (lf 15369789635) (lf 15369789635)) (lf 3490133)) (node (node (lf 125905692565637) (lf 9371783753541599313964) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 8855446081551400173658) (lf 44535388872717) (lf 44535388872717)) (lf 7315742821) (lf 3383707))) (node (node (node (lf 1376388) (lf 1080966172666970136) (lf 1376388) (lf 1376388)) (node (lf 16040452263) (lf 123157516910646) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708308) (lf 6125012668180596998164) (lf 118761551708308) (lf 118761551708308)) (lf 16577781943)) (node (node (lf 46731190542357) (lf 94568469331996) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405152774043533336) (lf 123158993305676) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 53332690034775) (lf 7674701306558673305632) (lf 53332690034775) (lf 53332690034775)) (lf 3195179)) (node (node (lf 2214846491) (lf 8486313014205142695976) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 1053962166686400584) (lf 125908377182341) (lf 125908377182341)) (lf 15369543845) (lf 3375457)) (node (node (lf 1035923583082487970) (lf 8633995055385167888428) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 5302214727) (lf 855760903269236748) (lf 5302214727) (lf 5302214727)) (lf 110621361578709332567638062) (lf 15033171979))) (node (node (node (lf 112710479093893) (lf 125351037042712) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080961229026328744) (lf 116560715481146) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122610110881991) (lf 7231979442191768993812) (lf 122610110881991) (lf 122610110881991)) (lf 140204310388927)) (node (node (lf 30238650343447) (lf 8486322014807327686684) (lf 30238650343447) (lf 30238650343447)) (node (lf 1532085) (lf 126458199326806) (lf 1532085) (lf 1532085)) (node (lf 140202699612375) (lf 7453250308979743342630) (lf 140202699612375) (lf 140202699612375)) (lf 3359035)) (node (node (lf 123705863938193) (lf 128654135607336) (lf 123705863938193) (lf 123705863938193)) (node (lf 126458200178887) (lf 1144046255204073544) (lf 126458200178887) (lf 126458200178887)) (lf 131407143526599) (lf 3359083)) (node (node (lf 1384613) (lf 7822257255745224917044) (lf 1384613) (lf 1384613)) (node (lf 1712209) (lf 1071965570817966150) (lf 1712209) (lf 1712209)) (lf 8855513644349823500462) (lf 1053928081825431576)))) (node (node (node (node (lf 1204363) (lf 1035922479140667416) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1080962874132201524) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898670224) (lf 7231799293808627335180) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 811091)) (node (node (lf 3288604689) (lf 1026938369496236056) (lf 3288604689) (lf 3288604689)) (node (lf 3557072917) (lf 8043735281518988918842) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348809) (lf 7674701301061115166742) (lf 53332287348809) (lf 53332287348809)) (lf 3162391)) (node (node (lf 50031738724379) (lf 1035913683047874588) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019321196298414) (lf 139653412798566) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123709958062288) (lf 7674728344649111994430) (lf 123709958062288) (lf 123709958062288)) (lf 3260747)) (node (node (lf 55528357404707) (lf 810742495758942252) (lf 55528357404707) (lf 55528357404707)) (node (lf 129207314784459) (lf 8855473099850629562452) (lf 129207314784459) (lf 129207314784459)) (lf 109412288176133265261609002) (lf 3252619))) (node (node (node (lf 11074117765) (lf 954863182198259736) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 8486484157588052852788) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 7674566187574735667212) (lf 1744981) (lf 1744981)) (lf 8523800663)) (node (node (lf 10134659219) (lf 1080990361923141656) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 14227767368) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844703002698) (lf 6493992588950267789338) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277089)) (node (node (lf 18143888236557) (lf 94569274638376) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530236715075) (lf 1053958868151468104) (lf 55530236715075) (lf 55530236715075)) (lf 15504007331) (lf 3424599)) (node (node (lf 8412526040113556504708) (lf 123156845821996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124497688531337228) (lf 9372026973210245202010) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7584194637) (lf 3506559))) (node (node (node (lf 352267) (lf 14362001432) (lf 352267) (lf 352267)) (node (lf 62125695672361) (lf 131953610063926) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721043) (lf 7674539170375017906196) (lf 52232775721043) (lf 52232775721043)) (lf 1040507)) (node (node (lf 117108525670547) (lf 8855211860285916020764) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 139651667968076) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 7674737335355692335136) (lf 69825364451415) (lf 69825364451415)) (lf 3457325)) (node (node (lf 2080595991) (lf 102265856147496) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 1035951066443415624) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13208400242012121219142) (lf 3514795)) (node (node (lf 1384489) (lf 8412697176895033917484) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 936831194120192022) (lf 7449731143) (lf 7449731143)) (lf 140203907735787) (lf 123151745351691))) (node (node (node (lf 7527046286980976582794) (lf 139646433034264) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 125356808634426) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 7674737328758622568468) (lf 135804250415255) (lf 135804250415255)) (lf 140204243140798)) (node (node (lf 84023517546404981246148614) (lf 9371783744745506291740) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482909) (lf 123159932829786) (lf 1482909) (lf 1482909)) (node (lf 1144037465621479638) (lf 8191210143922015158310) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277119)) (node (node (lf 123156108116112) (lf 954855485617012776) (lf 123156108116112) (lf 123156108116112)) (node (lf 48933703852103) (lf 8855392030659290234956) (lf 48933703852103) (lf 48933703852103)) (lf 135805726941351) (lf 3260783)) (node (node (lf 90067113590792198824411146) (lf 112162266251316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843418185) (lf 5903624713299868942348) (lf 62127843418185) (lf 62127843418185)) (lf 1974385) (lf 92363808899096)))) (node (node (node (node (lf 1597587) (lf 837768490630152216) (lf 1597587) (lf 1597587)) (node (lf 11611234469) (lf 8412670159695316156468) (lf 11611234469) (lf 11611234469)) (node (lf 6107603027) (lf 6125012663782550487052) (lf 6107603027) (lf 6107603027)) (lf 2023651)) (node (node (lf 10805715085) (lf 1144031961552699416) (lf 10805715085) (lf 10805715085)) (node (lf 12148056213) (lf 8412697184591615311930) (lf 12148056213) (lf 12148056213)) (node (lf 53332287332377) (lf 7453367393773962166294) (lf 53332287332377) (lf 53332287332377)) (lf 3293463)) (node (node (lf 85232590957989897410068490) (lf 8412634117704157593628) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 954875276826345544) (lf 5033746499) (lf 5033746499)) (node (lf 123709555343520) (lf 7969885257028256448574) (lf 123709555343520) (lf 123709555343520)) (lf 3178833)) (node (node (lf 55528894341157) (lf 8486313016404165951532) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634004080183119200394) (lf 9372026969911710318676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131407411765419) (lf 3375485))) (node (node (node (lf 13221798021) (lf 12482723864) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 102266795671606) (lf 11879702699) (lf 11879702699)) (node (lf 102762974708232082422267924) (lf 7453250294686092181516) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2089207)) (node (node (lf 10403111059) (lf 6715371533333206204444) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161190) (lf 15301640264) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066907) (lf 8781541976481743814682) (lf 122610245066907) (lf 122610245066907)) (lf 3211559)) (node (node (lf 1279038238836817932) (lf 8486276985408123666472) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 1008923970718318664) (lf 55531042086981) (lf 55531042086981)) (lf 1876069) (lf 3359067)) (node (node (lf 88858040197222780681601030) (lf 139649520484396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114362968260748) (lf 9371981940512506298464) (lf 114362968260748) (lf 114362968260748)) (lf 7315497005) (lf 12080734260))) (node (node (node (lf 1400971) (lf 15435874328) (lf 1400971) (lf 1400971)) (node (lf 11216124826914795126800) (lf 1026920777310076982) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106488855) (lf 7231844334202947633172) (lf 48934106488855) (lf 48934106488855)) (lf 1007725)) (node (node (lf 810733704834072708) (lf 8412526031313100505116) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11585104749883086422042) (lf 125358553464916) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424395685918) (lf 7010555471708161441828) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244337)) (node (node (lf 6375596055) (lf 11274879016) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 1053967664244621384) (lf 56630687899719) (lf 56630687899719)) (lf 16040911075) (lf 3457381)) (node (node (lf 3288670245) (lf 8855446056262632734764) (lf 3288670245) (lf 3288670245)) (node (lf 14966989007) (lf 891800695404544032) (lf 14966989007) (lf 14966989007)) (lf 140203907735759) (lf 819740897712504856))) (node (node (node (lf 385055) (lf 1026932871938015256) (lf 385055) (lf 385055)) (node (lf 12550840499) (lf 139650460008506) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068439) (lf 7010456384819777716246) (lf 135804653068439) (lf 135804653068439)) (lf 3195139)) (node (node (lf 12215050386) (lf 117658213859356) (lf 12215050386) (lf 12215050386)) (node (lf 69823216705591) (lf 139652607492186) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 7010555475006696325162) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 2886000675) (lf 1035920280117641256) (lf 2886000675) (lf 2886000675)) (node (lf 1477229061658452038) (lf 8634103159368411021388) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 1892581) (lf 3375473)) (node (node (lf 129204227498147) (lf 123157382692916) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553310987325458780586000) (lf 6493920523659648335884) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1657386792662171696) (lf 1035920280117379096))))))
set_option maxRecDepth 524288 in
private def p26524 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bf436c46cb8dfa1b2a357c6fd0d5d1d563ab87548e8b1d5c3a2473b8eae1cea397c7570e5d1c763ab871c8e231d5c38846ad8eae1ab23bac7870ee91dae3c3876a8e371e1c38d470f8f0e1c3a3afc7870ebd1de63d7878a8edf1ebc3b747658f5e1d9237dc6fb0ef91d3637d874c8e4b1bec392474b8e961dea3a4c7790e911cf63bc873c8ddb1de437646b78ef21ada330c7ab0cc11e9e3d486608f431e84330479f8f3e19823d2c7a70cc11e563d286608c3b1e5430e47938f2618723c8c7910c391e2e3c5861c9c4b0b5c0ac8235060536f60218dbc9c47027401680489be3196c6f8466b8cae19aa0c6c6430319362e02f8d8a9b1b017c6c6421f80be087a6adc0ab1ab50e76030839c80f3016c03c439f80c20e7a1d1c0610745083602f820c840b017c102420780be081a104c05f0411351602f8d448417017c105407580b601d2039c05b00e501de02d807682570174095412980ba04a2097c05d025d35a61948d689c43029c3434e1f8066358270ec2511bc51b3636681f89c3714e40114e19816e03fa36ec09704b11b3e36e86ce9c2f007c1b541738a2205ca6eac51102e91c6634d86f48df313e427d86c58856132233cc5d70cf11a263a586f88d031bec38c400d801a1a04362416b812e01646ea850702d61a22167c0b1059d3856052804883db00c40f64ddd9bba07ea6a3c05f1a8d382e0198d50896b12d46a4468f8086382a041c68f010537561e38dd49c2702b4708c3df012101360f8804c880317e42004e0f80ae3762380c6a30e0137b66f6816c9bfb0c7c6fe46e18dc2020a6dec2331b7938360568e0c8f3b1c04389c79d0e25383602f823f01210e8603083a09c170a940e2426984d20242375c0830dd603d2253c4a706a50e9603083a49c1309040484e0782b2015405a8e05855a3762701c5c316d9380627f84de9bff1c7c200469d8d3a020a349c693010537f62c9838a9bf71a240414df99b7e07023c6c7a30f1a18726fbc50508091b8637081c28def020c182868f0d2b1de437b467f81061a540b6467d801a020c33e867e8dab1d2c36a4df5811e105a6f9c47102011bfe3cb86fe8e131bec384468b8d16020a0fbc2d703ed37c621084cf097137be02b81f68de31e8c3784ded8d361ad2340c74b0d0137ae12081cc8e831e8c3a046918d22020a6bec73b0eae1eda394c7a30e511b363668d7d04b137a60e482be8cd718dc26a866a9bcf00b404e804a9bcb09ec17f82dc8293027c0a44de387c202426f0c3ed09f1377e017804e9b9702746e54ddd810619f43674d8180623602244c50f0911376e0bf855503891b063cb86c09bb3010404186eb01f5375e36d82609bab026c04146ef8f5e1bba6e9c0ab0a2a05e26dccdb904b9352630e86611a921e2a6e8c66b0f5b19846a487ac9b9f34fc3ac4dc58c3a37143ac4dcd8f3a1b3a370c6e10d81371e0218dc69b97016c01680728d1b1a3404147038f2e1c0a6e4c6c50e961c1a6e3c17f0381370e18f846106c9355e0178d608d0f00c46ab425f84be020a033c06704b21a1c36ec79d0db936de03083db012136d637580828d2f1a5c041469b8f2e1a6a375c69b0dc31e5c34646978d1e35dc079425f8d22097c341c6830dc1052602d81491b690b3e0208297020e0b3c07986eb0f361a5a352c7790d491a8e3ce86a28d67020c351867d8f3a1a2a0b5c67d0d6205aa34ecdc30d211a566db86b0825b017409641698d3a1de436140d582d20354359879d0d2937163d7878a8373017c0dc4d6780c2359a6e1c1bf1b831a0c36247718f461dc26dfc6c501061a0c34841b9849208220d9c1b3002606e26dec17f037d36ee12c8db981061b6c6dbc79b0d1136d601a80729b6709343c2c181039d1a1634287849b63133428d4daf802a00840d84d5580663552098c05d026136b62ee8674831b12a432a418b831606343154dab87f614226d4c1650a1501ae03583c29b4f045c09e46e38f461b8a6d2c63b06be118a6d1c313011e13ea6d0c6450ca9367e0c280229b3b18e433546e58cae19aa0c3c661030e1b92697c5c706be34ba6cdc40f0c153666355872b8f321caa6cbc63f0ce91e3e062862a8e7f1ebc39f4743897218743a187990f1d365623187270e671ebc3994d939b1e18aa6c8c7990dc9363e00e801f0a79363612482049b17091c1034d89872e0eea20cc6570cce17f43d687af0efd104e20980890831361e3178493083a10ea6c2c011003e0d4a10fc183043e08126c1c47d08f203226c0c1ef009d122e194848a9aff01841f1832907491af635e8d7d8f361b6a6bdc08902e535e63828d778ef21a726bac36b1ae715842b5862a9ae302340114d6f8b6a35b631685491ad719843ae81878f321e920c2c185030e18aa6b4c3e306d1359e1f283a49acb0fb40484d63817a10d2201c3c708053586051804a8e8f1e6c3a34d5f816e03826aec63f0ca9356e2898d5987be105a0f6c0a503da01326abc1ef0099122e03083e30739121624586210909353e03083231a9d3556053804c9aa7144c1ef84f89aa3029c0254d4f87720f6c1ce4d4d87ba0da26a5c65b070a16c425b86610e7e35263d7879e9a8f092c1044d45831208123adc7a30eb5350e10c86d78cc21b5c3c387a69a83196c1c284ba9a7f1ebc3d64d3d884e10a40114d3b8312091c0ea4d39892e0fd469bc35f06f5) (q (ReplayFast.packedGroup 6 0x3cfe2558eb88cd334fc3344f3580c2017c71e805b0036003c79a4f3d8f263cee397843a9e731cbc3c94f378b8219a279ac35707813cce3af86e69e63316409b8bf8988308541088c40987330e41098cde9e5f018402d840b077d3cb6030805d09ce131a795c49f1e53107c21e4d0380c201747924cef883a125421e4c9183ea0e146818c91055a33ba793c6e90e613c9621284c89e47157c3154f218f4a1a142fe46f38eea1bca78fc7a51e3b1d7c2a04f1b8eea165a71fc7ad0cd130c6030805f1cb5308e32e8e3e9313308c4c48c5d027230c2611cc23195d3c6620b83be9e2f134425c4cbd997a334409b8c449e2b018402e86c4985704ec09a8c2a9e27018402d83be9e231a143d24f0f883e3a92786cea308753c2e2eb860a98a31d6c3ab86110a85308e628813b1845262609a81371801260e1238189039d25de4c48983067625da784c60d0c2e118a71fc5b303ea38fa783c18f032218aa782c18103ca073a3cec3cf063e0d943ce838a9e07144427d4f0187a60c7c2aa83649dff02d43754efd9d8e0e9277dc50109bd3be617481289def18d43344ef581520242779c3eb06dd3bc600f85351a7a0382777c5b51da93a6e2158e9a9ddb0eac1d48c02813f02ac04f8c088adf11bc19686730ade0daa775c57903a93ba63aa87a69dcf017c1248090816302c405a8bf48dd701043754ee5807e008a29ac5351bdf193c31545f18112021c33885f08d9f08ac12c86cf1bdd07e6115817d042207e2771c08f01123b860e7801300913b7e2fc82609dbb02fc0814edb88de3b661f4836e9d830f8c7604db582a236d407c427385d20924187426f84e6021c1374ed783ea17146834c8b854e322a76ac5230a853b4e20e849108793b462ac8ecf8eca1d62766c5230ef13b2620e8ec89d971d543db4ec9892219ac21e872b0f653b1e21584c481cf02e409440e381ce00440714ec5884a1132761c62d0f493b06194836a9d7f113475ec6210ca90d6e3ae877286a30d4400a835a9d771e9434286029d73190c32a4eb7884a113a75ac7290eb6150430b843a9d6710942284eb18ca21232757c65105813ab6211844e9d5709f41504ea9872e1322753c3490aa13a9621e8ea38e5e1e9a750c52d0b453a7e1cb84c29d3b1ab43d34e9b824a131209fc7310d5e04fa74cc24906253a5e06d84509d2b14c429780229d270fbc2844e91884a130a134c6210985099613282689d173a2c28d4e8f8bc2177c0488e8b0822146a746c5e101213a2e0b780909d130cd41dd42df8f3e09e437782de9d0f0f7c20880909d0b0f9c2f744bb883e12ea741c0430e0e1c0c6e0868d00060702740c05b013e02420d8c01103611e463b58790860f0b5c18343a187420e9419183c29cff010423087871af203ea181c22f060539f629985a280eb08bc3488689060500b601680749cf702fc07f4e7989da39de21584c29ceb02fc0944e73818a09fc0944e71814a00cc026454f8a9e0d52737c129025a031c261469d80aa010c11c81590d39386e29d8e1a8aeb15bc2ba862a9cdb0ab47124e6b865a0cac3154ddd80ae08d416b8ddc9cd30f741b54e678bbe19ca732c3eb06d5398e1f48370830f061c14c4e618bca19ca0a5c14b02e1397e00780489cbb003c0254e5b8bae169a72cc1d70091395e1528dbc9cab02a40b84e538962047a728c2d702b2046a709c2431c25068e2f985f10a6616a2013c027034517662ec80909c9f11540804e4d816e040a725c031009d39262a9836a9c8f040400f8368834708540d14e45864a0d5a721c0ff1c8300440254e3f9c620b6a71bc3ed1c6d35961288d649c770fa471d4e3d8a5a16a271dc47d06dd38e637686c29c6f19c47144e3584f20b6a719c47d06d138c6377879e9c5f0c8423783689c5b00841aa4185830a06d2715c46101f537fe37e8dfe9c5309442f94e2788aa13d2703c2a3061d37e66fc830e9bfb19c427e4dfb830a06da6fcc2510ce537de32486729bcb0fac0484ddb84a20242366c0570d99374639d87929b931cfc25b46d180ae08443684dc380620122368c17d0d990c9619383250c551aee32484e90ce5068e0be829703f2068c35d86d09b3b1eb433340958f4e019e3aa8508805308b40ec80950052085c03347af8d8236f2162c1010ca20afa15ec2bd0c460b123d5cdc906c51b3611586cc80cf014c03347a9808637e2370c0430dc11e8e32b8dd08f4300bc02541f780ae07da3cdc3cb1bed1e6602c8dfc8f2f08e4703478b808a376a3c3c3d11b851df632e8de48ef7195c6ce45998cb216622cbc6590b2d165632c8594896f196c25b45458c5a15122a3c62d0a8d046e02a811a837f010c0df41f980ae07e208ec0550239047e02a811e86c701141b1438980b20e221b0c04506c10d960228364838b010c0e241c1808607020e1c043038503ee02080fa81eb010407a40f7808203da07cc04101f103ce02080f2870f01641c342998c620a6221fc62f087d110e3178442888318bc220443d8c5e10f20fdc05703f50e2e02c838a8ccf195c33342db8cba0b6a25dc65b097512e632d84b885bf197416f42dd8cba0b7221dc62f087519a632b86688a9318b42a445418c5a15022a1c62d0a851da63cc87688e6f1e6439b470d8f321c32364c7990d911d763cc875c8eaf1e8c3d046bb8f2e1aea37ec79b1bf51ba637e86e88db3) (ReplayFast.packedGroup 6 0x3adc1918e78a12b0cd40658450a127109401f803b08a1424614286450c55423e14282eca11b0fd455b508b8b7a1d5a844cf3b1ec1421e19e8f631e773cec3b05085833e067449b4b2b867e0cf4595508381a210f2840c49d067a10ea83fc41f1e19352614a8d48a0fb1e546c8875d20f70a6430c8542a0f3033c41850779f422fea82dd05b0ec1250e0ce8942a0eb135433350738c4219da838c2770c7a1de2837c5290b924032786c62f1e193f963178fe50f4d1f9606887e4a0db0b344034fe58e5e3f92835c40b0a3541a631f86729ef30cbc7bc5067822a1312832c5af067e149432c9060a0c70cfc7da50618f2a1d747da471d8dd20a621dac7a70e3a0ed282fcf33053141763b087630dd21cbc14c861b0881416e3978442a0b30cc429e500fa01e0e7a82bc1151d8d403e1ed900ea0ab10cc09384c4a0a70c243258676a0a33a8c221504f867e3e5229ac2850a69413626a8f42a097348c68f83731a31412632c85250b5e411e6b585429ee3196429285af1ee141163028672a087192431550418c8215f2815c087011240aa81fc3db0a2d12de26b84b6a07b0e941ed83c2a07705947745001a002241274bc34b1d2d1dce3b9875d1ec1039600f801501c940e62168022a06b0c2481a47458e8a1edc333503784ca182a241c643090540d6325867aa0671104818c72f0ec140be1f3824b205540b6323857ca057083401083a4825702fc09550298a4616d478f502787f63ba2812c48f1d71408e3c085fca04318d42e38666a03f2e6c2e38b94a03b25c41638a5696cf17142e48b66977b17142e48bbca03717142e48b968fe7034c06887f2a033358c3155017885e18aa80ac0b70585404e21780fd1d61404606980d10fc5403e1f3860a9733170c5cc500d86be155a79cc2791e71402e19e8d869fa73f4c5b55009891e1952766c63b1d99401e0d785509def171c77b5005869a0f0a6dac0411b69400e42b835f10bd40060b2885c9fff195c75d4ffd893a124455c4ffb8312091c1064ff9810e083400e81289fef18fc33b42df8cba0b7a2b7c4730add153e01f854e9bbb05646ee4fa58c6a3e921a0c31d068130e66208c389dbf026c76f4efb87963bea73fc15f1cfd0c1e11a83069feb029c3d04f7b82b63dea7b1c5af1ec507de11a81f68f3702643cd4799879e1e623c5c2370f151e1e0228786870f0f1c1c34f518b5a3d42775c24f1dd50136052804c9f7b158c7de421f8492087a6a2c2471a893fce2c1836a9fe304942634fef87da3fb612580909c5f0fa47174feb87f214227f4c6570f493f9e14282be9fcb03446774fe3895a19527f0c19b1fbf16f476a4fdd85523f5a7edc5b50a813f6631482c29faf05ec0ed81be9eef05fc7bb4fd58c9210ac27784829c0713bc7634b7f9c063f542db85b516fd3f567018bc50b762e12701c5ad0b6216bc5c04b699fa6380c5b44fd38b8e17145b24975867e0cf44ba4fd18b6a15247e7cf4d0bfd12fe06384be9f9b05a407c4fcb82f608e40df402d813a00b26afc02f1abd234646888d5067e234a7e4c425098914de31583250a6e008a7e3c3211a990e1e18e83a9070d3f162b38e649b1706246c54fc384720a943704fc1814601427dfc3e5098213e22f6c539072a168a2f5c5eb011e17b2768c5231dde171c7684fbd8c3e18940f4818b0482073a7ddc03300953ee60528f8e9f6f01440278089002a0da27dac5bb0a8107062aa81c09f67107c21d4fa182f63e82774cee90a193ec628784b109e93ebe260812a843f0b8410f4fad82a2025c3754fab886a18aa695c33d092634aa7d4c41d1ba13e9e31284509f4b171c2ab4fa382fe1ea26e3c2331b8d3e860ec8f8c9e133c242ab40f58e0a1c0c6bb868d000203d27cfc5250b5e150a61ac7130d7d309e29185408c1f183c65981391869183e09d8135184d118e30d860f08c53e761cb85a29dff055c77f4f9b833e16f42a44f49852e151233ec5bd1e9103be20e8da481d703bc075867c9f3316d47a14f9781a2110a7cac41d08753e4e0e2816901f5019e37280670f6d1d0e31e87429ba318ec6e88da49f2310746d285090e661d3a7c7c1f100a10c0e0a983029f1b08b43d44f8b841a0bc41034f8986360dd41b04f8782f6070611d81c08dff00cc0274341878e0ea41c383410dfe1c527c2c089010e19c42fa4f8386460e727c0c4ef062d3dfe3258674897f12fc0984f7d831607327bdc4b3023d02d60ab80b501f53de6198862a9eef08cc0e24e79807a0d521c7c38f1cf13dd61a7803b0aa105160a280e69ee70f9c2cd8331073d3dc63d287750b293dbe1d083be91bf045416e482b9056237c3f580d11249237e06680d3111120ae41588df019e287a7b6c101002e02427b5c1cf003202423a1c65b04f6045c3a14f698bba191c3394f6788463d96328862a9ebb16ec7ae4f63867a3d8629285409ebf10ac2618ec109193d7619d85409eb716d424e8f59867a3ad221cc6170872151a7abc7810c053d561cb83c09ea716fc03283b78f4a1c6c1db4f518b8614a42ca4f4f807201e27a6c75d0f053d2e3ab8613087936b63238dac984718bc13d82ff184533e667c82a919413d260cd85489e8f0fdc2fe4c1b8a4618b46a44c1780c2017426343ab8756306c1d48c1687570eac1d68ca099ef326c1548cf69e8b0fe404a4f439dd2142a7a0c4af0ca9))) (q (q (ReplayFast.packedGroup 6 0x1d9a8ddc09b079636ea73bc4ef1ced3c6e3168f1aa077197481d440181361002708c0a71c2146e602f8247012146de1e7831f06c1064610482050322168a8dac0bf1f5d38ae0af8e2aa367175c2d251b18e521c2a8d7c3d702f61eaa6f8c1171be146b613c82dca0cf419c09e4cf3854e33ca646c2a7054a32328d5c0d3088546a621584ef0919469e313861f0585469632e82790ef1468e767855aa343092c8cfcf071f1500360bd800d1f953b4631a8ed09dbf08c476f430782b20c1a2cac5af0b2940be2cf902e9ec316bc7b04aa58cae2a92559c6571565467605b81009de3008477840eb808203aa25ac65b09693e663168f988d2f010434b407582a601d207ac04101e9466e1528fca8f5715543d581c09dff015477f508b8c5a422a628c62d18a14666396875f0cf9465e01e8d8501c1465631f867304a23fda1a9c03d06a53a360558de28bbf177c7464d99883e033c21e8d991b4d464e273851aa32313443bd518f8b4a35142be518d80b601841e0518b80ba01842645189a282405a37cc05d00c21be460b51878c42188c06451858c4e187c160518383920c4a2bbc5770c5546062668518a2ff0c4c160517d839e0af2216c651085945ee26a80949b630fbc6d8421983ea08628bcc4e31d8d2ace32e865915652a9632d865d154945de1a3842708a1336e2ea85a4987730e467f8c3b042e336a8b5c06122d545d620e8b3ca2e745047b2517187be13ea5c5c12317153d962158f64a2df08fc12285a4a2db08fc10241b1803a06c28b5c323004545a60478204a2cf09241065165865e0e728b1c101058545862e085a4a2bf08444d8515d849a073a859d0b30991456e12885f4a2b30fa41b542c5858a0af28abca4d09a2293a8a9c4330246454c8aad0bd0991454e26184c5073e048c6b8515195ee3ecc56e514f8c9e44fe8a0862a92a744fc4a9514d8586452e061862aa293021c18950518c5e414280bc651202d451e2d485db040945161408283004545061439140a287021c04485f4a2830a24011513f85fe255a89ec24f039d44ee1fa850ca273194421782890c5544de21084d71b4944d631482be85bf18c416f513387ee34da879d0f31142135c44a4b2f9ffa2cba898c8a7099e227a897ca6f05fe2922896d0a5128944ae3229126817702ec05e862aa25302240bc512785120afa7a5c62f1e9544961668864a24305fc6ee4b8b8866131259dcb3b22421284249889e96772e2c448849b1675448e89291230942124c42b512595b22adc24d8854a247214424a8ab8a2432d1c24a8876a23f10c41cf43a18b8a10621c6c3bf07420e346b3478d88361e3288ec33d2139446e20f90caa2332ae452280f110a1445e190836c8b2b14942ca4ba1883e10745d0498b883a262a88ac6570cb22e72574c41f083a2ba2806c5c32019408e3ad90229fa30cf47e850cba1961e7a889c6371afa199a888c08909f9443e6e28eeea21b0cfc19e8b229d1f3a3c339510b8b864122884c40d080e02426a0c6591a81441e1a184509afb35f423251058c3612e2881c0e9057942e626690b8a20306940d58022a1ff171482450f189e619ca824c5bd0c5a1d5c3cf90490f021dbc2ff821121e11dce3b990f0a1fb026c2fc82311b71250e0cf8942a1f70cfc19e8b2ca1d30cfc8744dc99b921d62334c6690efd43a619e8b2489b7020c3a484da977f3fdc87484f4977b2ef45df8bc2a1630cfc24890b0a1f3439433e50f78e221d82756c4a91d59250e4a189a09dd30fe477449e193c216b42d985af13c543d626884d5174143ce26884d51125427e268909ea1e314942cb509d8cb24272877c33d20fd43b61258d969e371e942928f1a9e8318fc7a050eb85962082874cd9707da3fda792c021086904960928f24a1cf1c2c1c050e58ec21c441c050e38e7e1d62870c62d2091437e8188548a18f0cfc8444b2fa18e2cbc24c8868a193432459f849510d9437604484faa1b70e0c7a850d98b82133483450d78186040a86ac7890a11434e12b8962a1a3095c2ff442d885a18aa867c3831d1143363bf85fca1971cfc25c50c98926128444a50c7892e128c44150c589aa40823c4c7550f11430e1fc83f5158943063b2877e977f170c5df50bf84ae25a27a5c5090ea21ca47a550bd87ca0e7a85dc4cd0a1142e62e086729e57034479550b7802600841a94def8a5637ba5dac65917693c5e20f8f169d3713bc74d500580de401275dc3fb04ae3aea85ac257043142ce1f284fa9e33016c0308085011a3c62858c41d1e1942be08082bca15b0f941f39068a15714a42e18596904f209c4118499141d209e2518497104d42a60848464a14f022427a45018a0234942838cd28a03140c2808cce99a3334469185051a4d0a2e145828d0045429685282c9059a254a852c833058e1fd281ed03d0781428e1e080a1082d428652782c910b535063cf873f1a81120e24185b10b6616b44e8509f89aa2ba2697c3f71a5d12de21084b6976b195c32d8bb4a0ff196c83f4d9189aa142229bc023051614da5e2c19f1ad92e1626a8da893cb0d7c7d2448389062e142df89e4939f0c8c1d144838b6e16e44e744238846120a4f0cbc50b7216d44f04bc5978a16f44f246ab8d561abc6c886610c2a0a6284ecd6b1ec1426e486816510c9120e2548482a133023c18a5097833a24fa73cc425089a) (ReplayFast.packedGroup 6 0x300c776837307fd3fce71481d703d63fcc5fd8c0f23363e841308c010aa617dc71b469d80b20dcc6018e7117fe38a49168bf701320f2402281550d221bf46e0869d01123eea714c229045608b41188bfd17f6303c0c481eb23c51a769168bf70a0a055402c8373180639c45ff803301320f2402286db009e36040eb81eb1fe62fe45fd8c0f02f6466c1168f8d04c23004041855306be17dc71487490cc6137a0ecc1d902f608b41e48045013602241f683e7181a301c02c869d17ee055428286fd0e3e48e41b98fbb180548e61e483ff1f763bb234ec05907920114916869d0e0e1c0c6e0868d037e057c0ad82a317e639ec5fa4d4587aa35146064ee19eda303c051824f0ad207ac7704f6da46a3db45ff523785aa0c5a91ac1f11f813db60518f6d1aa201247f98c089edb028c7dd8c031eda00c45fc923317f607ac028523383b231ec2aa87071b823e1a917cfb917fd3db622a8f6d24662fca7b6c4611eda30347dc83df17fe48bc6045233814604040088d51009230247f981f117fd1a7618f83cf236e0d8c34e8c0f0aaa2fec0f58fc08d3b11549198f6d0d3a2fca7b6c45508be11846058c0d1c3e144427a8eb3095d1a76051810123aa04147b6801117ea0a8c12282510496093c6a8804917fe30045fe8bfb1812075c04d817f0d3948ce22a83ed181a11845f9810100223582918c22f180148be7f98fc0a45b0dcc70f8c0284bb08440ec825c9f47015c7d1522b80ae01645fe8c0707b63b9a8dac1d91c2336045fc4dff8dbe3b7a0d1c3df014e3b9c12886711aca018430281a29a8b0f3c1e48c071812018470845cf845a1ea47d0817f17f2087c5fe45b18b9a0e9c2c8839e8a9f05440a78bf517e613048da8405817e0ed6179813086330c7c603831b180600240028319046217e404d83c9008a1a4c04186911bfe1c9437d86a50daa0e9c20284ff076a17342e785530aaa198c5fd85b1181a47947df84b117ea153c08f8bf905aa07e45fe8d451306083c0eb90fc8b6317e43cd8e1f17ed0ed618f831b17962f342d883b49fe708c42fc81d7013607ac0f78bfb17f215547c386c10dbe0982791c10501fe11c40088c0b06ee38066a88c08990f076c5fc4c7b8aaa0c6c1eb8364982b115423e8ff3181a105c1ec866502c23802608c2e105f236322b2c5651e452a8632c8aa088e7294417f8a7688d711cc235862a937f268c4d382ff137d084e109821504223052109cc110426321a469c7f311212336240862a9003200463d88d301a2233263dc0cd019e2662400c80d0fba034c4004aa18cb6197455043ad9dda31d21d4c3a918f60eb460443a9875e0ea460352298792141c1bb8404a0f313ac7334cf780660122646c6eb01ea00241b048e5991a33da470c7ed124e034447047f38fe641e447246f98fea25a40b288c289f313e437c8090a44f03140945225928a42144b552238b762702910c2c910a1487e1ab8323077d3dc6009802106ad35062d88d409e63107c067843c86930d248c64cab82020b0237cc08d0df131663168f70989b3cc46264c2d985a32ac09c8c58a43b023468184ad095213d262ac139185d183e3078c54a437022c1875219810a397290bc0851cbd4856030805f0b511e1e22583568e031e1c3808f7a9f4f0d247d38ea6a427007c218921182521322907c90b121a3bdc4834e3d80be018471e5007869e401a906c531034e3a9a905c48f1ab937de2778df6903b207441b80d30fbd48266e28540a40f148c78f47438a461d0a84ec5af213944c62798e66a1e743cc89888aca40b18e432b82ff1c7d480e29985a49efb15f47be82b10c5548062378d689efb09347be432f865e12f41d251ff8176008a7b3c2c3229a3d9c08051fd81ce13228fdc18b23f538b60098e2ca3f7093415881cca3f300d403c51f7869211328c4d189004547d62f190689f6b0fb41f28e7c9afb41a47098d968dcb18dc6be86e49b93107c292833f1f6a0e146e451f3807a11326cacf95083a365266dc26b039e14cc66d44198b8e18d420c45d58baa39f2746c05f04963a3260fc13b026a307a8f8c239038544d63109134a3df2c5c53c82ff14a547b62f585ef07da19da658c24b0419317e1ee836e98b7145c0558518986718bc3ab4c25984a04e409a8c32984b309409d8cb098ab31546024c4f989e2fea629cc53026e317a62acc61026e3152627cc4f026e316a3d5cc0317f630141eb817b06360dd43d551eb8176037a8f4cf070409479e1748e6ea3cb0f947c151e38ad2073a8f0cf071b1931fe0a98c7ea3bf1adc0b651dd8b7216d44e251db8252308600891da8d9f015c02a8c2082fb05f410886ce8da32ffc5fc86d117f9476e00f83549bdb05446f680f29b77015c11582111b754766115826099e70aa46794cd1814e0142280c50119a1475e0c48247039909c6052824104e1475605f810082f3028c0bc51d387c60ca41b851d19d060d8c8e7c00500161ea28e6c4d511ff215c0b288fea137426c58451cb864642f28e4c3d90ba540fe27384c489cb093c0e941b789ca40fc261403f807e06da8e3c27f0c55471631284c509920cc485e502387ca0e72768c5c520463e7a71cc3f7067617f47a68fb485a30a948cd8e3905a1373e76882a51b9d1e463c88556a3870f0c20b8391078147063b587b4a37f0e6c2614dcf9dee373c77751bd8eae)) (q (ReplayFast.packedGroup 6 0x301c030809103be07e460787ab03d6257a0fcc25517f2092c5fe822722bd05ae07a836080bb01346028c0306ea38a404d8bf7012e09547108bf9014e0f7c0ef805d237207ac5fe8227042224e202ecc05079e0164022809b17ee2fec3d58c0f034630040a98dbf2335013602e80151aa200540268bff1c52026c5fb80970652301c02c832118060cac00f8c09077a0ea41e3816b1816141c1bc83ff0faa1c8438f87130dfa0e1c0a8814f09622fcc5fa8e3b08fa040c29a813082d738a404d8bf7012e3b6c36d85670ada303c5fd85f900861bf40ee8dd680bb456402e856d17f501761f4836908fa2fcc23c845522b2154c04d8bf7182a30240fc80990ac2159c6ba8c0f04763bfc003816b17ea30040eb907700ba0b9c0628049229e04c40438f8082d745642a983e906d2115423e8bf302a2336c60080991f463bfc5fe816b17e907e660a8c09079a07e266dc2ad1f9a47c260ac3e906d211f43c781f8979b37047bb478f81362fdc5f981511fb9026604c86dc8e4b477c361471587aa30141ec83d1181e301c1948fc48df73c1c10646f5841a0e9416a8e528ddb025c36ec09b17ed174611582110db9134e0848bf6880703d46da8057000a2ff41b2855313050b4e80b836884e30fac1b8426d8026073a0ecc1eb130503e67388c0306360a8c1268d45014a026c5fb9217021205440958373180e0d8c3828d7701f21184138826d181a0f9413241bf854e05ec0ed8239037e1b0c3608d770d1a0004079410d854e2fca04dc10d180a076404d8c00821b028c0868bfb03d63fcc00a8048821b028c0868c0f1f8a096e00a804a821b028c3438bf91f82075c2018c0123361b0c37681f117fe0a941698bf304b6043460542d381461a1c5fc8fc103ae100c600919b0d821b7c0f88bff1dbe30241ee86c30e92391c02580151829043608682d281373b845fd809b1f8107667b68c0f0ba22fec7e081ef03e22fe45ff84d307c2076460445d1814617440f580488ba307ac009824d039e15b42b48c051eda303a201c40309a5096e0ae80a30e2a1a1c0258051181a2fe400a85d10dea096a2e8c1d70d823f2c0f58bfa84b708bc182866503f33f14607409b81461a1c5fc81d723361b0436f86bf1b9a07c45ff82391eda303c04d8bfd0496017c0518e8d18120764048409b9eda028c3438bf917962f3410881f904b609642d6809b1e41134e05184d3180a3db460782511cba0242269c0a31dce2ff43438bf91f8207c45ff823302f6075c0dd85d1037e1afc6e681f90df6303c2c98c070b0a3b02201c40317f607ac2b68ee288070f8c1ee83e9078a028c37d8c0f080648d45ff44038476028c3438bf902f606ec0218c0700b2303460481dd013617e470f8c031dda17440df86bf0d8e1b0438987250d1a0e1c26984028df709447e283eb003602422e8c2a301462fec1548e4317e5173604786630cca303427d84ff0a26143c5fb8c0b021605b2058c24717fa015c1208bff049e303c0208229011e026c1e685f90d261a2c37d86a30b9a17442c986630cca301c60684fd096213045fa80b10d7b0b5c08f400782ba010415680030d1a376436080070389000e00080031f2509762fc809b045209341248bfb17fa36048da8bf91b8e1af412e44bf80ae05fc7d08f8d17f2075c6e1447b845209041218bfb180205fc15680b5838a05a405a42b18bee17e420b8c08831303048a540f7849a007406280f70c56405c32681d481ef02bc00f801d01d2017422a824d0c3e15c40e781d503ae0a8c0c48bfd056203dc34f86831cca404c6b28e371f0a024c2fb8cdb23b22ffa158cbf3021a04246058bf70e2a028c6f2848c83130ac4126818905d208342ce8f65202e04c21c4c6710b3e0c7626484fc82d70fa4773816b014a2ffa0b5c2e9097e0fa4773816b180e35a4260902b08f604c42d0878e82d7478c17484bf07d23b9c0498249008201641e386930d0205ac6058e2f08de300c7768369063a0e240108ef98b2208320b5c04105d2017c085816b02663be47fc82730022007c299914ea3c7010476091591db6301c00f8c0b1df2042c099816a9fbb115411d91e31c423f745fc51e38d8635dc15480f8990f075c0538dc3190d41de0188c869fe715b4771836a9dcb02940484e2780ae08d434646d18b221b42706c22d04662ffc7068bfc9be70f84338850f09f51e6e1928ee48e2b14440bc412b808a0f1c02c809902560dcc1bb869d1806302c6068e7117fe38a436d868d0dfa1a2c38186c10e26389a36dc151029e2fcc5fa85f188e24752095c099063e01141e380591f722ffc71486db0e2a1c8c346815302aa05440a78c01181a2fcc5fa80bf025648a4202cdf3181504ae02e83c70bee17e46078d650be216441c584b1080a04aa36dc3c7063e1c0c1b18553236e115404c804500b238a436d8c0d02aa141423086fd01062fcc38f87490f3648e48ea85f70bf2021c0448bf5181e17cc259866309b91b6e1e3831f0e060d8c8db84550d821b6c0a98151029e30045f98bf500ba3b7415182b517f615540ee8dbd181e2ff43388d6505d2452236dce111c52011402c83c701321bf436d86c11fe6077c4af4e27878e016436d8d8117f241dc60291e31fe613fc37f8051180602241b98387236e12c471350779db6154c2b69076a3c736045fc83c700b21c7c36d8ff30dfe) (ReplayFast.packedGroup 6 0x1a4c340823b0d4a02bc00e8c0d078e301c2598f7b05ae2ff47c5859d0b2218ac1c5831f180a120413843c797ea0e1c1c4c4c507490e1e02185910b3e0cbe8908bfc84d709ac60683d507a2301460382b184e20ac4466426b85a630141e48c0904d60f3c603426b84d6103c20890bd1ee6175c315847f09f50b4e23e8270847701f40b380bf17ea05640408bfb0086015406180c100fe007c041823b181a0b4c1e483c7180a301c23e857523a50b4e03e80bf17ea056402a807f01022fec02181670106005c1e282bb8122029c604426b8bde17cc2cd866d0c5508ee1ea8c050aea39920b3c0170126026404883e1181101f605f8bf502b202045fd807f015e005c00e8c0f0476024c04c809118120f741ef83db180a303460385550cca12cc03e87770e2e47243cc811d8b223e2c5fe407d813230241ef8c0d07b6301c259807d0d4a1d2408e84dd026613fc0b38d7b17ed08ee60780bf17ea05640408bfb0086015403f826b05761a44041868d1b821d24381823b08aa0b4c602855506ca002c34742d388aa02fc5fa8159003e11f423a8c0d1816199477d8e69181108ee05f8bf500aa01fc0ac808117f6010c15d86910e96370400f82d3181a08ec2aa836d180908ee332808117f601fc00e91c90b223e2c5fe8f77054608ea169c08117f6010c05f8bf500aa01fc0ac82bb0d22370400f8e63180a15541528fc31fae46d40f6cbf903da2ffa15dc0c1017e0f641eb83d3181a30146038d8323a509ae135864d0c9e041211dc0bf17ea02045fd80c100fe00747c58bfd054a08ea135c553181e02fc5fa815905fa02045fd804300aa030c060807f015e007c008801d0c5614cc2958f8b17fa0bb40bf82d704d607dc0fd820f0b26301c15a80831f461a940eb811f036a12c45fc8d670336303433d8665155d0ad606080bf003e0f641e683d7181a30246028d831a9909ae02a807f015e1b4c6e686a50d16047c1eb83d3096230146bf8c068477056417e804300aa07cc16b8f7705da290436186c10d2a1a342e58306810302fc5fa80550186030403f808105460aec15a862b1802056411d8c05008a03e40e5832f0a66303c1358ffb07ae2ff416986910d123892169c0110126012212ac0a7012108ee05f8bf501020ad460081590182030c15d862b01fa0a8c02a807f003e15cc13891d306e2303c60383c507ba0fa46048c0d099619ec04c84b30cca1f6c37b42378ae615ec315422b8716079e16a8ef88103030c060801d03aa041432685630c5501fe0408c0f00fe15a403f822901f300740f581ce810308c45ff807f0452007404081e9039902061188bff047a30040408c0500fe08a400e82b517e603dc2a981cb03f203e460440f783ce073a040c08100fe03dc60382370456303a11bc01f003a3bac2bc859b051208ea115c22900fe0074115856d03a908ae07b8c0707c6020411b8bfd0b42007c14482d281ef020403f838304560a2412a8c01056a03dc607823117fe3ef42d140f797e6007c2bc8271085e03dc06442558512020403f801f047a08d46078bfd0af2167411dd01704e108ae1c1808100fe08a400e81d51dd639f2040c07f0456303c11b8bfd1ff608f4040422b80fe08a4057801d04560f841f583ed07ce30246028c0d180e08ec0ea82a30d3a09545f984611c5635e48db4255803a01fc114823b03aa030c15d82b51802468412a426b851202fc15a82e0847715a403f422b80fe08a400b801d012208ec1068bfd04562ffc2b485ef04d6073a11dc0170452024403f801f00220074145823b065e07542f781cf0bea09ac184923117fd0cbe2b885768477007c00b801105160b5403f8229015e00740618433018e10bc5f983a517ea301c11d85530af2301417087011bfa3032170c2f11b160bb211dc1d50bea0c247c5908e846719c41c4843309f901fe5fd822d17fe005c1148ee517f608e4600822900fe0c4c1198bfd047202061708c0080ff08ec60783e7180e0fb4606832f181208cc5fe82391802020403f8229015e007433185e5041a0b541748bf509663dec354874d09ba141436e432f8476303c1f08e0c865319bc2ce862a864319cc30f85a285630f9c2cd8efc816b08ec23085550169095611a8bfc83f302b47c741d9848a378a0a9c09b17ee04ac60383e500c2054c5ff80a51c12181c5fd8555181d054e2a9815303b2077c5fc41d98d0e021c78281a383ba2fea0a9c09b17ee1b6c7088e290bee154c04d8bf70256301c1e48099008a054c0d18bfd03f2303c2aa81d917f507e604383e50b3e450c197866d233d054e1f2806107920264022809102a62fec2aa8c0f049636ec5fe4153a372093c5fe8c0f00ae084487e405d809a301404d8bf707be029c02e8c0b0db6143c20b8e210c122fe45ff81df01362fdc3048bff012e1814607823107ae38845fc85f7014e01140a98bfb23722ff40d1c057042236e20a9c60917fe181460782311c422fe405381f880bb029c1ef804d180a38845fc805d17fe07c4738921718060244704831b06ea09145fd8c0f190e46ba02ece2117f2029c1ef804d180a026c5fb80971c5201746aa81d703d62fec0fc8c0f03461814600841702a6466c27f872483f3026c5fb817b012e070436186c10d6e1b7c2e8826117fa0ac477384ff1802054c0b6405d9c422fe405383df009a3014601837500ba)))) (q (q (ReplayFast.packedGroup 6 0x301403e8bf300aa055c057807f1bb2117c6058461181a010434586a31ca20b5c09980751baa2fda058c157048e02c45fe8c090b9a0c1a061c07d05522fca05fc0bf00fa2fcc060856d0185043603e8bf3002e0432061c01f01860daa086ce13015a300470482ad17f5030e05f82a300fa2fcc00e808f03aa03061548bfa817f07dc0088e01003e0da403e8bf3017e30342378c0b013601340858bf6817f026400f836b0aa60da4217845500fa2fcc03f80af02be0f2c6ec805500062fd45fd80c5046d027e0b48f76810701f408640818d4e1a24736407d80fe02bc00f80bf0182030c5fa805500fa020c0408c0f048a0944125824f17fe30045fe8bfb0dda0b5c021815b013e30141698c0d0562301c7bd83d10d65027e03e8081181e09145ff824f17f607741288c0104962ff472b807d0102303c1278bfb008602fc5fa82511802092c5fe82d702fe09145ff86ed0106023c02a807f015e007c35f86c11b9a1a8c34681fb023e0f3c2c8809e82b7020460780c301821592040c07d01022ffc121823f048230045fe8bfb02b61afc0be8553054a3dda0bec15b0d7e01f40408bff04822fec1218c01047e2ff40be8c05054a1e2a0bec07d011e385a0adc0bf17ea01f40408bff0486300411f8bfd05ae09045fd817f0106023c03f80af003e373435181fb023e16442c9809f89620e946034081817e2fd403e808117f60934600824717fa0b5c06082ed010e004472c86ed02fa2fe40f18956810301f404380111cb21bb40408c0d07b2027a08cc6ed0aaa3e84708409f8106010c05f8bf500aa01fc34687030d22370404f8c050aaa0704370800b05460d9422a8104813f01f404780c30182007c6ba4081803e02041e683d71812079c602408180861bb4041807d017e2fd402a80c3018201fc00f86911b8202046008083017e2fd402a807d011e007c7198c050aaa3f0a040c08f04922ff40bf81c101023012041c0bf04762fd2040c47d1ae60dc203ec0bf17ea007c0fb826b180a01f40ad8e33181901f600b81f70122020c5fb809f0232303c77a8bff079a0ae4049807d180202045fd80bf17ea015415585ce8107046460782b50105079e23e8d4c810702fc5fa814f0556079c6038119181e0ae400b81f70122024c0408bfb0086015403f80af003e007404186910d4a1d2c1388fa30ba62ff42c886f4855709ac60281f7003e3922138c0bf17ea053c0fb826b180a007c3318e4901022fec02180bf17ea015403f801703ee024404980830d4a09ac60281e7180e0ae403e8c0101860304057801f0dc23e8c1518bfd062e0b5408f84b1074a168431584810ad60dc2135c1e7180e046460782b9002e07dc048809300fa30040408bfb008602fc5fa8055018601fc057801f0aaa0f5c04d8bf7029e020c34883870dc23a0c3d486a50e9630341c482a3001616441b285d309ae198c91b811e83cf046460782b9002e07dc048809301022fec02180bf17ea015403f80af003a0f4c135866304e230142aa809b17ee053c0418691070e3e8c352874b181a2ff47bd81e70ba509c60fb801f06d209ac3318119181e0f4c00b81f70122024c0408bfb008602fc5fa8055018201fc22a8d83181a056c25980830e921382135c119181e0f4c00b81f70122024c03e8c0101022fec02180bf17ea0154060807f015e09ac602827101fa360c18b8c0d05aa056c3598f7a84e309ac6028119181e0f4c1c182b9002e07dc048809300fa30040408bfb017e2fd4061807f015e007c1b88553065e0c74606426b8232303c0408bfb0aaa0f1a08cc2b9002e07dc048809300fa30040408bfb008602fc5fa80550186030403f801f055e0f8c2c883eb180e1044155826b0c56167418a8bfd054603f40bf8dbd0d7e1b046e687130d1a07ec08c8270855701f41558c0088230304061807d18020f8c1f58c07055e154c2ba83c718090fae2cd82ab0c550f8e15781f700fa300406180c10aca456a1e3c2b9002e07dc048809300fa30040408bfb017e2fd403f80af079e0cbc606823b070f015437091d105463c8a197c04300aa056c370808305461a9418b82d51ef50abe15c801703ee0244049807d180202045fd8043017e2fd402a80c3018201fc057801f003a198c33786710c5630340ad82af180e0f4425980830d221a4c35287491b821a047bd84e105aa1154138820d17fa381c6de42718b2214cc1c58271063e301215cc01703ee02045fd91b51dca2ffa157c59b07110aae33782b9062908ee0a786dc8457022402541f78112390208ec3c5015e00741f583ed07ce30146068c0709663dec18f822a80fb02045fd8043017e2fd402a807f015e00740ac807d02ce08ec35281f7078a0fac1f683e70d2630146068c070d0212cc7bd831f05ae04741c541f780fa030c0608565002e024411d86a500fa059c05f8bf502b202045fd80c3018202bc00f801d04d60f1c0fb8c07070e3e2c6b38bfd09621af20fbc01f00fa0f1c1698c0502ce02fc5fa805500fe05640408bfb008603040618017012209ac34986810d221b5411d86950d4a02bc00e8bcb063e0cbc7c585f517fa198c336817f05ae0c1c0fb862b1bba047c15782ab0a4216cc25a432f808616441c584b107c618ac2ce832e87c719b423f84fc878f01f40b380bf17ea015403f815901022fec021801f0182030c00b809104d6) (q (ReplayFast.packedGroup 6 0x2a45fd82a901f2300405f8c0500fa2fcc22f8c0b08aa000c606807f015e02d40618c0f0102027c269869681f301f45f9845501522fec020807f055a02d40618c0f01021a3436080f71f96384207bc01103ae013a061c0b501522fec05f8c0500fa2fcc020807f0aaa030c34686e10d82046a061c0bf180a02a45fd85550b82000c606800b17ea007c00b805700b21f4c5fe8c0707ca13041d280912222168481640b581522fec0018c0d00162fd405f8c05003e023c05a805700b22ff4603824b09820e9460784fd0b42155481687d2816b02d45ff808701522fec03e8bf3008201fc008868d0d82030c607824b17fa39646de40c3817e301403f8555236a070a05ac0a917f602fc602807d17e6010403f8245047e303c5fe855500ae36fc7bb40a980063034054824717fa093c607805700fe09045ff86ed00fa2fcc020824d18020574349868101621bf435886910d12023c057809b17ee04640ae845509ea13f427f866302da03c418240b180162fd405f8c05096213043cc8c068153002c5fa80c7003e004400b801d03d607340e78563229d027e1f686711e05020e00b8093013202441ef8c088007020c04f82a3003a000c5fd824d03d6073204fc00317f6020c126807d17e6057c05f8c0508c2002c5fa80c7018a01fc057801d1c561a84384809f1bb2015c02c800517fa301c1b282e90aa63fec0ea85a1056e18aa04fc01d0dda03e40548bfe8107000c5fd801d1802020c04f86ed17fe090407c80a98aa603da04fcc01017e3014057807d17e6020c71586a10e121a6c0018bfb02be11840058bf5018a010403f801d1bb2389c0028bfd06ca091c2a9808103aa303c1608eaf0c9619943ec4003818602c45ff80bf180a02a46078555013e01f45f9815f08c201fc05780f90006376204fc0bf180a01f45f980af047e090c5fe8c01055a027c71540a981622ffc03e8bf302be02fc602846100162fd403f80af048a059c0408dd9016a0a8c1568bf7180202a4187812102e102060058bf5003e007402b805917fa020460340b581622ffc122816700fa2fcc0af80bf180a118403f80af023102c603e8bf302be02fc602846100fe02bc376809b17ee02d460780b10233042437540b1803a015c02c8bfd180e02c42cf8cb0816b1bb403e8bf302be02fc602846100fe15548da80748163002c5fa80bf180a01f45f980af05aa0ba460082ad1c561c64181408187ce167c1068127074901d674191cf06c9002e05f8c0500fa2fcc020807f00aa055c0588bfb02a62ffc08c86ed0aa601d4606846107aa1a4c384836500160c6c3d48c0303ae1bfa03ac15317fe020405f8c051a8a02d46078075180219c400b815317fe0204376811d012201f45f9815700aa0454020807f015e007c008868b0d46056c151831705aa0a2c08f80c9096210bc888415b82a62ffc376816880eb054c5ff80b117f601f45f982ad00e9054e05a8c0f002e09140b38ee5023b02d4607807d17e6055c02a80bf180a010403f83c507ce0fb41f08693180e30346048709063e118434e8360823301f45f980b117f60aa45ff8081017e30146a28bff00ea300437680b5181e02c45fd807d17e6055c02a8115017e3014020807f015e005c3488dd91b821154230845f181a302c1f68d651c6e3e146f9823318122ff40a98f7680eb020437680b5181e02c45fd807d17e6055c02a80bf180a010403f8017003a046434586910f2e056c03a86a30e261a2422a846117fa0b54606811d041a02442c8859f180e0c7c1c584b12222198c1824119817e301400b83c507920aea040c6ed016a303c0588bfb00fa04548c38bf302ae02fc60280af003e023c128824b18022ff415682d70102056c08f83d5079e0f242588c0d180e30241d285e709fa37842178488816b02c45fd807d17e6055c02a80bf180a0f5c05a811917fd02d60e2808f017e30140588bfb0aaa01f45f98157015e08fc1218bfd180205fc23d82d7055a02d422a845f0f1605ec6068c0b0d7e02643518c091f62047a0e2c0bf180a02c45fd855500fa2fcc0e282a901f1071603e8bf301622fec154817b817e30141eb807d17e6055c03f805500821a446e080b117f61554370811b838a46d40bd81ec81f302fc602807d17e602bc00b80930132024460483df07b6303473f8c068163007405880f90dda2ffc12080f681f3046c03e8bf301f2091c126824117fa30045ff82a702b503e605880f883830f7c0bec50f09e9046e05f8c05002e0f141eb83c9181e302412782548163045405f8c0500fa005c00e80b1049a046c0f581cd05460a240648433085e05a41e283d707aa02446078c0d0ce244420b4c07d17e6055c02a807f015e1a5c08486dc8237154c05f8c0500fa2fcc0578017003a024c04c86ed012230245ff83df07b607a46f58c0d180e0a8c73f40b180fa04548c3801d01621bb408d40b180fa04548c3801d0162046e5ff81e91bd60a2416040b180fa2fcc2a98c010ad2303c0418041017e30141eb815700fe015434886890dfa1ac40578dd908aa02c422f8c0b08c230343a5801d02b62ff403a82d5040a3fec10785911f6a174c05f8c0507ae01f45f9815700aa010403f866304be17e427d850f181101d605f8c0500fa2fcc02a8157015e01fc6ec845f1816118460680410d161a8c03a811b17ee04cc6ea415b817e) (ReplayFast.packedGroup 6 0x33c06888e2816b24a40668a22816315b476040af899e2eb2056cbaf21ea2eda054c01f0739027e31086290581026e1af855c813316d429185fd1e9a1502041c5ad215502062e185fc80ff008c29d820300fb0e5c2d4407b80e6021c0508d89040d01361dd83c100830284039400b8cb618bc88d40099066219417f883e800b17ac2f983e70b51000e0c581ce8003026c5fb808317e601040a8800b1812026400181d703e207ac0f78bff17f62fe40848e2905523f5c36186c11b8235dc35b86df01e602bc130800107e61a42001c04d181e000c6028fc5002a013a001c09b17ee020c5f981090016302404d8bf70256301c0418bf3000600142308c0d001201545fa8faf09820ed2004c09b17ee020c5f9800b1812026402e8bff1c520f240a880410d1a1c0c00487f700fe068a004c00b00f63022002c09b17ee020c5f9800b1812026402e8bff1c520f240a880f5000a32347d68db506e600241518c0306ca33dc2a9808703a60302002c05d17fe38a40418bf3001630241e4809b17ee054404c800502d601ee1b986ff1805013602e8bff009a30140058c0901022fec8da807c809b002c60483cd00ba2ffc714809901362fdc0418bf302a20104084804d181a141405786b90d621a0c37e8edf00ae00040ee8bfd1bda2fec15191d680bb0294028400ba45e002c607808317e6026c5fb80a70212017460683d91c422fe40a880410dda38a404f807b03d62fec1548fd7037e1b04600922b0d1901ee0058c0f01062fcc04d8bf7014e042402480151a9a3fcc03d409f9c521bb40058c0f01062fcc04d8bf70212017460683d902a230146a88461002600cc07a8c0318f60c6c5fd836503d6154c20182a303a1020e04f845501063024710800b17f2303c0548c0b08ea3ee46688e0b180a2ffc0f58c0324662fea054c0831812002c607809f014e02a460683d9015a38845fc845501362fdc089850301620f740fc8bff03be02bc35c86b10d061d1c2e884df17fa19947738c008163026c5fb809f010630240548c0d0a06044c0058c0f07b211546028d510066300c7c483750e0a1cf425240af8dda05b2054c09b17ee017423880a8815b026c5fb8155181a1b6c02e80a98226302a041c09f01362fdc0418155181a11f4602812b0a9e301a041c083245d027e0018100810702a4714809b010630145fb809907de000c080847508fa302c606851d02260f2c3dd87b90cfd020e04d8bf70256301c0018083180600cc8b583c9008a026404f83771816360437f810117f2075c23b846d1b763c1c5fe409f81362fdc0958c070106300c191803300c20f2402280a91c520264001809f000a0c6437e8c0f0e3e0f9c1ff83a7020203fc7b99173073902a604d8bf70006141428384051819027e04d8bf70256301c0018083180600cc19183c9008a38a404f87031c9e0d8204fc09900061ad4391868d02da0ffc3eb8113074e04042538c0a81070f240228e290132000c1b9831b020211541b087030f8a1a32040c1eb01362fdc0958c0707923ee402886ff009e01fc5ff80870112300c00980150e0e1c0c11885f906e6073c3a587230802154c2d8407d980a02045fd8d810aaa2fe403e8f86810307ac76f86df0e0601fe1e480510dfe013c0438c0300260dcc18d81cf0aa60d8a03ec6c11bfd01ee3c78bfa80eb14b42a8400b8016029c5ff860507c201d403e809100be2ff403d8bfb0ad201fa03dc1dd00fa18141f0807b1b8e154c03fcd5d0be501ee0ee822d0dda01ea03ec6ed04520944125824f18022ff45fd82a503ba36f403dc6c10dbe09641088e2117f101d630283e1082e10545ff86ed0a1e14546068bf70e2a055403e8bfb0086077403d855300ea09441258c0117fa0a943d78e2680eb17bc03a809080fb2ffc376824f0ad23dac8dc81e50bde075c368407b8dda12fc5fe805f1fd9002e1f080ad048a002a03ac4ad1e69002e77281f11cbd001e05681d88007007c03e8bf3017e30140058bf5018a031c00183c507ae0f541e783c9181e30346038c0909820e942cd862b0cda354c7df8bf70a1e302c085805c8007001c0018c0d00ea303c0408083013e01f45f9807f015e026c5fb8151023101d6008807b17fe01d40eb8e1480eb001c0018c0d017e30140548bfb0aaa020c04f807d17e601fc03a407b817e30140548bfb0aaa000c60680070106027c03e8bf300fe46d403ac0b500e9001e04f80a917f602fc602807d17e601fc058807b0186303c2aa80071802090c1248bff17fa46d412e8dc718121b1c3848f0118f6301c6a78c0280f7023c04f80a917f6000c60680bf180a01f45f980af00f602643768c0917fe0434122823f01f6303c5fe869f0aaa2f32061c09f01522fec03e8bf300fe02bc128824b18022ff40ae82ad1c1d02c604f80a917f6000c606800b17ea01f45f9807f015e130460380590162030c60782511802057470240c38162002c5fa8003181a130460384b1013e02a45fd80bf180a01f45f9807f0aaa001c3ce8c010b2609245fe40b1811e027c0018c0d00fa2fcc057807b01321bb46048bff021a091411f80fb181e2ff434c87130161027e0548bfb0006303405f8c0500fa2fcc22a845f1816027c04c86ed010630245ff808f0a1e0434122823f09ea303c5fe85551eee30d4058409f80fa2fcc04f80b582a21b7204fc07d17e6))) (q (q (ReplayFast.packedGroup 6 0x98c36280711bce36041138f070a7a137c3158011051d01c68c582f100e213020e5d2271b2604a207ac4ab09520e3c321842b23160be41788ea9072e489c094862b002214b47228f551b12088c03685a701ea105a058c62f0c622522016ceb901620bc417c847f08de00b427c80b109da138c17882f90a9e129c328842b2316072c2608263244e01c436244f9805a0ec66f386ff19a20f0a0d4c0310b6a1202018c971140e0b34431402d8aba02c417882f908fe13b4271854f094e19441d8842b005a16042b0402d805a0bc4260828700a2021c8a4917c805b0be4178858d16fe00b40f582bd00624524025403184c600c4023822703fa13e2038c2f105f210141cb914109fe01c40d482268397072c15e82c322923594313857c8abb157400a858b009d157617c82f108fe153c25386510856462c2ae91411bde13022aec2f105f211fc2a784a70ca210ac0d7857f0aba189c260455d8aa2162c37f40b18a9e10ac17c82f11d8e39d42618eb10aba02c415e456195a216d456a455d8a9e0be41788ec71cea129c3288313049a489c16144a7885613bc6fb8e03094e14d426183e71cea15bc758454f85e213ec17882f505f2063475c855d0622153c50489e711b627e417f84ab01c620840ba89ff019e059462e454f85f2063475c848f0ac2239c52488330956291452781650a9e133428587510e5246ac852833d0ad7162c528454f9d72190c1d88a4705e20be423f842b1d3e3d7c2bf854e8ac3158417c82f11d7211fc3218f5f0b0a42922b0c2f505e23ae42ae84e30ac242922b1c0d30fc51586266848f0b1a158458e85b50b162c422b0c2ff0ef61edc3aa82c92142218c6d588508abb28fc4f682c9107d154e2a988f501a21f822a9c0d3019a210a2a7ca510b5e295229ac42b09de380c32484879cea121a283c4cd20ad140e58785af163113fe74c8ffb0579138627088b30b5e22e227dc4ef0c9205a2270c5b50b5a22c226fc227041a1376043804a89a7308422844cb85f20bd480391ea89830b0c16091830005098e131826709f112261c58b048763063424485870b6e0bd450382f105f216dc2448a7d204a190c2158eb908fe15fc2c58ae50b6e0be480e80030c4e0ec406880d30fe10ec617c82f501c60ec425a81950dfe154225fcf73098512d62218f27048d12ce7938298894f10ac70192272085129623f8f5e87630cd41d88551044a0002244c5b70b760bd4587858d0903280442e82cd12d511fe2388e751d8d11ce2398b1088fb175c6fb447b8c4618a437d44798b6a4812062c0c5025d11de26b8b0888eb43dc1bd446d81563872217c2c721d5104631b9074880b0e4c90942198b660862201c5b508310f4e00e83d28803192489843ff80a61b3a00dc01b1de10fce3178f3c87db0a248a643eb8b5e431a1f1c65920910f6632b90fe87af0f3487e43d58b5e42221e9c01122a50f4632c910a879f0a444a143cb8b5e1dca1e4cb3d16a613545a443c79ad23f1c1df43c58076367a1dac0df01c600f476243a78c423f621d2c61f0c4e047a0e9c24d03a50e2e430816512110e1e87b8d3880cf135403341478992051c1df43718eae0fec3a88f21217214221b4c4f11ccd0d967ae833b21c907b61af81ec86c716dc7a2410d8b6e04321b0c1bb0ab50cbe3178ea4863f18bc787431d895a113a174c33d05d2402a18dd0d71c9a113a18cc11721950c1e1b982d6818318bc06043058b721e52181c62d0a4616ec6b58f5c85d340c42a040bf884e02fc88342d78a46155a16ac06d07190616212909303090b4e2739068857716e485a42b998b6105428b403986ae00e41df42b78a863ccc12342b5920a16d448542b1812213c42f284c7098639bc3108625206a19ec13985aa843b019436b821c8227095c08942af8bc639f2155c64b22c50a8e316862f166909c61cb91fd0866038401e80351ea909ae291902123823e92130c5a90b46092c2f9425f8cd217f212ec5c70131096659790c91666221c24d8b8881cb112c0724213807a1e1a0f3c1e70426304a123c2790531000e16082c3049a000a120c24d03a908fe31084470ca908ee74891951d0908de277842b1d3d08ce3b48fa4846316f40cf875b0dc641ea0c3c631093e0344118863101a2061a118c61b1d4908b6248904e844343ec59c833b16ed08462388104841f033406888fc840f148c31d861c8307125c267809480f716bc88e40378a5a01f403a8f55030600dc110807a83f715a427241f98c8e13ac0fbc5e90ce507b631d87330eca3c220f4c7b10de21d0488282dc837f0eac64f417f82fe06fc4c240e5807a03941ab41e780c6084c6428217191d078e42882cb14890776735836883b3004c00e80e0838b093418741c3810e05c20dfc97702fe0ce44be41a3807a39120bfc97512ed05ee470817b019e034c416417b91160334510416d807239120b5c6470ced05a66fc867682cf330461782151989057e17f8ac682b70f6c1ce408383ea020a0aac0bd2071054e2cb86f305b504ae07386c482433a746d3411f9cd60db208ec021040a082c12585ec82370e5c72d4119803a00440da41138b72171c7e78fe0821b0fe42fe410b8b5e3c6a07dca35129a26747f08a3681f3175c33a40f58bb61762079c34b08a1031e3b0871106f9030e17783128183033c75240bf803e005406f40b5816a) (ReplayFast.packedGroup 6 0x37e31f842520d23fdc7e48e910b360b9c315403f8d3a165c212803b1a06053c01f852d22ee0a2c31f862a807f053c2cb84251a0600ec2288eb705e201fc010834306460c9c1798f4f1d22132427785f10c7e424418582eb064a09fc01f85b11f7244640f3407f86aa3aa4093807e8077165c34f80cb029e197c1da844b09f2037c177803b006a1a7403a8f5505e226c442889f511f22af455f8ab500ca05940cf814081bf165c34f84f9076a12a40a7863f1a06109406f862b051a049c264869d0b421a5c176428d82ea053c32c81011c3621cc5a2838b17aa03c453083092309037e146827f01bd13e6179814e876b053c1798597084a113401e814f0a6e1a7c31f8d030d4213e42648127076a386c8e344f9884a11346818323072e0a2c27c8e788d4305d432c8873168a2d641c5849917c91a7e31f84ad0d350e2e1c58b588a6f13bc82a8e910c92340c212844d1faa00f419185368d3b1964561469b89ce3cb423686988a6f14dc760469989ce19ca34bc14f061229140a782ef244227d234ac33f156d1a4e177814e8d2306948808539075d1a3e1cc82b08b2f196c55d430b8616179c33a416b8a72408a0a7c65d14d504d67638e7b1ebd03560788bd4807300e46c440b38c8e05ac33982fd0b820b6c30c8596812f02cc04b814f026a043c06a418983120402346c52920191a2e20e832e879707d41e54689883a421a343c33d0a46402c341d0311fb51a06314845088bf117c64d46718e5a16d4338467f8b76148c83046718a463c72337c52306be3f6c7678fa48cd333cc64a82a5191102062d680808ccb117c64c464d8c5a40a2175c62b05d647a230ec5a30b52092c8f4447b849211ea304d0c10bfd18162db8f4686b73d8409dc35b0b2904e609d8c4c826f181409c813718c518160008135186d0b7e2da82cf822e0b7a09dcc2d027604d460e41df83be0b3a2fac6d90431176e57e8b07099e2bca029c05300b230a225ec4bd07ca459202bc05700a6016461f44619a7a1142216c42d2311117e22f846108ba347a22fcd2108be349a2ecc42115b50ebe31583ab886610c401141bf875606fc60c83af1951145e33a84fc88db19dc28c846d0a2d081e318819d0e3a081a0aec72d0e1e0df20accbb9175213545e3415786be183a0a8c15902ae05440ae8cae82b317640a781591901176663f8c7c8ba72ef45e045d180be3fba173c2e7244d173e291819d0a89173626884cf168d172e01791fe879f0f3c4a8819b033a26822d9c8191036205c4078d2f101516c640489a50592265a2cfc539073616aa2bdc0b50fe2034c417457980ae014c61e41418c621aac0a0456f867e416c831445b88b6117464a437b8926361c8d8837a8ac71d3c28445618b6e1e7a2a9c5231eb913b632584e70ced0ad68fb86251d4d048624b8421099e3742016c57b02423cfc01682f905e20ad453a8af712062c0c0c68add083e034c2768b010b1615e442d44ed8a4613b44b4819d048e1b9c3af8545067a2af2276c523157a0cf4220872d0ebe3f6c2c68b06856b00b417c857b02420bc415a890115f629cc0c68adb01a613b457c855312ce2aec29180d3093a0cf4221872d0ebe16347ed8afc8aa7148c0ce82470dce1d7c2a2833d157513b615a802d0af6162c2b742b585e20bd417c82b50ac23cfc016857b031a29bc08b8855019a05940ba80e30aa512e61668854856b409417882f505f200b479f857b097213b408b841f0cb618c480887e31d4a0b34461858d0b160ad2276c8f109da3ca43948751107e059428682cd14d6255c1fd858d14f912e620f84370c8605d4071856320221c9c39f86ef09723c5c266812d1896426c33b82fd235a23c40b2883e8ac73cac2b18f288af73cfc01682f905ea0bc40c689f913fa236c4ff89ed0aea20822bbc5b5183515d60b2849f1b3115ce32d865d13e11576316909c824340942bb85750aba15cc79f82f50242032c06980cd1d5a2152090c12110b616142bcc2cd12d10486318865b031a16042c2857f03521e9c090872f02ca3ca442a45778ae60bd417890250aee160453e457794d617dc0c685850afe29bc0d490ef14ed15d62b982f51d72063424785810b0a15fc0d489f5140243bc4fc45738b0a00b417a857193fa15be4b382cd10b115b61fd903a8abb0be417a855c8ac3063447e455d91b616143f182cd1185154e0968c4a8a9f018c1e04507899a134433b8ae689ff23e4066885089f314b431544ed91e227b4066883e89c7242c50380cd10c5016e02d822689bf1fcc469892b019a2892064c6270c4a03f406444c191e2243417f88e6890f121c2a9881e890f033406789ee876f316c0b8851884c738c43be407189de1924131402d85f20bc43218071005a13bc131c4a702d101c6321842b22f2138c2558486805b0bc417a82f9005a01c4131818d14de098c4788a6d14fe29d432b828f14d5098e0c6865d1d72123c1db826311fa197447d88f90fc60ce4068905084c718c432e86610f4e1abc3978755098246ac26f826310a60a3c42844df959e0ce455e44c195ba2154318903b211a2b221dbc8db13ee27fc4fc89f5051f30cc3a8862f06720fd424e90510a1a04ec1db426382ca033c6d48507027903d6317863113f101c6038858b076101c617882f505f23ae407a84ab08fe0e3c202864308560ec42c28f5f0396)) (q (ReplayFast.packedGroup 6 0x270a132c63f03fb139c7968e8e8237175c618839702360b8c25281fd04ca366c15844a58bae0e5c08d8f9d0322187c12480f8861716ec55a42e3811e022434742bb8b7a488a116cb2916ae08b45a1427389de3da4134c649094a14d2123c2690d3104f62eb84e70d3200fc33c86210c9646cc139903e821b2adc562813d048e043405982a3006e357455f8abd0b6a19843d287a70db21d7c39782b913620aec4af858515820f445618237095d0aee2da819b057643842a181f31586148403e42b991f20bd44fa807101a63b4c55c4247958a0be453582a3006e477455f86610dd20bdc12341638a4618ec887413d958a02cc535810d157e18fc273867705fa1a6c255848f054600dc2da82b9027a21ac48980c10f3e1bbc185413d89ce0b4c2e091951e5a214447c80cf19de1cb439887750d5e44248c98163027a04542638383072e165456142b9816629ac55f85b50c7e139c33b82fd05a6170417c82f710a226c415c89f50a460b8a15cc9b113ea2b0413c91f5158614940dbc1f502a5053e73784c6821b2b140a785b501660a8c01b810d099a139c3ab8751036e2c7c599920b1fd506de01b82a301660434273814f0b6a13bc3ca872b156a2af47fe904f1571043615180b314d6053c0db80370b6a41a42e087570f022ad40868abc836f06dc24784ab156e3fdc17e85b5006e1e7c377830b1e1a0cfc15c8b208617106c30d88df207d0ae601b87950e5610748278ea510ce034406784bd1415053e05982a3006e2cd45b08b27029e1d5c3a882b9099a139c2778b55168212447f542b9806e2c9c0a78b610eae1e0483485c1057204345aa42b9964e053c01b81b7091e12ac5a0886f083a3f94060830b142506de273869b057218840db44bd85ee243a0eec27d03b90b766f890e31fc102ce55b84bd016629ac55d8abd11f215d442840b3897a18fc05982dd081641e429b82fb05aa41a48ca906b0bae3a047b742d59e5e102c132860b0bae0b542ef453794d60b7425e82a3157e2aec2c682f50b0214dc6d0848f13622b044af88f910a23f848188f308a6f107c2c084f9099a2b04522874311f113e631f8168897b29ac55f8d5d091e2aec17c84bd04f226c40cf8851083e03442599082897b0bdc4fa44bb8c46189c14080f91b1a46ca245c20d1962092433a43b58b7a16bc4e3413f9e62033c09f43858a66463a16ecab701660a8c53582dd070a2b1455f91dd071700dc33086e9048f26c44fa819f048e0344428438595762b1415182dd157e0a8c1c281170b6a107c01b879f06321bbc2668ff705fa46b44fa438585f223e216ec2dd15750b3e1678f9e85bb2afc56285b5083e00dc3d2879f0ebe1cfc377835b022e0c6425d84cd070641a47fb85c105fa3c8416e83ef0c323a242a0435b85ee23e2198c75d0c2e150a194c5210b490bae8678594816702cc55a42cf8bea1d8a146d0791d0e40da0ffc24903220bac8f040b3956e02cc1518abf03fe2aec19f85bb051a0b3c2c08b64855f148c13d863d241107fe19f85bb0c7e175c15780f920d2163417e816b03e60924187832903fe1d643b086ef0e5e0b6c6d0861b091e10ea0ffc33f0b76418c61385490a4225fc0ce85a303fe2852194ca851512309c3b0872f24163eca185c2f7122905ae72d816b23650abe6d685dd0c8e14cc2ea848b05d6160c7be41ff84fa0bac31540b3956a07fc15180b3055e2cc4886909d169d0abe05982af051a2ada157c0b303fe2dfc59b8b2b083e00dc9058f0c816707fc5bf82af05462cd45af8b4b070a107c5b080370ac235046a586ef0ede045c2668f51122a02cc5ae42af95162a1c5418a85051b0cfc1c28dc921b20d6a059c0b303ea0be44e241ff83fe0bac157828c85db007479242eb8c42459425e8e60859f00dc90341ff83fe122c856839d06620b3c146c28d15690b3e31f862b0bc641046cb858523f507fe0ff82cf15690b8e0cf80d1056d0b3e167828d806e0a3455f8ab7029e0cfc905907e85bf179483442cf8a66178c2d5420388da1aea0ffc1f303fe0abc31f8d971fee3c1c2f3859d099a081431582f5005a0be413a820316462a045968b2714160b7c4874203806e0a340a782a304060b8c1678037083e0cfc175831915190bae175803706322a22175c0370c990b8e01b89131222246c48b8561083a3b32101c20312290a365a58b3116a22d34886864c83ff07cc17e81ff0c7e478417a82af051a2c8c5408b2d164e0b7c505428d8546053c1718b4b16622d4419f828c85c7053c151820305c60b3e54182cf14190b8e19f828d151a0b3c50b428d806e1e7c32686ef151238d450a4203829e2a1c1678a1283ff09240ff82050322063c19441ff85fa07cc151803703fe0bd460888f3121e246c46e8e350dde15820a7c5b70b762d8203fc343069601fa0a0c34f1eea114201dc39700fa169c2998e36806f00dc32b8ac6806f1a7431f90090c7e00dc34b80f8806f18fc2cb814f040613342738693051a0bcc4fa80370076197c55e8ab511f2430c55b80d31e9500de1798e3d0a5a050401b428d80762adc34b8d970bc6053c27c82f10d2627d4562861313622afc56088f9033e034c777903108790a2e1cb807d23ce131a101c6971fed050603e834d04060b8c1d74127875646fc011403f89ce189430f84c30b361a6201dc597084a00ec2288033007d) (ReplayFast.packedGroup 6 0xa82361c2ff1ded1a5619d86948d832b247d98acc8d7f0a0c1408551068a0d3401141838c4632c40c186748d7b2484493835f12211aee21082d08bb32ba42ec46b98cb2149490446b7884a45547e446b596e60fe45c6420fa022083c42a46b381b6035c74a46b1a10a48940cd89948d5f033c82d422f845e46ea2bdcb9516ea154c59b454f8a9e038205ac57b016a223a355c9b515ca2b840418a6e8d530fec04046a787f62df2086c273021a2372297c2f705de23c21a4cea7069214bc7d346a5a0022c02195c36d06561132183c5c3060e0202351c631234917d631185f488f716d461343d38cb22812172c01f07a501560598b6280a70154029418385ca11ea021c65b03050036021800c8217196408546a18b7638e2168c63120e1076e0ed82d08d1b16d476845278c761a3219bc3370a4e150234fc03520790f96252839f01ce0f922fac6290bea40fa1acc03d06b11a7619e833b10f110a6315832508920d4a213c6290852109c88082a08d3711cc2de89be8d2f0cf45324693867a0cec547468fa25e2b9a061c08b018503ce314910705020b8407991448bb3176456c44118b8a104218cc42109ae0c6233ccc4f183e315465646618cba19644ad4647867e3d4a13dc2fd1e6d06de13d81b68c37197432c8ab0897f187c25f4619868e008a2fac4e705ce19da2f8c4e702d1178619c8b808bbf0bbc188451d85c6147225fc62509ce12fc34c45dd817603822eac65d0cb229ea001c627000516c673b8f731bed16be18685e11efd166e3d684108b33195c32c8bc88b2f041c794452f8a5e14c417045958c3e189c312919d0005160e4c1913d0b49158632e8a9c881f0d3c74a4409881e1024048454f9b1e02ea29bc7eb10fe019440a45358cba3c3227fcd8f227106d6010801503690aee32e82ba87cb3f241f284a489d300841ce44bd8322169a259ceb323b63f22252c42523f911b6212862a88670c3404843eb823210d200dc01500350b8606e83ea80d30efc2618069075509961428fe704ca0b820b6c3bb02da0efa218d1f3089d0f161e284508817450415f43a7884a0e9a05cc0b9025d08762df821c87d7036401143d5883a03021dac4d708420afc16182fd01d21b921d3d0931bf50aee32c8aaa856f0fb48b140d3883a034c259843c851b02e407041e985fe4644268811703d1098e2de8bc484370f2426884d7167d057e08b82628237086c8ee8b60821f29140af8a6a81f33c1c10540b38c7e043c059811b051a0c246d680f90572063414283090c7e2efc21290911b1e32aa103c62d1e3d046e059810f0c7e081c14682b7084a046c0c282dd1b4209f42548eab0b0203640808002856f02cc087828d05762afc103811b056e0b764fa895f05ab0b3442842b79b420bdc254858114d62ae455d8ac112be2af44d882dd11f10a3610381e383c6257a103c58d021d046e059810f05f22afc2c0820705ea1634535828d023627d4560895f09fe2b0c291819d0b5e0ada103c58105f20bd42c6818d14d600dc55c8abb13ea2b044af84ff084209e4103428d93ea2b044af8ab509fe148c0ce85bb056d092627a816882d718fc2eb906905aa175c61880f902d6092414642d589d60b521c5c79b054107fe07c867303fe05aa1b4d1ed0ce9043e6ae848f021e02cc01b84a9095a2afc56288f91572214455e862d0b6a05947a184cd099e41a47fb8abb084a037c7e4823b05ce1592134c4ef04d105de0438176861715a42af8f6685c702240b841f7859a0b2c4f441638c9213cc0fb410f85e6043a092c3970249043e17b863f016600dc55f862d057629ac3e38ac510a227d455e85b504f20be44d8819f059a35740c6895f1572161456085231dde058c15b875908361084087876f1576020c2478ee915862ad474b8ea9072e048c70d861c847708ec83442bb81660ae62568d5c827b11b4834410d84e61f92059c63f157e0434059813d13ea16344af819d21c22b0c07c8309058e2912158c58d12bd0abe3b88766821b2adc1518abf158a0abc55e810d11f221440b280cf093e16d401b80c10f4e3e6420d841f0d5a13348338aba855f2b1405982f310a22afc2da82a3006e3a8c47c80cf19de3cfc55c427381a6033c41142038c7e13a4255820284db0cfc4334265a3aa0b0210dc5bd0b6a27220e5c4e71d3d04f617780b2821b0bcc059cab704ca04340598273157e29ac132810d01660a8c09e81cb0b1a2af413685811572124420e82af1586257c56085250c760f5419a82b1136207d40cd8fe10eb21d8c3b786d90b32086c1c1854e856300dc17a82b91e7227d2157c41d006e16bc1da891916ca260417a8a0504f2034c103426d854602cc0868265157e04f40e58abd04da2c848328b4484db124420e8ab507d62b0a0e5c63f06d2139c8ca8f69039640fc11684310866102c83584f90202163474083c3074e09b41ab41cb825210cc0e5422d89ce40fc88f84c6827b2afc5358265021a02cc151813d023616042c682af15720c2c1518037045a124417a8ab512be23e44fa833f01a6067425a42af806e2cfc59290e916ae10742dd8c27055e1d8452e872f1b42123c8274265956e0be453582a3157e099417b83b50715099615180b3021a099455f8abd05f200dc23e84a50b02163415d822d85621e543ae872b045a3f840bf8c2685630aec01b89c12162))))) (q (q (q (ReplayFast.packedGroup 6 0x137601780e083230a7417782f705ea161419680dd09ba008429d81eb0096064c04380890be643740c880e71f920e7226ec0d901ba12cc26e87428967386c2ce805f0e090356260810f05fe47bc1af80d50542189c14082830b561d0c043817700ee04a430740d5821e0bfc8f7835f08e6148c31d89bf0196110406e80d91c9a002406a908b0ece155c2e0870500be386c2d1804b010e022486e874301ce3f24274432d85ea162c2df858505de0c4417b818d065a05d425987c50f8e1e7c69f828d0542189c14082830fe6021c03b81290dab2624907428d85ee162c17783110b0a063425987c70f8a3ae424781750c860bd420981d70196372c6af8fb9005e0384146804b017a054404385f3091a47a426683ff0dda1b5423c46ed8f8e05d42df856f0eae1d440b386ed1b52242a376c6ed0e3d12ce260868f0882033c0044367939e472c259432d9d821e2c196836704c120d61d584c4903f448c2b7c85d10aa214c2b7885e90372bd45888ae7163a1a1c58b42159a02339410a8c4290273fd428f481184421782405c5230aae3b3c2a147f18fe2406c80f415397362e5c5cf8a9b13aa14940a945939a36344c6808d1519e2164c2aa8b128dfb18a437e4805835a01d221cc7a520a23c343af8438900714e4398c11d0e611cf6130808f0e8517ce04380890be516762f58e1b0b3a022c39e47878a721e1a157c62d055d0bfe57a8a4b05fe29c23f9c58d0b0a1d0a3f8cb9f17322e72378c6571b39191e01b89a511d2297c378864714b50e6e1cd83328f5b2e948148ba2888311cc3d6868f021e47bc316833d184e1d843ae872f0882184c3ca47e58b7a16ec4d947e18a462b823eec69b0f7247ba157c62f17d20abc5c847db865e3ca48ba47d98c5a1e543ae878f1daa14944998bbb0af60a3c5c146b58c5e1ad45f547d78bd61b6c4d88ce91a0e085462347ab821e11cc8f7879d0f551f5630f878680cb195c32e8bcf11ee2a5403289ae8e0f16a438385a28fa701d48b5861c891318b4317888883d30024188817509ee43cc0f48cd31a0a07d424447c782ea18b43528bd881ab05d432b865d21362bd406a8a428f8b05d432b909b17b51ef631292151a791eee2de87b98a461e3a3dbcce7188a33d46868cbd00511ebe66a810919391eb62da85bb14d22e1c17f8a928107225c04188b28f57148c2a085530f530cf4564479d8ebe3b0a3cdc4fd0a351e6673c84a48f2f325c0848cce8e971d2c3bdc167015a326c0848cd28e9743cc3bd46d5957e2ad456088f90daa2ada13fc27f228a04743a5478f8c5a411a3c5c36b1cca3b0404784bc8f0f451c2d1477d8b9a20ca3bdc5ed1a4917e600f874087af2c3c1fb8ad0855b00241888175025e26243f1416781da04240f38c93193a325c3de83d681db332466a85f9199d00360ba91ef08e6043c4df81e7021206843168167055a0034181902701da2dea3bbc0ad11ca295a2d5c36f22d216aa3bac6490bca43c23b9c5b90b6a20544d589d313ae27742ba88d48e331c6438e474d9032235c4d689d513be15d44ed474b8c4e1cc48a247498cb6197454f47478cb619745514743840a00123a0c39b2421167e2cf8e37024d1cfe90a842c8e7b14e43828d710be51cc61ca85a882a707d42e481528e5718b43178b928e4b42cc26247238cba2aba2dfc5bf0b7216dc2da89cc8b7f1c8c4f185bf17011c8e2dd85bd13a11c8638e88188e3f41445c741e990061f744028813102207a440d471d8b7216f445947198b7216f44988bb9155a2e4c2ba8bb28bc317845c9471786760cf44e546ed97720cf45c745d38dda2daa1e5cbb90ba62a9c4ef83cb17811c5678c8e1a8de3298c3788a5a8b2b22cc19e888e875b3e0c13043a987520eb4639452b8a561652389c0f103cd0fe643a886707f221b22f6c5ed11560fdc43e45ab9ad216aa384cd691de63a82378c3f914b90f461e888728db71bc436d45ed87ea0fec440432386a20d5c19185ed0a7216a412582ef040911e643a887110ee171c23c45ab9de616aa23cc84110de20d443a847910ed001600285a48d2f1a5c533470784960812382c5a50b4e018470d4703807a0d5a2e6c5cd05520a9464c45cd991633d21e4c01f002a038210dc21b079217345ad413b82763e7a378cb690de10f461e888748e030fec37340af87be1462056c0af01591bf631383328def3b64779906887a321c440483d110dd06de37b889f036e20e417f88448def107484380828deb0fdc1b246c7819e1bca0dbc5ad1132203c41c88450a52170c0db40838d8e2054457808310950abe54c81f513a5020e15780828de70cf482d8f628de32d9c5b740ad974e2f0c26b80ac815f43d405780ac8ddb2dbc59c8a63151a308c4e446eb86be1e42373d0d50c0501ee316807a8dcb197419746e3968a2cdc5b68ec916b11b8619e90df20151b4e1fb86d2842700f4109801f01c10cc62da862f03360c1419880c08dbf18bc3d2875f067a150430b8f0c8dbb416c23d46db9fa62db234cc3f70d311b5e1fb833906f51b56067856f8a4615ba369c339019e0e048d884428d330ce41af837a845b192c36884e70d32053c1f3839f045a007c09446d1861213b2367c64b0d310bae3ad877105d63d82363c8b30a4e22ba35bc4250d6e0c8c2644149850a10148a04073829201cc206851e8d8b093c33a46818d02) (q (ReplayFast.packedGroup 6 0x39a052c1ef014903b60838105193903561518478814b009417a82ef021e161418882f7014a17ac36d8ce91362372c0f88c47042e343a052c02505ea162c08d82ef021e001405286550c42188c319844d05420a8c6ab8519099a1e8c56340a5800a3cfc2c582ef004a043c2c2831105ea0bdc2568dcb020a0294150862705021d0c0e18e73131223e2052cdcb054626c40ec802f1aae012c23c8087014a081461c81e70212331a012c1ef00490206722808106a1009600282f505ee162c01280d5054218a41408283063a0d446e580331aa245ac1df40e78c3a1d0c1dc8391072e031a06ac005004a162c17b8157012f0f243814083810622c2032cf61184e22d2013c58b05ea0bbc0ab817706a100960028f3f0b161614177831105ea0bdc0eb8025156617ac4f0809705421a0431486230506065c32a80f9055e040c6e581eb03e201940518d610a2a05cc09482e3002a0f0c262836f0712164c06a85e115a20ce401340659b960a841418103091e1a040cb85eb062203b4053850f00ca2414587802701ce06dc45840e7819e31240848c5c80cb0a84340819704ea18a418880e71ce60192013c5eb0fe2009c64e810718e1019662f85eb04a626242628db700ca164a076c103032e0c441e1851b099a3b6c0948989121624140a8898907fe082c0b382150b65039e4f08ab30dbe054a04bc025000a3cfc17782f505ee06446e58ff51aae057c0d14027901a210c4488ed7111900960028f3f0b161614177831105ea0bdc14881d70b22039c15086810c5209d431186270502065c32a8743091e021c8b781711ce6372c0258989004a009c28784c51216241403280971999019619e820b1256248c26b8920804f065c188808702e2262411483c30a36019426681e9004e092c0768097120a082e19e820a812f31bc65d80971a15009e4c4802711a230e46358cff1972025c663402798de339462180271a01082e493892b0d7a09aa0f4c72b126a24c4494892f0a463ea2073c0051e7e162c2c282ef06220bd417b8191032e039c7fa81a39aae00bc28d80e1009602f48fe911081cf068c7fa8d57005e357c6e580cb0b16075c28f83c3091e194c03281f101ce17740a885210b420ffc2b785bf0f2e059c1eb8221040d068e01785f30095068638e85b51029065e23991ef0d1e1a6c17f852305d106462568ebe82ef200c381415f8786146c1e490bc82af112c6ab881281d70cec3d440d586761a4c19e8697123a2de40af8b70818f070c3cd408186ae187c398401f86be0df2002c1ef000900361aa8c2122d614e439e4005801a3c6400282a10c4e1afc06380050542003478c80f30b0a17ac311862905de0bd407c8ab305060a0418882f713c2007c1578655091e372c0f881eb04a6035419a80331c3e489c8b58989077e1e543ab83ef0e1a1e041c089191236020448b40d587860f040538db6803f402400f40c7800a0a840068f1905ea0bdc13f80779b9600cc02391c2800b001400682f505ee162c1e4870300a5001603b8585001a0bbc17a82f70692037406c80051b963fd40258053077e022486e83430892039c1c440059c9a05d41888005018e1f143e38dcb1fea012c0f88053077e437419a844b072e039c28087b710b6035410d88e514b90356188877709361eb2063c10f05fe11cc8f7869b0012126c1af8053066a02e60638c2680ef0a7400682f505ee06342c5864300af068c029cdcb1fea0f0a00fc10f08e61a3c34d86de800b34ec38a8705049e0012006c2f505ee0bbc0eb858b0b0a01dc00682a10c52188c14180f9003e16fc559831108261eac274879f1a7e04a40ba83111b961b5200fc5eb08260c442288ead1e9e445c1b3817502064844094805709ee0ab40a88fb90ef6130408782ff02ae47ba006c58500ee0bd42c582ef019603540068441003e174c37189b1157e1b6c1f1401f85ee0bbc2c2858b01960034220835101aa007a006c0d50b0a01dc2f5858b05de0c4417a82f702ea393400680530db61ebc1e84053801a0bdc17a80dd00f20354726817501b2161403b85eb0b16104c177831103ae03ac3cc8ebd017213dc22681510a020cd4716916b0796082c02981f102ce07a442440eb801a0bdc17a80dd00f2035472681750b0a01dc2f5841305de0c440eb844701d600841f280b909ee0e8c0a880530ca607c407c874a81d7111c17b800d05ea037403c80d51c9a05d406c829d0b0a01dc2f5858b08260bbc18881d70416194c3159059094a015c09481f109ee05443a5400d85de01dc55982f50b1616fc2c2847323de18b43ca875d184e0cd475f82f50b1616fc177810f0b0a11cc8f7807715660bdc31687950eba037406a82ff06be26fc84587670c76148c2ad81bb066e155c11e87dd0342065c38583030012126c03c8e4d053a075c223865301f218ac1d28579009607c4006837f0126079c53483cd01d5035614e80770b0a162c17b818d1d720a341e481d90a7a11aa03bc2f50b1616fc2c2841305de0c4417b832d01aa064415086290c4e0a041418743010e023c0bb8077025201944c48725075a114426e84e98c5a1ad439544dd8f3e34fc907419185ee0cb40c884e909ba0bdc17a858b05462adc32382ef062202dc257825903d61732274c58b03220d4417782f705ea161419680d5003f104c18884dd003e0db425782592095) (ReplayFast.packedGroup 6 0x47605b917e815301940028eab04fa06ac32281e5057e087c189808f04a21c1405485a68107163404140bd89ae1bc2041c065001a037400280d90436386c002827d05ea009432282b6804b071c0e48742801b001417a82af1d5606940d5802504520032032c2f50b1a019203cc1a503950196032864900f2162c0c6808300f201942c5818d017a09a4550817d0166120c08e8eaa817b019427d80bc823b06543ec811c817b019403c817d0b1606345508d5d091e056c0594079817a019425380bd00ca06346ae848f0eea01e407cc1ef1d5502f603281b90c923574247877503b60f241b58e19235201e61e480cb02fa01940aa80b30b7e19241ce80f9023a00bc070804b017a021c8f485a70b8201e207cc61101f1076e032807102e60194324817d037205546ae848f016616fc0f782a10c52189c30e832d0b4a170403c811c82ab19240d6852d100a055413841b9831a01920becf3f00c9056e5bf815b16fe04743cf87a50dbe1dbc3af86ab0af5056e316811d920a2b7c580828f15a10316110802280f31b7c57283b90dbe1f82032c07900ca047413e864b045a03147a0813987ca3de425240c580f2047413e80c4823b019403c811d1aba18fc2f884af07ca129414e8f78823b019403c858b1aba18fc2f884af1d66476c35b406580f2019413e858b03d609b2062ceab035a0312032c0651e82047403280dd0c7e0924025411d80ca3d04032863f049207bc7dd868080cb01e42c582b90c7e019413e826d038e079408182a080cb18fc2c582b900f20194041c02f0a9d01960f782f50b1602cc03c858d023a020c15c869d16fe01943b087111aba18fc1b4812d091e0d44150827502d213346f38381071207a41fb87e6823b01e431f82f5037216346ae836902fa0414096848f0b1602cc15c83511bce07bc0f581f1054209d40b484cd053607a2081c3c9049503160f2826c80f3047414e815b023a01e42fa8f4080f3056c7a081ef023a0a0413e862304820bd419b80c50976056c14181030c4e09d431482910c3a0a342d2806100ea179c2f2832500f23574059848f06d205a40be84cd1c6e3b940f4829b055a04e433c81db13110ab63f587ed0fce148c37a41e98e8e07a4408838885370eb41e582ad06760fdc291838919f223ba0adc11d05060a04314815b0bf2340c14d829d0d0200cc0114249811209220adc11d053a047414086270c4618a417a8337053618742d286810bca3e0a08ec15b023a0d540ec83c91aba18fc25784bf1e5a172a1aac11d02b60a840d281ab1aba18fc25784bf1e5a0eba08ec15b06aa036406e863f02390d562c5815b084a17e41508eb303560d520adc38f02b6192c8ce834983d60b0a156c6f515a62b2c3438ac882b707bc0ad417d8a1e05a20adc39b071e0f246b182f5019647e40ec815b0692393431f862b0a420cdc6ae84af091e02cc1ac816909d605f4811881f03e20f2c0df83cd055a295a1e6c6f507590f2e4d98acb0e26291a1dcc6df0d422b221d6cadf15a21b4c48240f98cb619743098749152203e454b439b871e03641cd81eb05550e6e1c780dd01b2357431f8447095a18ac70d921b177d0e3e0f782a0871708440b44389984a314c000424183aa090436243698a2205a21b3d0450a3506e66a381b90ce90d4e187836886930d4c4024337840a363404785e70a2e19ea196d1e1205e19d2192c0150026179c2f28205073a16a2174c5ed07f10b862a5862a855f09f40d68eab100a14b4214864b007a162471e82f7232e064c11583ac855b03c457942a3864a3eaa146c6290c4618742fa91e502d1055601e852d1c7a42dc6c281550fa509c632482a10c5201c430e87751f05068e06e80d9034509b632582ab04a7363c15b412b9eca4164095424b8a7a406211ec1ab034a09f4328873f05860afc29c80fd01864402114c355184245ac3c3422187560e6a100c339067a247a0f3c2f703cd064e75580d901ba386c13e82f705de10942fc82e1038e064c10083130589085e18982168343386c398802282cf037406c81a082b7175c0ad81670c16187c8b691b282b7059c0ad87d48437030c90a821782024612109c1e522c5079e13e81e71d55082e325830d1bd107fe0d283ab0e8244020f3cd5f0585072e3158451064e14f20d1c1a30a7a008c3158449231906de21384610c56363c1c541a386863de402641a18c96065e70d862b1ece071c69e411d9a06047201dc27d04e20e5c15081a50e0e189430f8ea91d3e39d401d91848323148c2ac414f89da139c367830d1d0a053a01dd1e1007505de5dc85b913b905ce32d865d14e5059e2eb81fe82bf139c01f81cb051641ca0abc1a10e41054e0a985b90b7a2c3a0a9c9bd0b6a26e208ece1b08d904461c7839704c103e619f903320c503b624a83d481cf112c04b40d58cae1b7a020c035008100162c68004814b00cc90f408190d209b443740738b7a16d44ef40278e321dcc3a640258d0211440d281ab0f790016177831105ea00142c28025021e02942c580270bd61b6c0398c71010234a408883d081033cfc25680ed01a901ce17a82f705de0a7c01e808102ae0d443818073023a1f5a040c4ad0425009e2c582f505de009c07386550c42188c227808081cf009c79f858b05ea0bbc256835101ce020615081ab0101039e17a82f705de18a431186270502))) (q (q (ReplayFast.packedGroup 6 0x16a092c01d050e071c8b14123884a04941cb8e971d523a7c0918e1b1f3a19b430e41279716049a0dac08f072212f41c883e1077506ae1ca8356832f065c60d40538b7a014a0c7c65b031d0696291812080ff109403f8d88804f18b43ab8c510ae6067c0134039872e00e20d1c6570cb6263a09dc5c10275068632b8722832f0a4c3c740738c9601cc3398f7f09d610ca0c9c55d240e2c4a0c7c5230d7506263af8fe8830719743dc417d8a462792040c69d010100ce0198eb282ef029c20a40618a4601820b3c18f0305056e327830a829f18b49044069810a01a2090c65b0241049e60b812680cf18dc033413f8266121a07ccf65085603e208ecb1903ea26f2057c0af0a3d046e1a78347088a192c8a082e081bb037458e410f86be241a081c41d0d4503e6159848c81e7189435984508007189400140c7884a031c23640e7a24e42ba070cffb22ce0afa06ecb1715ae2b1c8998af4819319744ae40c7a44e1c92060c2ff021e0d7c8f740b79f6646ac4a640a989322e1204bc52d0311020e0da83ea80f3143c884830d0ced01de2d380738bce17940484063893a1b7a030c63d037a468c7f040578b6e16d4568403d807a2484210892280a7066c3c7404d883e262a01ec41f083a24b201ac33f0cfd009e32d865d135100162c28004804b0a840c9862a800b0bdc1778004801b01cc0bb4005800a014c0268057004a190c0f280c6800b162c0268053000a09f402b809705ea009432180c70392032c2c68f3f001a02dc01e8eb9154a009c24780e1006a0f0c8e183ef22920184031862d0f4e025403b872f0dbe3ca455d40778a0e2b6a031c6a510ba2be44828a771b322b7a030ca7515ee2b7420f86e480af0634012404d80a6001413e82f5004a163479f858b001a032475581a5035613fc78c804c80a70bd46ae80570b16039c029800c80af00942c68f3f0b16003417a805704fa3aac038812d034a06ac78c817d0099015e0f782f5004a190c2c68f3f001a01c402b84f909e6372c1a98f6f010e105a02bc2f5004a163479f800d1e320a84141828100ee0682012c2ef004900ee1fd8042804b0bdc012803b00c601e4030805680f3191413e82f50b16003406c81a322c5018e030803b0c8a1634012800d1e3202a402b4061804a00ec3228da1095a01840ad864504fa162c75581e504a6020a030c58b007616346d084ad04fa0094136814f03ca040c755403b800a357401d84af004a001427c80051aba143c27584e7001a379c7b7403b804a001431f8d5d00c200ec6ae858b01ce003417a805280c318fc90e8168807700342c580f3084e01e2012c03b004a018402bc4af1b4100ee006802500c219142c6827d1e32018c06c80dd032d009602b800d00c20bd4322858d0b16368424784ad00762a9403180c7004a1484060811b10a223e455c83d5156d030655280c10c5a054c3ce881b0a820cf447e8a6f15b20c6456d40c1954a24140a9885d0bb2030456f406381f2018202bcd5d00ae12bc02b80610b1a09f40068f1902ce01842c6800d00ae3c642c580b30dee09f417a86451d56109c0ca81e50c560b0c2908e751d5204740ba86a515f2241453b8aed1616045c1af8cb280af162c030827d0c8a0bd400682b900ae018c006806104fa057c2c582f50c8a16340ca81e5056e148408ec15302e61e3a031c00d00c209f410582b91e6a44240af8d5d091e162c32282f500c6015e02b8eaa80c700342c581a503560c8c1e1806310ba2be44828a7715be045c09f406185ea0034002863f023a18a4313861d00c242b41cb832d04fe16942f38047012106de3438856835b196c32e8846823b001431f8d5d0b1a003408e84af071e036406e84470e2a18aa095cda510890476002863f001a162c15c8057071d03f688483be807b0014328827d001a3aac0f381c70256153c1e4803d0d3d0386328811d01c10326002827d1d5603f40d281ab0e7e12cc09680c88347071c0d141938a4206543c7407980f20a82026c42d0046068482c832700990626151855082fb032421641558316090209cc4a30ad9003617b800c813f46542f740838c8a084a032c3f70d4d0036177808300ca001413e8645013e00340be80c7039202de6d0831308fe3aba04fc065000a19142c5808304fa02dc0aa8139013e06ac2a7409f81060194002864504fa02dc0aa81390b16079c0e381c9079214f431583130312027a0aac0050c8a09f475581a5035607940db82c30c5639d48e240b780ca020c0aa829f03260014322858d04fa0bd40f381c9004a0c4c16080b7042d064e00284251a0617e406c9101032505f6002827d1eca10ac75581a5035a03f427f9059242103f60028f151d5606ac328827d047a1a440e480fd06263aba006c065000a1944041827d1a06003406c80dd02fa04e2006c005001a02a20dcc35f101506de1d580c3226905f6681800503fe064a0adc1eb018f001414f81e68107055414f80c701060194002865103d6079a0aac06501f20012063c18d010502a613e8eab034a06b40d581b68107019400280830152031c081c6450b1609f40ec8102818f01940028645015209f406c81eb22c502a60418065000a09f475581a5035a06ac2c686451b42079415f9149018606dc189808f082a023c06384ae810702a414f8065000a02a4041827d0c8a079c0e4919d22fd) (ReplayFast.packedGroup 6 0x1b3c27385c10d4221e403c8069872e01a203fc0351aba12bc2da85850dee1914092848f0b1a001442f81111052225431d807f1142037e210865b032d01fe29f80b3112a0d7c31d8d5d095e123c322807f066a0cec062887d0143028406f407f884a148c29f847b04da1d641f782e90eca01fc1cb8ea90ab6051c8ea922703b504462da853f0166191431683fb06e219743098111066a04ac2669053035a031406f412b87f60a8c28485c10ea6365c39b83090255044623d80990ec217043aa90bb20d102866c48f5501423562062ceb301b6035c70d80c4815b1634431406f85f2048a01ac58d00de3cfc22a8645000a18b40568585031a08bc08885b502da00dc5638ac10a46171c01a8ab5157a27d424f82410c9a3c8420f833507de362455d416d8b6a0cf4250907f02da148c23d87590ec234fc3b2871104a62c2431a85c704ba3bdc810855907e20ff43e787cd02c208e426d4253894207d61fd838082db088c58b4111960e2b1458a8523163a18d432b833d094200d4503853f03ea037456a875115fa10ac1cb81111d3e189c2668e9302d908be55b8ae115ce2b941488adc83cb09741fd8adc815b16340378f3f000a16140c68063015a218c2da8127029e0cf4428414f8cae1932093c877106222b419e81bc81bb107c06e40ad910e2adc44782911121018e58b8b0310e222dc32b85b500c6222a037c6450b1a001409280ad03ca19542c2848f029e08bc1298357024e27ec32b80350b8e16d431680ed064e0d6423d8335067a2ad4508806f11b90d663ac876502fa27d2093c657006a16d424781270dbe2ae2093c0d10b8e195c2da848f0c5a1074076832705020cd419e8ab5157623e4037cd891eaa143c037812686af0c6450c868714610c660688ac715ea0cf4146c41d050309fc23d42538a462c7431a8253145e107450b835f067a18d432b8523086e14fc01a8a1d07e636541bd827509ae0fbc51c839702d9094e0688ac515e60cf420e8253087d08be247814f162e2c5432b85b5045e0abc50a422f81a22bbc560841d01da0cf4483843f05f21cb44dd875f1f35053e1178281051a215c41085c70c6a195c2da8523083a214419e814f03710a3643b8687113d0a0629184370a7e21d42ca88bb105e227432b8635083a1b7c1f9815704f20bc4427422f962e21c445b82238cae0aba0f2c0ad0b1a161405e40dd87e63ecc149872d0ebe151205ec00501ba07941118b090cae02f455e41e5963a2c1c5628af3067a0a0206ecb0304462c5205ec33d051902b6322858d000a075c05686550b0a12b455b8ae115ce18d43e589f90f922b9456c85b50b8e0d7c0be81b904d61dac3b4819f09b21ed43c18ef70bfa08bc2ff40ad8b0a1634316835301ba00ec0568ac5157a2b1c18c8ab8815b163401d862d015a2c2431a8af7160e2bac2da85c7017902b6002858d0076148c27b862d06aa0a440568afd15e6079450343558c5a2bfc58e85b507f6010c57a43238b1a00ec27b90f30646216c291858d000a18b41aa8357052220bc44e81e58c8a0d7c24b812104ea0a4c08f83b503ca33b21abc62d114a0c6444943558c5a229c44f88bb0cb60d5201dcb0315f62b043168aef162a16d401d4355892e16d41fd809486a718b45708ae515b22b9c18c8adc81bb16142c686450c5a14fc19f835301ba2ad42dd8ac5157a2b1c11e8ab8864721ac4368877064621d206ec3550606154c19d86570ec21c441ab8b0901ba126457a4357915a34e444f4355959e2b5456b832315950d4e3168b1716062b4c32b85bb0f4a1d5c38d8751158216ec1fa833b07660e0c74884cd0a12125c2518898867f109410f8e9f1d52189c86e91d51ab20b0403f8da2866f1cbc7cb40358c5a00d2196c63b1ec63b3c83743278c6e02f2192d1bd0a4d0c8e31683198b6a08f2189c33d03d1092e19d83870aa5088e111833d0495053e149814e85d70bac3b3430b84f21ae213fc27f0ec10b863ad87290a920a5c21f42b3883a124c843429187f60a42157c5b50dbd0ab632b856080cf0fec03342a38b6a0fec28487890bf90a7e32e837083d30d7c31d8f951b2a1cb4266876b03d219ca111cac1053e2ae203bcf55072e01b41118076853f00dc29f80b30b6a18b420e863b047a065c50c429d98a23d5a118c2310d510a6e26a826a832f148c0cb4295883a352434542918b6a18b4147c6570b8e3c82146caeb08f61d8439787590eca148c316841d092618ec0be8779087e0a5451d424b8b6a18b4124864d0f4e1e54397875d0496420421d849116850a0624e863506be13546ca42538e5a1cbc3af825284ff1cbc21f42719ad20f1c1e0426d88ea11ea132c4390c22184c79d854684a718b42a085450cbe0a4c3c9424b8c2e3f6a124c6110c2600dc3419080837b12741248c270c2606f43b042498c5a414414b843884831e3c14b832e847b195c2e3859a84634304293422d87f61354201422987f61a32110c4c909e9069613c81a4843f3a7c7ce807d21ba174210ec4250e49086e21281fe842f18b483e4213900e1fd47f0885e8417192c184826483ff1d6c11890951f3507d63ad87290876110c30b8f4883df26d47ac89b083d3170416b41e78a7e1ac20edc1bb0585072e47e89b51592434c10e41c98ab60bf423481bb220506f6397908080f3192c03c405f8a7e16d4281405b80be)) (q (ReplayFast.packedGroup 6 0xac6ae848f0b0a02cc01182b9005e00ec034809d15b227ec06886f280d3001401a802b1aba123c2c2853f0166008c15c802f041617542c68645007601a403f809d01d6170c293807905d501a61578ae080772bcc5728313162900be15c853f016616146ae848f0416163400284e1005e00ec0db885480772b8445a8689113100be316853f105e227444788b9116e213c2ca863b083a0c2a011c02b0b0a14fc0598d5d091e00d41058645000a18b401785b50baa0dc45818523028a0cd419d8acf00462bdc53a8b0515d627fc21082790b8618ec37540239aba12bc2c28b030a461bdc29f80b30416191409284251d662c14575852700461d9c8fe877121b500be002858d006a00ac10585850a7e02cc3168af3160e2c54291802f15fa02b4503402f800a163432280350056082c2c2803b0a7e02cc5798b07162a092c56a835f1aba12bc37b8125091629f403482f902ea242c271840502ca14f4630846d005e4502034ca070a7e0e9c08e89bd033e337201dcd5d0a7e02cc247862d09c200ec034886306e2225419288a880d3197432c884c80772c0c45b861b06e1008e1af863b1aba123c2128eb31d2e467406b802307260ccc26491a7028606ec1de855b07de1db4388837e805700d4322858d000a00ac32a8585091e12b4316806901be195c01d85b50eae1d9c3c08193013a0cd434a85c5017a3c8462c8635060e0fbc1c183bb1569037e58e8ac7162e2b9c3438319146101a629f84e100d102f65708ac115de280c19e80d11ec6107413f409d95c62c4c5788ac3140a0cf4068828c80772bcc5728b15158a0cb458c402b806a00ac2c686450b0a00ec1919009176a18b404e805f16122c1c57b8abd15d61e7c2e384d703d902763168bb500be1d5c3d8809d017a427c04a83fb1572104456140bd86aa2b1a04ec7570e6a2c7457985db15fa18dc21090a9209900ae015809c817319143128629056d02762c68585017a0d4a015c585086e12c42c680350c5a00ac5848b071606195c2da8757157a2bac58287670a4d00ae31680df0b6a027432b80b903261714870802b18b23c841fd834081bf18b458e8af3162a18dc26a805f1632172437840b996262bc41168ac2813b2c6c57a8ac704622c5a049d1d5043901a6316885510c2219442b88210cb2149431b8294807f2184428885b10ca215c26a83fb0c6e0e8201ac6450b1a0014316853f006a35742478585016600fc79f818d0126027403480b90b6a03e419e8adb01be2b7207cc47b0ec21c4439781f522a102e629f8b0715ca0cf457e8a071e561cb43af8c2702a60bc417c8a7d0aea242a034c069162902762c280408127063479f853f016616142c6800510aa217c42d8863067a16d40de882080d32b8457d85b521dd010632284ef046e39dc7fb85b11d8203e201fc53f006a02cc002804101720ae401f81110a7e00d403480b9007e01cc15c804101663574049833501d601e404e83c2822327e434389fa812716d42478c2700fe1d8419b8ad8807f00d405c82b9008216d429f80b30b0a35742478ae1067a00fc83f8afa807f14fc01a80b3000a161405c82b915c20cf40398093008216d40348d5d091e075c36786d109da00fc2e082fd022228b44f9841d0a6904462da833d1d6a1e042c880d11f2e29e425a872704f2067c0cc86ef05b607cc366807d0c020fdc56940b9808216d403480350a7e02cc6ae848f000a18b405c8111028a0cd419d8147159e04ac5148a330c760d7c210865b0f4a1e542bb876b0e6e118c86c82d68257148c6ae848f0c5a2bac57b863b0842196c0958903019a057c3b0879305263bba0afc42106be18ec356873b08ce369408484cd1b4e414c53a412b95d618ec17982f914ea06d413c812b0f25051e6ae848f0c8a0dc40b98309177d05162da848f184e1d8438881f515d601fe2da835f00fd04ae1af8d5d091e1c4439d8da5099a0dfc8ca83ef00d60242088c0b9006a357425780410b6a01a42c286f70c8a049429f80b3091e163431680a10826044419a833b1d660314567919d02ea0fec1b88bd702122f82088c5b5184e1d8438881f5159e44cc57540b9808216d429f8035016616146ae848f0c8a18b458180b901422bec06fc65b06e102e629f80b316060fec2da848f0c5a2b4c1b8861106c902866ae84af084a161437b8645024a16340508ea906960d0c8ea91410691010629f8035016616146ae848f0c8a163458a8af300820ae41898ae4814303140504041800a163401a853f0166161458a8af3008202e4503863b01be2bf205cc005160e281c291862d0a7e054c57e82f1015b048413c8a7c8083163401a8d5d0a7e02cc32281250b0a1bdc0348b15095e2bcc1af80ad066a0cec75980c515aa01dc6c480411ea902b62578425000a2c1c29f80b300fe16ec56a8ea902a60bc417c814502ea242c271816518c101fe24780b880d31914092853f006a02cc2c28d5d091e163403f8437095e01cc056806902220cf423d87610e5e3ecc0f4889282230cf423d875b0f0201cc04480870d9e139c2e0860501320fbc745815f0d0e21ea034c5b5067a00144168899083a41fc17088a30f021b3c27385c10c0a17f456983ef00d102b619e88b703d2227203fc645024a14fc01a80b30b0a357400280ad0b6a01fc15c80731116220c41285230c76044406f88848223) (ReplayFast.packedGroup 6 0x2b432286550b02008c08e80a905de050c0b288f10306241a0a1c6450caa123c2c083b118a21d4489d814315a502a6247862d01522c5c4838aef0cae04260b2904c8153123c0ad833b066a3b543ac87610e661d54054816d213623fc8e681090c6a05120b6c48f02be0fbc28640a991f62b5c0548aca82bf388c1e1415b8a921d84388875506fa056c1af8b170152241a0adcaf50cae35b20a2c35f08d1050e2c0818d0dee0bdc0ba83b115960d7c7258cc2823b06343228655091e1604011815f0239044e3168265055a35b205ec0bd1d55027605e8eb2801b01ac0568023013a050c089853f001a19144db8b0710b62af456e90bf09420cf42a487610ec61c4436586d906fa07841ae81bb1fa217042aa8b030afa14cc58282190d8e14ba089c27d004614fc0a981131aba02cc24784af0b1e0514572833d0a921d8439790811f66106c57e85651bed05161fd814504ae0a72089c53f02a6044c5628ae5163a04ac06a411384fa19140898037156e21444d8849f06620d6a089c12b07f6051412b90f90c060cf43c087830efe2b9c3ad86c90e1a34fc089854303c20dfc57085210c1a06ec1ae82bf04f615f20a2c9b503de0cf48734143813a01ac05680230a7e051405982ef028626444c38959067a19746b74145804601ec0a189870ffa264c4bd84a101a9050e3fa896312be25c4085c33d1eb61c2c129409d80d609f432280230a7e042c0c6858f02b641a429f80230286061404e4143a14e0142085c023015a01ac0858645028614fc006827d136e2c1c58490bf0cae18b4182878f0d9205120a1c023021609f4316853f02a604ec0a18037158a2b1c4d882570226350c1ec878f158207cc0ad83291585050e29f815305ee09f4322862d0946050c0b6890b163a059432b904d031a2bca0b6c3fb04ae180c3c087830eb61b242a1814583c214840dd8f66828714fc0a9862d137a233c09c82ef134d04ee4288863100e21941fd82571ffd042e17b862d0a7e01ec08580b305de25a43fa8971118604e44ab410b85ee01ec316807f8df225a44b9895f12e2044432b902680d702b43228023020201fc32a848f0b02042c2578143028e16f406c81450b5e1004048813b059a27e4501833d1daa43e43b083ef07ea1cbc4fb8443019e037c37f806a82772154109833d0ec21cbc7d988591cee11f46fb8383027621820a2c1470b7a03640a282cd13f2035450441458b7a215406a8864828714fc0a180b3126e1fd44a2896312da16f4068833d20ba3b520a1c101126e25cc3fa894512c616f432b8186821719142c08655004604040c6810b028a14fc059814302bf14fc059814f90ae217c12583b110a5051e8368994828b008c080848f0046036408e8143859a27ec501812784960ec44fb411d90ae2194109885f0c6e13543ac852306be34fc3998765039219aa085c58100460404085818d0a7e02cc4b2896d04960ec44b0410b8046063432285810caa123c080893712e61fd44a2895f12ca25b42de863709aa3b541af87590ec61ccc374846908c6041c14c407f804602b4316853f0352042c08e81271aba02cc247807f12c5047608080d9023a04ae251849d10a90476018810107f614fc0d481b30c5a047403f8854824f04044b986570fea25140c389628217008c080853f015a042c059818d024e00c41fd853f035206cc316811d10ae2084403804304ae21640958602824f042c0118127020104ae10d8780824f008c018853f01660fec6ae848f031a06a431689370fea25144b2804312ce10940ff87510f0217f42e09069099a36a47f588c312c23a5c027410b815a19140c680230202042c06c8127094603e2093c10b004600c429f81a9020206cc06c83fb007e0476018826f059a265412b8cd119c500fe1fd862d0a7e215c01f886509aa010c32b836310b20cfc429410b804600c429f81a90202042c088c7f50946257a085c62d0a7e25cc4af89650cae08a41fd84d5008625bc1b18967067e2582080c96913fe0b3442d40f9892e215a06fc7e3059a236a06cc2d513e9032632b80c8817b09f43228655095e02f406c823f0316458a06dc1d9017b02f48ae901522c502f68ce82c0815b008c0ca81e7013b377c755407f867a099203dc5b50b7a2502034c7fd0ff61ffc3fb824b0ff1018e322801d039e0fb202fc64500be073c01a405f803a0a1c6554023a432008a02cc2bd226a134c0804045872e3a7c26386210c4a18a48ea828b058100ee82f8eee806b44ac857403381b600ca017c4ad1b4100ae0cf81b880470014316853f0b1a191401a80231e7e16140178d5d031a02cc247802b00be00ec022833d0dbe01ec30983d316260344140404595c619641b88adc8077017c5728b15067a309c3b0872f1f2e01ec502402b8a7e02cc31684e1005600ec19e86df00f60924454403b910e223432c8370805f00d401185851e7e11542c681d70c5a00bc02f803b00c601a401b8ac70db62b0456187950eae18d41478c5902161bc471f83e30a461da43c08059046a05847d285ff008a46ea034c62d02da2b9c88a8ae103ca0a3c3ca852306e608ca031c05f160e2b942cc849f0dbe2b1201dc18d004500be0118f3f0b1a00d42c280050a7e13840c68063005621440178127067a053a017c8910522221a015c875111e01ec45c4023806a19142c680050a7e)))) (q (q (ReplayFast.packedGroup 6 0x25b44b2803f067a053a026c0230c8a003479f8655095a00942c0848f12c6257c4b6833d126e16f461387610e22007c4b2403f867a46ac805894a8073101401c4025803619140068655095a3cfc011853f0b1e00fc13e80450d9e0bd4247807b05ee0bbc0128962808b19142af8569056d00960648024807301142878038807f003432286550a7e008c2c7801b095a123c01f80310352258c4af833d0446046436782f10bc61984093403f801a191432a853f0046163c00d84ad091e01ec4b1895f007e1b3c36885e30cc21b7a01fc95f00f6035408c40258dbe23143fb80ed12f1006e322800d0caa12b42478f3f004614fc00d8581004e009401f80bb009a036419e9087015210ec0b5872d140a1d7c04e40a98176123c19e843b0e5a1c9c3af87330ae2044c04e89fb226e03aa04ec2cd0b9e217a026cf3f0a7e008c3228655095a160401380bb091e0134059833d028e466421d404d9e7e14fc01186450caa12b42c08027091e01341798571028e196c2de80b6809b02ec552804d01520cf404e8a10815314fc21d872d0ebe19f407d85cf13b10136026809d132e285450c8a0f10463f8431a84d70eb21d84399872f0b2e119204ec62d059a202443888771082148c7f0863504f23712026c33d08761cb4393875f0e6619f402685450a46205c166899e809b0f3c0ce80db226e266a01fc53f004619140068f3f0caa12b400d8581004e0434012402785ea0272012c645001a006c2c08655095a123c79f80230a7e0094026803f01660cf4843843b0e5a1d7c013816b12dd009e05480ad1fbe009a01fc00d1e7e008c322801b0b0200940268655091e068c2b8895f12da046419e8523023a10ec06e872712961ccc89b4027929e3e6c49f40258c8a1954256803e8037003400d802505ea008c018800d1e7e006c01280270c8a195424782f9004615c432d85b5016d02ee20f841d144e0b344494027801a191432a84ad0219009632286550a7e008c2c784ad091e3cfc01380bb004a2b145d0833d08761cb43af867d13790096011827d0a7e0bbc01280b303f207740418aa1055d020e2f18384804b16d455285d90a7e0cbc06582a10106009205dc02305ee0bbc1378ae515b604b447e8a6f136a045c0cd82571c9632da013c6450caa12b42478f3f004614fc05d8147006215c40d4819b0cb6043420f82f3004e046405986e1067a27ec79d8f9a804f051c1ec8257033618b401386df0f1e350c3c08ac30a4207cc8b085fe821b12e44fc40bb804614fc0d986450caa12b479f80e3028e00c40d4826f01be066c12b8c67041e27e44fd86e104e502de31686df0f4e1cbc08687da8037003401180b705ea14fc2c7807b12e2191432a84ad04fa14fc79f82f7091e258c026818301660cf421d872d0ebe15247ed81950a423aac31580bb003610d20c1c1a30dbe0cbc46280cf0fed02de006818305f2003432286550a7e008c256848f0c5a05b42b881a912c6257c32d833d1d4602da0c1c6450caa12b4247802300f615c44b1865b0dbe257a0b9c2cd10a505b606f88c282bf02cc563415ba016053e1af815c807f008c4b1400d807e00343228655005a12ba0a2c33d1eb6439a093cf0d0c2e081a01fc03f05ea0032034c1190cae1d5c3d88965218a25b201fc00d0c8a008c29f803f1aba02cc0c6848f02020bc40a285af0b0201a40a789fb024e03aa0a7c581031a14fc05982cd029d01a60c68581020214fc05980691296253c12583b1128d01a617c86f9031a160437b8175020214fc0598d5d12ca01a44b688c306be092c066896118c20394204815e80d30ec403441458c5a14fc0d480310242050c14f89ec82870b3414f883e82430dc432e8956807f003401f82f10286008c08c81010c8a160432a848f031a056c4fd81450c5a18dc07580d913fa148c1af913702421ce413a876b06c20ed20adc0230232195c08086450c5a0674166885110ae217c41f830309aa4384291827910a621846e881210836216410f80930005050e178802302022514011818d0c8a16044b28143028b024c17c80c78006031a0a1c62d12da257c4ab81a512cd047631a8637131900fe011803f023325cc089d125141100fe3229009007d03e641382cd01f2214201fc023020214fc0d48031022619140c68023006214fc0d481010c5a00fc32b89f513f60fec8bd403f859a00fc42841138c8a4024011862d031a042632b87a70eaa257c4b283fb1b2103ae42f82cd1405036e84b899e817b16d414f40ad815a066c0cf894b12920c4c4a740ad815206744cc899f0626266a054c93d127e0c4c49d409d84fa0bdc06d82a1023201ae8b18db319550036056864500d6003432a85810152027424789b710b62af456e8b0305ee16f419e8ed50d5e240a04ec0230a7e063405e86450caa123c2c089b7157a2c0c5758b090b7a3b541af87590ec21ccc388913706fa2bdc19a809c815302b4035800d004602a42c080eb006e26c43dd8ac081d7047432286550b0212bc17b82ef091e042413480eb0a92044c3b040eb876203aa089c72f0e22123c1c083f507621b02084c2ef02260cf457082ad0f7102a6035800d0c8a195424780230c5a14fc17b818d017a02a401b8851158e26c455c88f90b7a0422054c023015204761d887e4817b160413e85af017a04643c282aa815300340c6806b05ee) (q (ReplayFast.packedGroup 6 0x940208073009a3cfc15c8587014215fc04b803105ba02541af805f00d71b5c04e405f809a0ec2020c0251e7e017c039804d023201ec32285870afe00c416e80950b72028402083ef07ee01ac04e40418b8e18d412f85fd05fa1e0c0738769008102864b289fb059a215a035d005009d017e0128f3f009a0094039806b00bd02764b0817313ed01ae2bf82b905f60a14035820a80bf01cc0268025023201ec79f802f0b0e195c2bf8093012e00c42dc8c330f62017c04a90211b620a3a02fc1c300be0bf477b809581d625b2039c04d00b30034240404d8b16009479f8059009a003400d858d0b0a2bb456f809500aa2c441798025001a280420e86450caa123c006885d161629dc0688cef0c760d7c32e82790e5a1c9c3bc870f0e6614a40778b0d099a01cc8ca837f01120fbc7454095801a054c03fca010cae3f9442e40598b1a013400680250c8a19542c28aed1056038c0a9848f00b2015458886f715be1074197807d801a196c32e8bd315f20d7c3688aa880b3195c3458ade809b00bc01240418376026a01fc5b91e224342019c4d5004f14247659020804b191401380251aba123c0198101006201ec2dc82dd007e063404983710cb619742b884ef20a604840a189ec807f00cc012800d09020b742bf807b020235740138645095e00fc105803107f635742478041047613342ea809480830fec2dc857115420dc404a8631099e27ea01fc57f1aba14b403f809c806700946ae848f004e191400685850b16054c5808b0f016600cc0c6801b06e2196c01f8af91d36010415d403f82ea1a94071882b17a100ce2c5800d004e2c3c580858500d200946ae84af001a162c0138153007e0bcc2c286f70c8a04945878b010166123c0268425018a048c0728c2103d600cc1558059228247842cf404d8e920dc43188a00807f161437b8d5d001a162c5768027161e2c0405983fb091e05d4352804d204e010c5ef8be106be104c0508bb0804b003401f8481004a06342bf810101260b7403d8027006204641fd85b90cae3aec147896c804b00fc03d802700620404012809300f9025e086896280fb011416e85b90232195c75d810880d714b403f864522c601ac4c18583012e01d403e90b6804b003401f84810afe009c012803f001a120405680b1016d02562dc86e7012a095c3188944816f1914013803f004a003424080b7013a003424080b90c520a1c22684310c3102e6080804500620b741fd800d09020464035846d056a15c427b841309a234d205bc40f01e50276322801f0aa201ac6d78629013902c6080804500620b741fd807b0b72046432b81b101ae3e9c20982e50ae213dc2688bf1012902b6322852d015a007c32a40ad8a5a01fc32280751b5e02b405c83c4815b06042c1407f8c8a00742c183ec807f162c2c2800d004e2c3c5888b0102a601fc00d803f140202b4282828f161500fe580801b0cae00fa03fc18d00fd02b631886570eae1ec48108b0a80ff00340138b0f16222c040a98a010c622c2c11e8aec80d32c2c5768abf04622c32013c00d0b1a161c2404025804a15fc01380250b160402013c027023205b4018865700f616e4034818d01260b74054902700fe059409d40a982560b72049c62f021a02c203dc147126d01a6013816d0062046403d806911fe03d40b2823d10bd01a6013803100f609bc071817504b212bc6328be31996200412b806880f7191403d8093084a02a4001909080f7011408c81750ae201ec26886f901b2051c12b87008153191404980c6813b05048a0407b8232195c2b884f709a22f9c7a1404581f20442013c58b004b00342408b010b0a00340a986a502ea009c012818d0036038c4158bd1007f00fc0228ade804b0a1400686a502ea191408f804d00f61914006802480f7195c5ef8037162e0d7c5d5404d8c622f7451e8a2b06be284a013c00d02a61a94013818d0036068401f8045124a2adc54c8b9302722222022c49f093a21ba01fcabf204e2c3a013c1530c8a003435281a1140218c4012d0091e860564813805516ba08f45a04023868a0d348a0401f8c8a0d3c2228347227d006e3178631143d003600680850046397a006c645004614fc0068f3f0caa12b400d8025003e09f401380450b021b3c01f82f5091e0bdc177807b009a00dc56289b1066223e2026c33d0a7e054c026407b891e14fc0ab804d067a0204562880910ee00e41ec8ac2809b18b413281270336195c32e89ae807f003400d8f3f0c8a14fc0118655095a007c013827d008a1b3c2c0802515ca0bd45738657004618b429f82f705de29bc4da819b04ae072c167803915c5007e012800d0c8a1954256848f1e7e00fc2c0810d01b20cf400f82f9009a27ec0ad80ea809b067404e901120b9007e012800d0c8a1954256810d01b20cf401f85810036123c79f8023028e19f43ac87610e22013406f82f3003e01ec0fe8118803f0b34075801f13f501ee41080eb10ae20fc29186350205013619e867d0ec21cbc0cd85bd23561b844fd403f804a00343228655095a043406c833d007e0be400686450caa006c012853f0046163c06c84ad021a0cf40d4848f1e7e013408c86cf0bea0112026c657024d00fe011853f006206cc0a3826f0336095c37f8ce0804b00343228655095a123c79f80230a7e00942c08027009a0be40b6896312be) (ReplayFast.packedGroup 6 0x19a00ac2f902ea145428983b68007003c0028ddf000600146c0802d054200542c74023848a008a00fc971002f218c1658a56802b189c00280118dfe36042a840039b02007c1f7858100be000c177805d1e16001401a8e231f82027437f8ddf009e014417b82a100220054044804105ea0ec431481671ce60dac8078073009a484405d801680bf001402f8013009d01763038d970486016200fc01f000a334200fc0b900c213bc6ae80b70b02003c1088005003e3f046ef804f00a2388c02e82ef00220054043804105ee3c2c17a83b102620e8c1048065002e013405dc2cb0fc50136475804d0fbd018604e8d5d016e160405c800f0422001400f85871f82377c02780511c46392c02e82ef00220054043808900820bdc1508f0b05ea0ec4094820902a218a4340839f00ca484400b80611a2233e46508c7503be33aa05cc00f05de13e2030c20111a2249435e88ed00c2249a05bc0050dfd00ce24b8032805716f401540b387f6009a058c09b1ded02b625184a115b90206415833b067a020448e80cd143500ce1fd80328153003c85040a1801e429204fc00512c902762c380b28137148c2da85c70f621ecc3da875b0ed21a1423d8fa506e617f204bc33d0c99025627380952326025c796919504a9025e27383db07c2091a04ac00f012a139c7fb409581463cb427382d31bb609441f3830f1fe205c2049d0a5225a0b2c4f3408b866a19ba042c5b50b8e05f486085fc8107003c18b407f801e07dc4aa407d801e291203dc00f14a101e6007883280ef033c06689ea80d7003c035407585ea09ba038c2f3062101b6126831480d7429441040638c5a16d43cf40598c7e0c3c33a40559dce174428b40458b5a0e82018c0310cc9006e316801a806f2b1402289f50c62003c01b8a45058e257c2c58585157e057c56085b50f3e01262e386391a7e1d9477b82a503210116007800503c500d6027801101fd00b615086270c523574177802d05ee00d40248d97205a41a417383e9240211bc110403585ea0bbc7e082a10c5201142bf82f70c7e0c7479f85f519a200d2024c5e90bc60a841418629008a0bd42c082f705de013c37f83b1002a1a041cf9211009100b60fd802c806b04b428d84cd1c4602cc7db86ff0762020c03980350fde1fac15987e8809318fc6ae848f0afe02cc0ab81ad0912216c1b88862808b15fc17b82ef008a01c409681630166379c668804f00a21bfc1e18011002a0104051839d01fe365c2b3807300a9011617b80490afe02cc17a863f05de35741508045095e0a0c1b485f5025e379c66886ff0762013c7db851b00e600540418d6700ab23ec026c3a9020e06fa024c6ff0d01011631f838a8083021c1874039900e095c4314035912e220c449889b1b9221ea018c45b08bd00be4a98972805b07146cb40259db20dbc62f851c8047090c6cb401f83a613946cb40179196230446488bd118e324445f400d86de0db4044825a8007000c2bf800c800709f40028003001a38f4046808b010a005c7b582c50186192c6ae82ab0b0e0b0c2388076801f000c042800f0092162c006c003001a1f42001c003000a377c001827d1b020a82001c04d004a00b401282f90c8a007c32a80410b0e00bc01280390142025401882dd012e0d7c001802300b2017c01a830d00d601e41e183bb00da42b4048402380720254050835f0c76007c01780970b0e00c43228655091e0cd42a58f951b2a0dec39684cd07ee1dac8349195013a17040318023013606ec8b140038072028400f802f012e107404a82dd06be18ec0b680930082161c01880e30c8a195424780250232195c2e38045066a0ce402c809d05e2000c0ca81af0a9a01d403d82fd22ba38fc15b85ad04ea450402a80d3140901ee17882c1057a0a240a481cf044a04bc0e182710c1d01d605080e923aa444c26684d7106a15c2001c55100ea14843138003074a17ac3c880e123aa342465f8c7905b204fa022c35f02ba3e5200fc0410b0e009401686450caa0094020804500b214c403d801f216d01ee0128041008a48342574077813e41a2039c3890c1e0dcc032c13700ca32d2034c3fb1f21019609b8c2b18ad017e8ae913d1b2d015638483950df90116022804d8afe0102022c039012a00c4022804d020202a416e83fb095e02846ae80330231011601c809500620b7408083fb0c8a01040128055031a028402280330232357408d84510a56132a02cc531034e154202ac625200e34f2026c02d0049010602c8039804a00b42c6858b008200345878aed005e161456f8b0b00722b44026869900a901360068b0f15a216dc03f8aec8073009417c800d004a01041788aed005e2b7c20e85851616191432a848f161e038c415843d0e4e1ccc01c8b1100aa1bdc03c835f00fa03bc63b84cd0d1617ec28d8e5518d900e600686450caa123c576802f15be1074415843d0e4e34fc5858b0f00fe40842d684d715f200e45864041804a0be42c5805f02ea00345808b0f15da1a94020804d0cc61614209805516161bdc032835f19ad017e2c58025001a2c0457686a50082013458086a5161e02cc1fd850d0ea61c3457681751aba12bc2c280bf06da2c2c1af8d3719ae0cd402f807700d1017e5768af90382133c66c404d801a2bb45888b0109aa2c3c285874f1a7e43142c28b0a8083125c24c886e804b))) (q (q (ReplayFast.packedGroup 6 0x13f201fc4c5007d01a61cb803e80cf0e6401f406589e200fa031c00d10c501861fd803280bf34a468c8ce71a1a33d49198d1e80b700cc17f80c10d1e34ac23940438b1a010a02ac425007d011e261803e8047124c019400b9a6e00ca003c0b5052e373a000c0030076016c6ae8d811bce008c2478007012a00fc32d858b0b1a16fc00080cb063e0182000c0031aba003400380230b7e011c02a8511099a12b404a803f0002053408a800b00c10006410803300be000429b869d033e31a202fc0330102017a02dcd5d004600cc25584ad091e001c001803b0b1616142c6800d102a20344078819102e1c5c01540479aba008c256805b06a1008e02380231bce0f0a023c047010e3eea023cd5d095a008c789805509d6024402d80470085017e410803f0cb620ac1318800808f379c023921f078501762c5803a80b7162c02140558046146c31f800f02d2028c01ec2f302e1008e6ae850f20d20f848ca863f0a2a0d9c90c910902ed001e6c08006803f161401d40078006007c00382670075001e00f8023011a13ac003851b05f20b8a011d2190046024200fc0950c7e016c6f38227040600f400f813d232a12b402a82df05e2019a02ac05b1bce089c01e805c803f025400f403d8086379c02d80951aba029c051851b00be0f0c6ae809500b6379c05380a30a36017c101858b014e028c256848f0066025400182f105f204b402a80e30b0a01cc01e8061040210ec396870f06fa043c0244061895a009202fc0a7008e12b402f858b06a1017e043858b01fa06ac1c6405d81223b9c87640558b0a1bda024c04910ad014e36f80328093005c04f800c805f005c017403f807e014c4fe800f149a16341638966807f00fc02f858b15f2019457e865700c616140248afa80a7001401fc01712cd00e61bc8032806f0cf4019c037002e0ac2016c5f7099e01a401b402b8ce23e52013c4d10805009600b8963000a003442a401f89d6015200bc02705ea075c007802523ae00ac029801f059600b40e881cd049e480c2bf886110ba005c43283d9100d00b601382f5004a06040eb800f004a475c013802b0bbe0bbc0168053003e0b2c00488070072337c67f8e23188100b6013805303ae01d2015c1d700850096012800f0056009a012c1d70086014c00f82cb001e10bc00b88650cae00b42bf885f0b8e009442a862f007e00ca012c01f059600b42bf885f03ae010c4328053001e005c01b802500fe216a012c02d0afe014c01b806100ba007c1658f3f095a00948018668805b014c0eb8043003e0b2c432865710ba01ac2c786412012007c16581d700862194029800f002e10bc01b805d0b9a0bbc25484ad0012215c016885a80d7014c00780170b6a007c165803710aa01bc19e885b1e7e448c0934061803e0bdc217405d81ee003c07f4053804e000c2c3801f0596160442e886510be18b417a88070b7a06247f0403385ea201a015c0030bbd007e03e800f003e01dc4f3401f803e3cfc0eb800f1c463f0437f8ddf1c963edc66882f700ba01cc4734027801a01dc410401f80ee00ac00f800f0006296200fc0610cae009c0eb800f003e16042c3800f05ea294c52880531345009e0138079001e01ec2bf806b001a128c0018a5914a602cc01984cd22ae292c2118ec11d2101ae03d80790afe009c0eb800f00d620ec001883d00ff00cc0c68856804f003c419800f00f601fc1fd80790afe00340018a5914a6009c01984cd22ae292c321813480ff02b403f406180ee018203cc00f00f601e40068a510c5a16d41778a3f02720bdc473407f893a20da03dc00f149d01de0eb80a080df0fec24e814480cf1bec176820c800f001c6be4065801e293202fc85915fe000c006405d85420bdc7394043800600ee006806a80572084006c05d0b1a00dc032800d00560b2450387bf00ba003c1fd858b140218b42da810b13f200ec5048d5d031a16144fd86f7020a280c078823106be28146518dd31906010c0b289fd00de236a01dc3fb00be00ea032c02b059201944fd802b0592017401b8a07001a06342c589f902162802032c02b059227dc02e800d0b16161401b8a010496280a02fc5b50b8e0124866400d80ba00ac16489ff1e7e003c2c6858b0b0a00dc02f8a07140227ec24d835f01e2003434389f8801b12b418d800d1949017e01582c900771614501402b80c200ac00780a10b0a294a015c05f00c2019c032803b005618c4007807700ba16340548a3f14ae16d409c4077801e15ac02e406780be00ec030800f014228fc524858d0b16197452b809714a1019679f800f095a0ae432a8a590142292c310858d0b16113401b8a570116294201dc0610056033400780a10b1a162c52b8a510076067c17889a280bf01fc2c68036805700ac00782f311cd00ae030805f00ca0174007858b005629442c6803700ce3cfc0078a5914960ae43438a4880cf003c52b402b8b1a00dc2c5800f00f6295c2e386351e7e003c2da80b10136199c0b08a3f0f821f0c525830102fa00ac04291bb0c1101960078a4f00ba163401b858b00ca003c52b8a5105222962032c05d0b1a00dc2c58d5d091e18fc0308631001e02a451f8a57017a294201dc5b5042e185401d4061801e279a02fc1d700bb003c04940538a46014a026c0871be9010640e807711da034446c40359a62317c69a402d892e) (ReplayFast.packedGroup 5 0xbc05386550c66187c01980130b0a16346ae8b1714a646040228b13009642641ef88e4807307ac011802f014e1954319861f0092161462f80330026162c2c68d5d000600e45888a59141218b413b803d00964264334404b882a0154035403d8bd62c6c32c85c300a634cc22c8ca6807346042018419008a015c586840700cd00ce001858d00c500c6006885e8047000c2c683ef0026147c00e401580ba0122009c00f002a44a40018d5d0b0a00c479f80490046003400a9099011e0b8c082801303aa1df2018c0311fc618846ab844e806344a400a4029994a0a9c1548d1f00da33f2011c0230049005675c8179006200542c2836f0b1635746d0803302de01c41798fbb005100ce05181708063028c7dd87a108a5005605586550c4200540a5844e802b02ac01e80150b1a02ac6d081051ab616141b7858b1aba000c1888e211bce3eec0f881eb0066016c74680311876003440740339b423574188858b0b0a16340018e211f7607c402d803115de017c59d800d1042055c02788388053016c0148d1f1a4600cc68c40298052347403b8d16805300e403c8d12803b0034031882100c202a200cc4cf08ed004e00980190a3e05bc0254019802608ac00e858d02ee00642068013009500866728d0b19e200a462140198b1601bc1f083df20d20f7404780210032004c179808300fa19140e3840a80fb161407f9069011e0bcc04184851ee20bcc02d8031009101be053841680cb00dc12e405d80e627fc5838b011612293c581826b0c72171c13b852308ae1e42017c00300761634001803b0b0a018c002882100ba21742da885f00ca009401b825d10ca000401780a880cb0014001803b0b0a217c02e885d00c6003c0c6804900ea01bc6ae8065063621946968ca308ba100a037c003007600142c2885f031a012403a800f106618f4410805d10ba148c13b8631095a194c03788650dee04145f68ca30552156c67d87670f1a055202ec00300b901ee05283c2802f022404783df002d01960c6911706550046032801080a718f42e1852900ea1e42028c0370db9013e32b86310eae0b243d8883f0d862272023c003007500be1248052802f36dc0234011a146104a002c00d00070014711800f00060bbc1888e4b1bbe013c02886ff05ea0a84009808707621a043138205002200bc00b817f042a24da037c04910b6218c14d885c80a701bc029400b9f2a46c4005406b80d20982033c63b0bee198c2e38261070601a425b84d70e89015628c80af00d5011e02a804680cb17940338065064100ce1b9803280f30ddc019407786ea00ca03ac35f006501ce24b803280df1274019406b8962)) (q (ReplayFast.packedGroup 4 0x216c42e886300c20192001c0470b1a001400180010012001c00e8063005e002c410885d0152009c42f4009800e011c0008003001201242c68031031a00140128013091e000c42d882110ca218c42e806100a200dc0178099041e01342e082f300b10026002883310ca001c42f80430002004c24780030012216c410886310ba0184017800d031e133c2b1400d8002010c005c01700dd00260218013091e000c00d8025083a00245808b0f140200b40308277005e002c19a800d161a1964029400d8086104c034801080131074009848f0006148c01b802b1f2a281c39687270ebe0b4432f8c26800f161402340018006007c0048013095a0004001800d00760054410858b0b1a137c0bd8041000e217200ac0030076162c2c68013095a3cfc2478003001a018c024802510ba107401b828110bd00260238001000600342c5801500320bcc00440158026379c2568e0b002900660098003001a011c2c5885d095a009401b81eb1f7236046f38133000201c4010401580f60d42009c047001e3ae42c280030062008c017858d002601242c28c5f0066162c6ae800300ea006432b85c7014e105c1f08d3317de005200ccd5d0026008c01791710092161462f8b0914b201cc01a802900323b7486b803e80270414024801300ea00e2009c1eb0046) (ReplayFast.packedGroup 0 0x3c023858b0006009400280470b1a0024003800110be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26524 : (runProg 6 (evenMask 217) (s26524,get4 s26524 0) p26524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h68 h76 h79 h94 h96 h100 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s26524 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4768 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1062,(R (R Z5346 u32 32) u96 96),Z1062,Z1062⟩,⟨Z2053,Z6892,Z2053,Z2053⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨(R u7 Z316 7),(R Z4856 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1270 121),(R Z5521 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z7193,Z2235,Z2235⟩,Z3325⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z4983 u32 32) u96 96),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1568,(R (R Z5632 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2459,Z7652,Z2459,Z2459⟩,Z3644⟩,⟨⟨(R u65 Z840 65),(R Z5134 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1844 u4 4) u52 52),Z5740,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,(R u124 (R u116 Z2697 116) 124),Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z5377,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z6920,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z364 71),(R Z4876 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5562,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2257,Z7267,Z2257,Z2257⟩,Z3430⟩,⟨⟨Z631,Z5012,Z631,Z631⟩,⟨(R u65 Z1689 65),(R Z5654 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z7779,Z2507,Z2507⟩,Z3690⟩,⟨⟨Z883,Z5207,Z883,Z883⟩,⟨Z1921,Z5793,Z1921,Z1921⟩,Z2764,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4814 u76 76) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),Z5427,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2161 u46 46),Z6983,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u124 (R u121 Z3046 121) 124)⟩,⟨⟨(R u65 Z427 65),Z4907,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u92 92),(R (R (R Z5593 u32 32) u96 96) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2336,Z7398,Z2336,Z2336⟩,Z3501⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5070,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1734,(R Z5674 u100 100),Z1734,Z1734⟩,(R Z2581 u52 52),Z3735⟩,⟨⟨Z940,(R Z5247 u100 100),Z940,Z940⟩,⟨(R (R Z1975 u110 110) u118 118),Z5847,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2825,(R (R Z4317 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4834 u32 32) u76 76) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u32 32),(R Z5450 u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2207,Z7075,Z2207,Z2207⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R Z488 u76 76),Z4947,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u94 Z1475 94),(R (R Z5612 u32 32) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2427,Z7514,Z2427,Z2427⟩,Z3550⟩,⟨⟨(R u7 Z725 7),(R (R Z5116 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,(R Z5695 u100 100),Z1787,Z1787⟩,(R u116 Z2642 116),Z3782⟩,⟨⟨(R (R Z993 u4 4) u52 52),Z5299,(R (R Z993 u4 4) u52 52),(R (R Z993 u4 4) u52 52)⟩,⟨(R u71 Z2013 71),Z6331,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2860,(R Z4737 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4772 u76 76) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1073,(R (R Z5351 u32 32) u96 96),Z1073,Z1073⟩,⟨Z2059,Z6896,Z2059,Z2059⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z322 71),(R Z4862 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5527 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,Z7220,Z2239,Z2239⟩,Z3382⟩,⟨⟨(R u28 Z552 28),(R (R Z4987 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1592,(R (R Z5637 u32 32) u96 96),Z1592,Z1592⟩,⟨(R (R Z2475 u46 46) u64 64),Z7672,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R u65 Z849 65),Z5151,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z5754,Z1894,Z1894⟩,(R u116 Z2705 116),Z3831⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4792 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,Z5383,Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6926,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z368 71),(R Z4885 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1349 28),Z5572,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u124 Z2271 124),Z7278,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3449⟩,⟨⟨(R Z646 u79 79),Z5018,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u65 Z1698 65),(R Z5658 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z7793,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3708⟩,⟨⟨Z902,Z5227,Z902,Z902⟩,⟨Z1925,Z5804,Z1925,Z1925⟩,(R (R Z2770 u118 118) u125 125),Z3878⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u76 76),(R Z4819 u76 76),(R (R u68 (R Z188 u67 67) 68) u76 76),(R (R u68 (R Z188 u67 67) 68) u76 76)⟩,⟨(R u71 Z1169 71),(R (R Z5433 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z7044,Z2171,Z2171⟩,(R u121 Z3056 121)⟩,⟨⟨Z436,Z4913,Z436,Z436⟩,⟨(R u28 Z1397 28),(R (R Z5598 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7435,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3510⟩,⟨⟨Z689,Z5078,Z689,Z689⟩,⟨Z1755,(R Z5680 u100 100),Z1755,Z1755⟩,(R Z2586 u52 52),Z3754⟩,⟨⟨Z948,(R Z5255 u100 100),Z948,Z948⟩,⟨(R u7 Z1984 7),Z5870,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2836,(R (R Z4429 u32 32) u96 96)⟩⟩,⟨⟨⟨Z286,(R (R Z4839 u76 76) u100 100),Z286,Z286⟩,⟨Z1224,Z5461,Z1224,Z1224⟩,⟨Z2214,Z7087,Z2214,Z2214⟩,(R Z3233 u64 64)⟩,⟨⟨Z493,(R Z4954 u100 100),Z493,Z493⟩,⟨Z1487,(R (R Z5617 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2433,Z7538,Z2433,Z2433⟩,Z3570⟩,⟨⟨(R Z779 u32 32),(R (R Z5120 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5701 u100 100),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u116 Z2646 116),Z3787⟩,⟨⟨(R u116 Z1003 116),(R Z5315 u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u71 Z2021 71),Z6457,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2868,(R Z4741 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4776 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z5355 u100 100),Z1077,Z1077⟩,⟨Z2076,Z6903,Z2076,Z2076⟩,(R u57 Z2942 57)⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4867 u76 76),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1288,Z5534,Z1288,Z1288⟩,⟨Z2243,Z7232,Z2243,Z2243⟩,Z3388⟩,⟨⟨(R u28 Z562 28),(R Z4992 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5642 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2487,Z7707,Z2487,Z2487⟩,Z3658⟩,⟨⟨(R u65 Z856 65),Z5175,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,Z5775,Z1900,Z1900⟩,Z2719,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4798 u76 76),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1139 7),Z5389,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z6937,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u1 Z389 1),(R Z4890 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,Z5577,Z1378,Z1378⟩,⟨Z2295,Z7299,Z2295,Z2295⟩,Z3469⟩,⟨⟨(R Z651 u79 79),Z5044,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1704 65),(R Z5664 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z7827,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩,⟨⟨Z911,(R (R (R Z5235 u32 32) u96 96) u100 100),Z911,Z911⟩,⟨Z1943,Z5823,Z1943,Z1943⟩,(R u62 Z2780 62),Z3882⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u100 100),(R (R (R (R Z4826 u32 32) u76 76) u96 96) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u100 100)⟩,⟨(R u71 Z1175 71),(R (R Z5437 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7059,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨Z456,Z4926,Z456,Z456⟩,⟨(R (R (R u28 Z1416 28) u32 32) u60 60),(R (R Z5602 u32 32) u96 96),(R (R (R u28 Z1416 28) u32 32) u60 60),(R (R (R u28 Z1416 28) u32 32) u60 60)⟩,⟨Z2404,Z7457,Z2404,Z2404⟩,Z3521⟩,⟨⟨(R u7 Z710 7),Z5087,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u100 100),(R Z5684 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2611 u118 118) u122 122),Z3759⟩,⟨⟨(R Z967 u67 67),Z5265,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u7 Z1992 7),Z6111,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2850,(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨Z292,(R (R Z4844 u76 76) u100 100),Z292,Z292⟩,⟨(R Z1233 u96 96),(R (R Z5512 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2222,Z7144,Z2222,Z2222⟩,Z3257⟩,⟨⟨Z503,(R (R Z4966 u32 32) u96 96),Z503,Z503⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5621 u32 32) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2441,Z7597,Z2441,Z2441⟩,Z3591⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z5124 u32 32) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R Z1817 u67 67),Z5709,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2652,Z3803⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),Z5332,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z2036,Z6677,Z2036,Z2036⟩,Z2875,(R Z4748 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4781 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),(R Z5362 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2082 u100 100),Z6911,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z343 7),(R Z4871 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1313 u30 30),Z5545,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2249,Z7261,Z2249,Z2249⟩,Z3424⟩,⟨⟨Z615,(R Z4998 u100 100),Z615,Z615⟩,⟨Z1659,(R (R Z5647 u32 32) u96 96),Z1659,Z1659⟩,⟨(R (R Z2503 u110 110) u128 128),Z7772,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3670⟩,⟨⟨Z873,Z5198,Z873,Z873⟩,⟨Z1911,Z5782,Z1911,Z1911⟩,Z2744,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4804 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),Z5394,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z6950,Z2145,Z2145⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z418 65),(R Z4898 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1386,Z1386⟩,⟨(R Z2318 u46 46),Z7334,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3473⟩,⟨⟨Z657,(R Z5061 u100 100),Z657,Z657⟩,⟨Z1723,(R Z5669 u100 100),Z1723,Z1723⟩,(R u121 Z2550 121),Z3721⟩,⟨⟨Z916,(R (R Z5241 u32 32) u96 96),Z916,Z916⟩,⟨Z1951,Z5840,Z1951,Z1951⟩,(R u62 Z2787 62),(R Z4021 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4830 u32 32) u76 76) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u32 32),(R (R Z5442 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2193,Z7068,Z2193,Z2193⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z476,Z4937,Z476,Z476⟩,⟨Z1464,(R (R Z5608 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2420,Z7471,Z2420,Z2420⟩,Z3534⟩,⟨⟨(R u7 Z719 7),Z5108,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R Z5689 u100 100),Z1763,Z1763⟩,(R Z2635 u52 52),Z3775⟩,⟨⟨Z971,Z5287,Z971,Z971⟩,⟨(R u7 Z1997 7),Z6313,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2854,Z4619⟩⟩,⟨⟨⟨Z298,(R Z4849 u76 76),Z298,Z298⟩,⟨(R u57 Z1242 57),(R (R Z5516 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,Z7157,Z2226,Z2226⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z518,(R (R (R Z4979 u32 32) u96 96) u100 100),Z518,Z518⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5626 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2451 u79 79),Z7607,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3611⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R Z5129 u100 100),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1829,Z5716,Z1829,Z1829⟩,Z2658,Z3823⟩,⟨⟨Z1046,(R (R Z5342 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2044,Z6887,Z2044,Z2044⟩,Z2888,(R Z4757 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4769 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1067,(R (R Z5347 u32 32) u96 96),Z1067,Z1067⟩,⟨Z2054,Z6893,Z2054,Z2054⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨(R u7 Z317 7),(R Z4859 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),(R Z5522 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z7195,Z2236,Z2236⟩,Z3326⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4984 u32 32) u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1574 u32 32),(R (R Z5633 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2461,Z7654,Z2461,Z2461⟩,Z3645⟩,⟨⟨(R u65 Z843 65),Z5138,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5743,Z1871,Z1871⟩,(R u116 Z2699 116),Z3828⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4787 u76 76) u100 100),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u94 Z1110 94),Z5379,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u121 Z2112 121),Z6923,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4878 u76 76),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1341,Z5563,Z1341,Z1341⟩,⟨Z2260,Z7273,Z2260,Z2260⟩,Z3443⟩,⟨⟨Z632,Z5013,Z632,Z632⟩,⟨(R u65 Z1692 65),(R Z5655 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z7787,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩,⟨⟨Z885,(R (R Z5209 u32 32) u96 96),Z885,Z885⟩,⟨Z1922,Z5796,Z1922,Z1922⟩,(R (R Z2766 u118 118) u125 125),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4816 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),Z5430,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2162 u46 46),Z7001,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨(R u65 Z428 65),(R (R Z4908 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1391 u92 92),(R (R (R Z5594 u32 32) u96 96) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7404,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3503⟩,⟨⟨Z683,Z5072,Z683,Z683⟩,⟨Z1743,(R Z5675 u100 100),Z1743,Z1743⟩,(R Z2582 u52 52),Z3737⟩,⟨⟨Z942,(R Z5249 u100 100),Z942,Z942⟩,⟨(R (R Z1976 u110 110) u118 118),Z5851,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2826,(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4835 u32 32) u76 76) u96 96),Z247,Z247⟩,⟨Z1209,(R Z5451 u100 100),Z1209,Z1209⟩,⟨Z2210,Z7077,Z2210,Z2210⟩,Z3211⟩,⟨⟨(R Z489 u76 76),Z4949,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u94 Z1478 94),(R (R Z5613 u32 32) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2428,Z7517,Z2428,Z2428⟩,Z3564⟩,⟨⟨Z758,(R (R Z5117 u32 32) u96 96),Z758,Z758⟩,⟨Z1788,(R Z5697 u100 100),Z1788,Z1788⟩,(R u116 Z2643 116),Z3783⟩,⟨⟨(R u68 Z999 68),Z5300,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u71 Z2016 71),Z6333,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2862,(R (R (R Z4738 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4773 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1074,(R Z5352 u100 100),Z1074,Z1074⟩,⟨Z2070,Z6897,Z2070,Z2070⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z325 71),(R Z4863 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),(R Z5528 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,Z7223,Z2240,Z2240⟩,Z3384⟩,⟨⟨Z553,(R (R Z4988 u32 32) u96 96),Z553,Z553⟩,⟨Z1594,(R (R Z5638 u32 32) u96 96),Z1594,Z1594⟩,⟨(R (R Z2477 u46 46) u64 64),Z7697,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3653⟩,⟨⟨(R u65 Z851 65),Z5157,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z5760,Z1897,Z1897⟩,(R u124 (R u116 Z2707 116) 124),Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4793 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),Z5384,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z6927,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z369 71),(R Z4886 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1352,Z5573,Z1352,Z1352⟩,⟨(R u124 Z2274 124),Z7293,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3454⟩,⟨⟨(R Z647 u79 79),Z5020,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1700 65),(R Z5659 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z7799,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710⟩,⟨⟨Z904,Z5229,Z904,Z904⟩,⟨Z1928,Z5806,Z1928,Z1928⟩,(R Z2771 u125 125),Z3879⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),(R Z4820 u76 76),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100)⟩,⟨(R u71 Z1171 71),(R (R Z5434 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z7053,Z2177,Z2177⟩,(R u121 Z3057 121)⟩,⟨⟨Z440,Z4917,Z440,Z440⟩,⟨(R u28 Z1402 28),(R (R Z5599 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2347 u125 125),Z7440,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3515⟩,⟨⟨(R u94 Z690 94),Z5079,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1756,(R Z5681 u100 100),Z1756,Z1756⟩,(R u116 Z2589 116),Z3756⟩,⟨⟨Z952,Z5258,Z952,Z952⟩,⟨(R u7 Z1986 7),Z6029,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2839,(R (R Z4431 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,(R (R Z4840 u76 76) u100 100),Z288,Z288⟩,⟨Z1227,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1227,Z1227⟩,⟨Z2217,Z7109,Z2217,Z2217⟩,(R Z3234 u64 64)⟩,⟨⟨Z496,Z4955,Z496,Z496⟩,⟨Z1490,(R (R Z5618 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2435,Z7541,Z2435,Z2435⟩,Z3581⟩,⟨⟨Z780,(R (R Z5121 u32 32) u96 96),Z780,Z780⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5702 u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u116 Z2647 116),Z3789⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),Z5317,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u71 Z2022 71),Z6581,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2872,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4777 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z5357 u100 100),Z1079,Z1079⟩,⟨(R Z2077 u100 100),Z6905,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z2943 57)⟩,⟨⟨Z334,(R Z4868 u76 76),Z334,Z334⟩,⟨(R u28 Z1290 28),Z5539,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2244,Z7239,Z2244,Z2244⟩,Z3390⟩,⟨⟨(R u28 Z565 28),(R Z4993 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5643 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2489,Z7769,Z2489,Z2489⟩,Z3663⟩,⟨⟨Z859,Z5177,Z859,Z859⟩,⟨Z1902,Z5776,Z1902,Z1902⟩,Z2735,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1141 7),Z5390,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6938,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3018⟩,⟨⟨(R u1 Z392 1),(R Z4891 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,Z5583,Z1379,Z1379⟩,⟨Z2310,Z7300,Z2310,Z2310⟩,Z3470⟩,⟨⟨Z652,Z5047,Z652,Z652⟩,⟨Z1706,(R Z5665 u100 100),Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z7829,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3716⟩,⟨⟨Z912,(R (R Z5236 u32 32) u96 96),Z912,Z912⟩,⟨(R Z1945 u46 46),Z5825,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u62 Z2781 62),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1177,(R (R Z5438 u32 32) u96 96),Z1177,Z1177⟩,⟨(R (R Z2188 u110 110) u122 122),Z7060,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u124 (R u116 Z3105 116) 124)⟩,⟨⟨Z459,Z4927,Z459,Z459⟩,⟨(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R Z5603 u32 32) u96 96),(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R (R u28 Z1419 28) u32 32) u60 60)⟩,⟨Z2405,Z7458,Z2405,Z2405⟩,Z3522⟩,⟨⟨(R u7 Z713 7),(R (R Z5089 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),(R Z5686 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2613,Z3760⟩,⟨⟨(R Z968 u67 67),Z5271,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u7 Z1993 7),Z6143,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2851,(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨Z294,(R (R Z4845 u76 76) u100 100),Z294,Z294⟩,⟨(R Z1234 u96 96),(R (R Z5513 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2223,Z7146,Z2223,Z2223⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z514,(R Z4967 u100 100),Z514,Z514⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5622 u32 32) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2444,Z7598,Z2444,Z2444⟩,Z3594⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z5126 u32 32) u96 96),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1819,Z5711,Z1819,Z1819⟩,Z2655,Z3805⟩,⟨⟨Z1023,Z5335,Z1023,Z1023⟩,⟨Z2038,Z6884,Z2038,Z2038⟩,Z2876,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4783 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),Z5363,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,Z6912,Z2083,Z2083⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z344 7),(R Z4872 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1319 94),Z5548,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2251,Z7262,Z2251,Z2251⟩,Z3425⟩,⟨⟨Z620,(R Z4999 u100 100),Z620,Z620⟩,⟨(R u1 Z1663 1),(R (R Z5649 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7775,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3675⟩,⟨⟨Z877,Z5199,Z877,Z877⟩,⟨Z1914,Z5783,Z1914,Z1914⟩,Z2757,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4808 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),Z5402,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2157 u46 46),Z6973,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z421 65),(R Z4902 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1387,Z1387⟩,⟨(R Z2320 u46 46),Z7362,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3491⟩,⟨⟨Z663,Z5063,Z663,Z663⟩,⟨Z1724,(R Z5671 u100 100),Z1724,Z1724⟩,(R u121 Z2551 121),Z3722⟩,⟨⟨Z917,(R (R Z5242 u32 32) u96 96),Z917,Z917⟩,⟨(R (R Z1971 u110 110) u118 118),Z5843,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u62 Z2789 62),(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1204 u32 32),(R Z5443 u100 100),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2194,Z7069,Z2194,Z2194⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z484,(R (R Z4939 u32 32) u96 96),Z484,Z484⟩,⟨(R Z1469 u30 30),(R (R Z5609 u32 32) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2423,Z7503,Z2423,Z2423⟩,Z3545⟩,⟨⟨(R u7 Z720 7),Z5111,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u100 100),(R Z5692 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2637 u52 52),Z3776⟩,⟨⟨(R u28 Z972 28),Z5289,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2007 71),Z6315,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2855,Z4645⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4850 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R (R Z5517 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2232,Z7158,Z2232,Z2232⟩,(R Z3263 u125 125)⟩,⟨⟨Z519,(R (R Z4980 u32 32) u96 96),Z519,Z519⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5627 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R Z2452 u79 79),Z7613,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3613⟩,⟨⟨(R u1 Z814 1),(R Z5131 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u52 52),Z5718,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2659,Z3824⟩,⟨⟨Z1049,(R (R Z5343 u32 32) u96 96),Z1049,Z1049⟩,⟨Z2047,Z6888,Z2047,Z2047⟩,Z2894,(R Z4759 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4770 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1070,(R (R Z5348 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2055,Z6894,Z2055,Z2055⟩,(R u116 Z2910 116)⟩,⟨⟨(R u71 Z318 71),(R Z4860 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z5524 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2237,Z7203,Z2237,Z2237⟩,Z3335⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z4985 u32 32) u96 96),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R Z1578 u32 32),(R (R Z5634 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2463,Z7657,Z2463,Z2463⟩,Z3647⟩,⟨⟨(R u65 Z845 65),Z5142,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z5747,Z1879,Z1879⟩,(R u124 (R u116 Z2701 116) 124),Z3829⟩⟩,⟨⟨⟨Z35,(R Z4789 u76 76),Z35,Z35⟩,⟨(R u94 Z1119 94),Z5381,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2115 121),Z6924,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4880 u76 76),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u28 Z1346 28),Z5565,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2267 u60 60),Z7274,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3446⟩,⟨⟨Z635,Z5015,Z635,Z635⟩,⟨(R u65 Z1694 65),(R Z5656 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z7788,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3696⟩,⟨⟨Z892,(R Z5210 u100 100),Z892,Z892⟩,⟨Z1923,Z5797,Z1923,Z1923⟩,(R (R Z2767 u118 118) u125 125),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4817 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,Z7005,Z2164,Z2164⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨(R u65 Z430 65),(R Z4909 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1392 u92 92),(R (R (R Z5595 u32 32) u96 96) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7411,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3505⟩,⟨⟨(R u94 Z684 94),(R (R Z5075 u32 32) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1744,(R Z5676 u100 100),Z1744,Z1744⟩,(R Z2584 u52 52),Z3739⟩,⟨⟨Z943,(R Z5252 u100 100),Z943,Z943⟩,⟨Z1977,Z5857,Z1977,Z1977⟩,Z2827,(R (R (R Z4423 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4837 u32 32) u76 76) u96 96),Z267,Z267⟩,⟨Z1212,Z5454,Z1212,Z1212⟩,⟨Z2212,Z7078,Z2212,Z2212⟩,Z3231⟩,⟨⟨(R Z490 u76 76),Z4951,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1484,(R (R Z5614 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2429,Z7531,Z2429,Z2429⟩,Z3566⟩,⟨⟨Z771,(R (R Z5118 u32 32) u96 96),Z771,Z771⟩,⟨Z1791,(R Z5698 u100 100),Z1791,Z1791⟩,(R u116 Z2644 116),Z3784⟩,⟨⟨(R u116 Z1000 116),Z5307,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u71 Z2018 71),Z6335,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2865,(R (R Z4739 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4774 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1075,(R Z5353 u100 100),Z1075,Z1075⟩,⟨Z2071,Z6898,Z2071,Z2071⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z326 71),(R Z4864 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),(R Z5529 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z7224,Z2241,Z2241⟩,Z3385⟩,⟨⟨(R u28 Z556 28),(R (R Z4990 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1597,(R (R Z5639 u32 32) u96 96),Z1597,Z1597⟩,⟨(R (R Z2480 u46 46) u64 64),Z7701,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3654⟩,⟨⟨(R u65 Z853 65),Z5160,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,Z5768,Z1898,Z1898⟩,(R u124 (R u116 Z2710 116) 124),Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4794 u76 76),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1135 7),Z5385,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z6932,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z370 71),(R Z4888 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,Z5574,Z1358,Z1358⟩,⟨(R u124 Z2280 124),Z7294,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3456⟩,⟨⟨(R Z649 u79 79),Z5021,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1701 65),(R Z5660 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z7823,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3712⟩,⟨⟨Z905,Z5232,Z905,Z905⟩,⟨Z1931,Z5815,Z1931,Z1931⟩,(R u62 Z2774 62),Z3880⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u100 100),(R Z4822 u76 76),(R (R u68 (R Z190 u67 67) 68) u100 100),(R (R u68 (R Z190 u67 67) 68) u100 100)⟩,⟨(R u71 Z1172 71),(R (R Z5435 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7054,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 Z3058 121)⟩,⟨⟨Z452,Z4921,Z452,Z452⟩,⟨(R u28 Z1408 28),(R (R Z5600 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2401,Z7453,Z2401,Z2401⟩,Z3517⟩,⟨⟨(R Z700 u110 110),Z5080,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1757,(R Z5682 u100 100),Z1757,Z1757⟩,(R u116 Z2590 116),Z3757⟩,⟨⟨(R Z964 u67 67),Z5262,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u7 Z1987 7),Z6031,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2848,(R (R Z4441 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,(R (R Z4842 u76 76) u100 100),Z289,Z289⟩,⟨(R Z1229 u96 96),(R (R Z5510 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2219,Z7121,Z2219,Z2219⟩,Z3254⟩,⟨⟨Z497,Z4956,Z497,Z497⟩,⟨(R Z1499 u125 125),(R (R Z5619 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2438,Z7549,Z2438,Z2438⟩,Z3585⟩,⟨⟨(R Z783 u32 32),(R (R Z5122 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5704 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u116 Z2649 116),Z3791⟩,⟨⟨(R u68 Z1008 68),(R (R Z5327 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u71 Z2023 71),Z6635,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2873,(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4778 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5358 u100 100),Z1082,Z1082⟩,⟨(R Z2079 u100 100),Z6906,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u7 Z337 7),(R Z4869 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1291 28),Z5541,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2246,Z7258,Z2246,Z2246⟩,Z3413⟩,⟨⟨Z599,(R Z4996 u100 100),Z599,Z599⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5644 u32 32) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2498,Z7770,Z2498,Z2498⟩,Z3665⟩,⟨⟨Z864,(R (R Z5195 u32 32) u96 96),Z864,Z864⟩,⟨Z1903,Z5779,Z1903,Z1903⟩,Z2740,Z3841⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4801 u76 76) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),Z5391,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,Z6939,Z2131,Z2131⟩,(R u57 Z3029 57)⟩,⟨⟨(R u1 Z398 1),(R Z4894 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1384,Z1384⟩,⟨Z2313,Z7302,Z2313,Z2313⟩,Z3471⟩,⟨⟨Z653,Z5048,Z653,Z653⟩,⟨Z1712,(R Z5666 u100 100),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z7843,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3718⟩,⟨⟨Z913,(R (R Z5237 u32 32) u96 96),Z913,Z913⟩,⟨(R Z1949 u46 46),Z5834,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u62 Z2783 62),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R Z5439 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2189,Z7061,Z2189,Z2189⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z461,Z4931,Z461,Z461⟩,⟨Z1447,(R (R Z5605 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2407,Z7460,Z2407,Z2407⟩,Z3524⟩,⟨⟨(R u7 Z714 7),(R Z5090 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u100 100),(R Z5687 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2632,Z3762⟩,⟨⟨(R Z969 u67 67),Z5274,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1995 7),Z6175,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2852,(R Z4469 u100 100)⟩⟩,⟨⟨⟨Z295,(R (R Z4846 u76 76) u100 100),Z295,Z295⟩,⟨Z1235,(R (R Z5514 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2224,Z7147,Z2224,Z2224⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z515,Z4969,Z515,Z515⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5624 u32 32) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2449 u79 79),Z7601,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3609⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R Z5127 u100 100),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1820,Z5713,Z1820,Z1820⟩,Z2656,Z3806⟩,⟨⟨Z1032,(R (R (R Z5340 u32 32) u96 96) u100 100),Z1032,Z1032⟩,⟨Z2041,Z6885,Z2041,Z2041⟩,Z2877,(R (R (R Z4755 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4784 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),Z5370,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2086 57),Z6918,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4873 u76 76),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u94 Z1320 94),Z5550,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2253,Z7264,Z2253,Z2253⟩,Z3427⟩,⟨⟨Z621,Z5002,Z621,Z621⟩,⟨(R u1 Z1666 1),(R (R Z5651 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2505 u128 128),Z7777,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3677⟩,⟨⟨Z879,Z5200,Z879,Z879⟩,⟨Z1919,Z5785,Z1919,Z1919⟩,Z2758,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4812 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),Z5403,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2159 u46 46),Z6975,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z422 65),Z4904,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u92 92),(R (R (R Z5591 u32 32) u96 96) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2332,Z7366,Z2332,Z2332⟩,Z3498⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5064,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1726,(R Z5672 u100 100),Z1726,Z1726⟩,Z2556,Z3729⟩,⟨⟨Z926,(R (R Z5244 u32 32) u96 96),Z926,Z926⟩,⟨(R Z1973 u118 118),Z5844,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u62 Z2790 62),(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1205,(R Z5447 u100 100),Z1205,Z1205⟩,⟨Z2196,Z7073,Z2196,Z2196⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z486,(R Z4940 u100 100),Z486,Z486⟩,⟨(R Z1470 u30 30),(R (R Z5610 u32 32) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2425,Z7505,Z2425,Z2425⟩,Z3546⟩,⟨⟨(R u7 Z722 7),Z5114,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z5693 u100 100),Z1765,Z1765⟩,(R Z2638 u52 52),Z3778⟩,⟨⟨(R u28 Z975 28),Z5292,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2010 71),Z6321,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2856,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4852 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1265 121),(R (R Z5518 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2233,Z7173,Z2233,Z2233⟩,Z3318⟩,⟨⟨Z535,(R (R Z4981 u32 32) u96 96),Z535,Z535⟩,⟨Z1553,(R (R Z5629 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2453 u79 79),Z7614,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3620⟩,⟨⟨(R u1 Z817 1),(R Z5132 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1842 u4 4) u52 52),Z5732,(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,Z2665,Z3825⟩,⟨⟨Z1053,(R (R Z5344 u32 32) u96 96),Z1053,Z1053⟩,⟨Z2049,Z6889,Z2049,Z2049⟩,(R (R Z2899 u52 52) u64 64),(R Z4761 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1072,(R (R Z5349 u32 32) u96 96),Z1072,Z1072⟩,⟨Z2058,Z6895,Z2058,Z2058⟩,(R u116 Z2911 116)⟩,⟨⟨(R u71 Z321 71),(R Z4861 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z5526 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,Z7204,Z2238,Z2238⟩,Z3373⟩,⟨⟨(R u28 Z549 28),(R (R Z4986 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1579,(R (R Z5635 u32 32) u96 96),Z1579,Z1579⟩,⟨Z2472,Z7659,Z2472,Z2472⟩,Z3649⟩,⟨⟨(R u65 Z847 65),Z5150,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5751,Z1893,Z1893⟩,(R u124 (R u116 Z2703 116) 124),Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4790 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1125 u118 118),Z5382,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2117 121),Z6925,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4882 u76 76),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u28 Z1347 28),Z5569,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2269,Z7277,Z2269,Z2269⟩,Z3447⟩,⟨⟨Z644,Z5016,Z644,Z644⟩,⟨(R u65 Z1695 65),(R Z5657 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),Z7791,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3707⟩,⟨⟨Z897,(R (R Z5222 u32 32) u96 96),Z897,Z897⟩,⟨Z1924,Z5799,Z1924,Z1924⟩,(R (R Z2769 u118 118) u125 125),Z3877⟩⟩,⟨⟨⟨(R u68 Z179 68),(R Z4818 u76 76),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u71 Z1167 71),(R (R Z5432 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,Z7008,Z2166,Z2166⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z431 65),Z4910,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1396 28),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7425,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3506⟩,⟨⟨(R u94 Z686 94),Z5077,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1746,(R Z5679 u100 100),Z1746,Z1746⟩,Z2585,Z3750⟩,⟨⟨Z945,(R Z5254 u100 100),Z945,Z945⟩,⟨(R u7 Z1981 7),Z5861,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2830,(R (R (R Z4424 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨Z268,(R (R Z4838 u76 76) u100 100),Z268,Z268⟩,⟨Z1220,Z5458,Z1220,Z1220⟩,⟨Z2213,Z7084,Z2213,Z2213⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z492 u76 76),(R (R Z4953 u32 32) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1485,(R (R Z5616 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2430,Z7535,Z2430,Z2430⟩,Z3568⟩,⟨⟨Z773,(R (R Z5119 u32 32) u96 96),Z773,Z773⟩,⟨Z1802,(R Z5699 u100 100),Z1802,Z1802⟩,(R u116 Z2645 116),Z3786⟩,⟨⟨(R u68 Z1002 68),(R (R Z5314 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u71 Z2019 71),Z6337,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2866,(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4775 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R Z5354 u100 100),Z1076,Z1076⟩,⟨Z2072,Z6900,Z2072,Z2072⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z332 71),(R Z4865 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1282,Z5532,Z1282,Z1282⟩,⟨Z2242,Z7227,Z2242,Z2242⟩,Z3386⟩,⟨⟨(R u28 Z558 28),(R Z4991 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5640 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2485,Z7704,Z2485,Z2485⟩,Z3656⟩,⟨⟨(R u65 Z854 65),Z5171,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z5771,Z1899,Z1899⟩,(R u116 (R Z2715 u100 100) 116),Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4796 u76 76),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1137 7),Z5387,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z6933,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z387,(R Z4889 u76 76),Z387,Z387⟩,⟨Z1359,Z5576,Z1359,Z1359⟩,⟨(R (R Z2290 u76 76) u100 100),Z7298,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3458⟩,⟨⟨Z650,Z5026,Z650,Z650⟩,⟨(R u65 Z1703 65),(R Z5663 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z7826,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩,⟨⟨Z909,Z5234,Z909,Z909⟩,⟨Z1937,Z5820,Z1937,Z1937⟩,(R u62 Z2777 62),Z3881⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u100 100),(R Z4823 u76 76),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u100 100)⟩,⟨(R u71 Z1174 71),(R (R Z5436 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7055,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨Z453,(R (R Z4924 u32 32) u96 96),Z453,Z453⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5601 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2402,Z7456,Z2402,Z2402⟩,Z3519⟩,⟨⟨(R u7 Z707 7),Z5083,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,(R Z5683 u100 100),Z1758,Z1758⟩,(R u116 Z2602 116),Z3758⟩,⟨⟨(R Z966 u67 67),Z5264,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u7 Z1990 7),Z6067,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2849,(R (R Z4443 u32 32) u96 96)⟩⟩,⟨⟨⟨Z291,(R (R Z4843 u76 76) u100 100),Z291,Z291⟩,⟨(R Z1230 u96 96),(R (R Z5511 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2220,Z7137,Z2220,Z2220⟩,Z3255⟩,⟨⟨Z499,Z4961,Z499,Z499⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5620 u32 32) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2439,Z7572,Z2439,Z2439⟩,Z3589⟩,⟨⟨Z799,(R (R Z5123 u32 32) u96 96),Z799,Z799⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5706 u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2651,Z3801⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),Z5330,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z2030,Z6649,Z2030,Z2030⟩,Z2874,(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4779 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z5360 u100 100),Z1088,Z1088⟩,⟨(R Z2081 u100 100),Z6909,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z342 7),(R Z4870 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1302 28),Z5543,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2247,Z7260,Z2247,Z2247⟩,Z3422⟩,⟨⟨Z609,(R Z4997 u100 100),Z609,Z609⟩,⟨(R Z1605 u79 79),(R (R Z5646 u32 32) u96 96),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7771,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3666⟩,⟨⟨Z871,(R Z5196 u100 100),Z871,Z871⟩,⟨Z1905,Z5780,Z1905,Z1905⟩,Z2741,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4803 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),Z5392,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z6941,Z2136,Z2136⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z415 65),(R Z4895 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1385,Z1385⟩,⟨(R Z2316 u46 46),Z7309,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3472⟩,⟨⟨Z654,(R (R Z5060 u32 32) u96 96),Z654,Z654⟩,⟨Z1715,(R Z5668 u100 100),Z1715,Z1715⟩,(R u121 Z2548 121),Z3719⟩,⟨⟨Z915,(R (R Z5240 u32 32) u96 96),Z915,Z915⟩,⟨(R Z1950 u46 46),Z5836,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u62 Z2786 62),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4829 u32 32) u76 76) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1195,(R (R Z5440 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2190,Z7063,Z2190,Z2190⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z473,Z4934,Z473,Z473⟩,⟨Z1461,(R (R Z5607 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2413,Z7469,Z2413,Z2413⟩,Z3531⟩,⟨⟨(R u7 Z716 7),(R (R Z5102 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),(R Z5688 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2634 u52 52),Z3763⟩,⟨⟨Z970,Z5286,Z970,Z970⟩,⟨(R u7 Z1996 7),Z6215,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2853,(R Z4487 u100 100)⟩⟩,⟨⟨⟨Z297,(R (R Z4848 u76 76) u100 100),Z297,Z297⟩,⟨(R u57 Z1239 57),(R (R Z5515 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,Z7153,Z2225,Z2225⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z517,Z4978,Z517,Z517⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5625 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2450 u79 79),Z7602,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3610⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5128 u100 100),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1823,Z5714,Z1823,Z1823⟩,Z2657,Z3822⟩,⟨⟨Z1044,(R (R Z5341 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2042,Z6886,Z2042,Z2042⟩,Z2878,(R (R Z4756 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4785 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1107 94),Z5376,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u57 Z2089 57),Z6919,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z362 71),(R Z4875 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1331 94),Z5560,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2255,Z7266,Z2255,Z2255⟩,Z3428⟩,⟨⟨Z625,Z5006,Z625,Z625⟩,⟨(R u1 Z1672 1),(R Z5653 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7778,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3689⟩,⟨⟨Z882,Z5203,Z882,Z882⟩,⟨Z1920,Z5787,Z1920,Z1920⟩,Z2761,Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4813 u32 32) u76 76) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),(R (R Z5418 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2160,Z6976,Z2160,Z2160⟩,(R u124 (R u121 Z3045 121) 124)⟩,⟨⟨(R u65 Z424 65),Z4906,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u92 92),(R (R (R Z5592 u32 32) u96 96) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2334,Z7382,Z2334,Z2334⟩,Z3500⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5068,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,(R Z5673 u100 100),Z1729,Z1729⟩,Z2560,Z3733⟩,⟨⟨Z938,(R (R Z5246 u32 32) u96 96),Z938,Z938⟩,⟨(R (R Z1974 u110 110) u118 118),Z5846,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u62 Z2792 62),(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4833 u32 32) u76 76) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1206 u32 32),(R Z5448 u100 100),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2198,Z7074,Z2198,Z2198⟩,(R u62 Z3181 62)⟩,⟨⟨(R Z487 u76 76),Z4946,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1472 u30 30),(R (R Z5611 u32 32) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2426,Z7513,Z2426,Z2426⟩,Z3547⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5115 u32 32) u96 96) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,(R Z5694 u100 100),Z1773,Z1773⟩,(R u116 Z2640 116),Z3780⟩,⟨⟨(R u28 Z981 28),Z5295,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2012 71),Z6323,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2859,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4853 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1268 121),(R (R Z5520 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2234,Z7179,Z2234,Z2234⟩,Z3319⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4982 u32 32) u96 96),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1566,(R (R Z5631 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2454,Z7634,Z2454,Z2454⟩,Z3635⟩,⟨⟨(R u1 Z823 1),(R Z5133 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1843 u4 4) u52 52),Z5739,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,(R u124 (R u116 Z2694 116) 124),Z3826⟩,⟨⟨Z1056,(R (R Z5345 u32 32) u96 96),Z1056,Z1056⟩,⟨Z2052,Z6890,Z2052,Z2052⟩,(R (R Z2900 u52 52) u64 64),(R Z4763 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26524 ok26524)
