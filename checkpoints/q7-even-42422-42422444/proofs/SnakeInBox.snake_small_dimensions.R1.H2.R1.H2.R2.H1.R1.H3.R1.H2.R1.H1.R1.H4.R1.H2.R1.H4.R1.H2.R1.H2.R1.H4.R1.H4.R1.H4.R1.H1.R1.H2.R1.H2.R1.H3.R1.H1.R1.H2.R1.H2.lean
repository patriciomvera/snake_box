import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s24467 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136348770959424) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 9150566939844758159404) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713566560397) (lf 1144046255204073544) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175186096) (lf 7010438369321756573716) (lf 16175186096) (lf 16175186096))) (node (node (lf 1663115) (lf 810733699129049116) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 8486529193584326639668) (lf 11879702699) (lf 11879702699)) (node (lf 14564384919) (lf 9150621006130030886998) (lf 14564384919) (lf 14564384919)) (node (lf 3260711) (lf 8781623039076013375510) (lf 3260711) (lf 3260711))) (node (node (lf 810733704834072708) (lf 8634031075386093895708) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532521) (lf 8855473083357955145782) (lf 532521) (lf 532521)) (node (lf 105785658228184424395685918) (lf 7010438362724686807048) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3457383) (lf 8781415882289246978086) (lf 3457383) (lf 3457383))) (node (node (lf 53328528777233) (lf 1080956277062369320) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026937276495052932) (lf 1144031961552699456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454227529) (lf 7674755336560062316552) (lf 62129454227529) (lf 62129454227529)) (node (lf 1116987274916986924) (lf 1071964470836527172) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1335431) (lf 981902375571374166) (lf 1335431) (lf 1335431)) (node (lf 96768366002340) (lf 9150404814656219037748) (lf 96768366002340) (lf 96768366002340)) (node (lf 7449862223) (lf 8855419052257054507084) (lf 7449862223) (lf 7449862223)) (node (lf 1761463) (lf 7231979442191768993812) (lf 1761463) (lf 1761463))) (node (node (lf 647185) (lf 7896026204447548293148) (lf 647185) (lf 647185)) (node (lf 91880723694654925561987088) (lf 100060390490166) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769429) (lf 9372063002007264231514) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391803) (lf 8781541976481743814682) (lf 3391803) (lf 3391803))) (node (node (lf 729111) (lf 8634085118581622439964) (lf 729111) (lf 729111)) (node (lf 1482925) (lf 954865381221662778) (lf 1482925) (lf 1482925)) (node (lf 53332690018385) (lf 7969714090555602108424) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408241) (lf 7010555475006696325162) (lf 3408241) (lf 3408241))) (node (node (lf 11476983971) (lf 8265123222106065813544) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 1144039658134208576) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098570) (lf 6493920523659648335884) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1035926879402246196) (lf 1071971067906293840) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 10000343173) (lf 1080989264223535204) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 1116991671687970868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553901350691461298454544) (lf 9150548947436481200212) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3187075) (lf 8781343815899115896854) (lf 3187075) (lf 3187075))) (node (node (lf 3288473613) (lf 954848888547180572) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1026920777310076982) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007638) (lf 9150639028225121796196) (lf 136354476007638) (lf 136354476007638)) (node (lf 3490121) (lf 7969849211738563002400) (lf 3490121) (lf 3490121))) (node (node (lf 8043618171440365453450) (lf 9150359772062875484200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139650796044462) (lf 9372062984415078187066) (lf 139650796044462) (lf 139650796044462)) (node (lf 1603338648727339044) (lf 8781397851398063046664) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3383707) (lf 7453340386469849055280) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 9150395803058917769260) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333810761) (lf 1080976068271767624) (lf 57730333810761) (lf 57730333810761)) (node (lf 110620845065368920025317422) (lf 7305604284502109274124) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1026920779659116598))) (node (node (node (lf 1630343) (lf 6715371533333206204444) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 8855392017465150701620) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 8855491114249139077204) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 7453340372176197894166) (lf 3326223) (lf 3326223))) (node (node (lf 14027202705) (lf 1116978477548503068) (lf 14027202705) (lf 14027202705)) (node (lf 4362526773) (lf 8855392018564662329398) (lf 4362526773) (lf 4362526773)) (node (lf 745501) (lf 7010393326728413020168) (lf 745501) (lf 745501)) (node (lf 3473751) (lf 747687705076613156) (lf 3473751) (lf 3473751))) (node (node (lf 10805813389) (lf 9150404808059149271080) (lf 10805813389) (lf 10805813389)) (node (lf 55530236715075) (lf 1053954470104891456) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208364209916567142438) (lf 7453340364479616499720) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 819747500486737960) (lf 8191291221909447508030) (lf 819747500486737960) (lf 819747500486737960))) (node (node (lf 100616656707747) (lf 1144008871808335916) (lf 100616656707747) (lf 100616656707747)) (node (lf 129207314784459) (lf 1117010363385823304) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372026984762366017742) (lf 7969759128750899150860) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1116994971498381370)))) (node (node (node (node (lf 286731) (lf 117656804573256) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 9372062976718496792620) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362968260748) (lf 8265096220299510841420) (lf 114362968260748) (lf 114362968260748)) (node (lf 811091) (lf 675621314945531924) (lf 811091) (lf 811091))) (node (node (lf 81000834017453136398098442) (lf 8043591149838238384156) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 9150620987438333214772) (lf 11745452199) (lf 11745452199)) (node (lf 14430036119) (lf 9372062999808240975958) (lf 14430036119) (lf 14430036119)) (node (lf 3309867) (lf 7010483408616565243930) (lf 3309867) (lf 3309867))) (node (node (lf 954862087519248516) (lf 8043744272225569259548) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1531963) (lf 9150666024534118629430) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 7674521149379438624776) (lf 140202833862875) (lf 140202833862875)) (node (lf 3342697) (lf 7305766428382346068006) (lf 3342697) (lf 3342697))) (node (node (lf 123705863938193) (lf 1026913080728682536) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 1053962166686400576) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 936823496263729160) (lf 66528037642313) (lf 66528037642313)) (node (lf 837768496066019380) (lf 8191291226307494019142) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 1597579) (lf 1117010364661170262) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 8264979113515059462196) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 9371954907919625748556) (lf 16040730831) (lf 16040730831)) (node (lf 206716307046488) (lf 8781505944386189901844) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1187979) (lf 8486322014807327686684) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 981884780365217846) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901717) (lf 8855473106447699329120) (lf 8120901717) (lf 8120901717)) (node (lf 3277119) (lf 7010510433512864399392) (lf 3277119) (lf 3277119))) (node (node (lf 270345) (lf 8486529180390187106332) (lf 270345) (lf 270345)) (node (lf 1564735) (lf 9371864826031473524794) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 6493992579054663139336) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424627) (lf 7231979454286396899370) (lf 3424627) (lf 3424627))) (node (node (lf 55528357437477) (lf 8486529186987256873000) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852103) (lf 1144040757645852736) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973834954) (lf 7453151215494289850380) (lf 15973834954) (lf 15973834954)) (node (lf 1116991672695062580) (lf 1071978764487688286) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 11074117765) (lf 1080990363735162982) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 1008905279020531764) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353741) (lf 8412724220483030745172) (lf 132506252353741) (lf 132506252353741)) (node (lf 3318163) (lf 8191075027137100775446) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 1026906483658850332) (lf 3288604689) (lf 3288604689)) (node (lf 12148056213) (lf 1144014369366540342) (lf 12148056213) (lf 12148056213)) (node (lf 6376087579) (lf 8855491124144743727206) (lf 6376087579) (lf 6376087579)) (node (lf 3260747) (lf 7674737335355692335136) (lf 3260747) (lf 3260747))) (node (node (lf 18143888236557) (lf 7822230227550390878248) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 123151745351744) (lf 4362592289) (lf 4362592289)) (node (lf 1876132) (lf 7305676339897124077576) (lf 1876132) (lf 1876132)) (node (lf 3506559) (lf 972874283515314224) (lf 3506559) (lf 3506559))) (node (node (lf 6641602578041397330052) (lf 7822239236948668891180) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135754527527676485877828) (lf 981901273039798344) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203907735787) (lf 6272613637970259607564) (lf 140203907735787) (lf 140203907735787)) (lf 1080963975456096310))) (node (node (node (lf 79174032212100) (lf 8264898035527627112476) (lf 79174032212100) (lf 79174032212100)) (node (lf 792728653582860428) (lf 8265105214304626065460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14497259668) (lf 9372026969911710318676) (lf 14497259668) (lf 14497259668)) (node (lf 3162395) (lf 855766399552307222) (lf 3162395) (lf 3162395))) (node (node (lf 10403094675) (lf 8265060165114212745244) (lf 10403094675) (lf 10403094675)) (node (lf 4362526761) (lf 9371909859828724056118) (lf 4362526761) (lf 4362526761)) (node (lf 696397) (lf 7674476113383164837896) (lf 696397) (lf 696397)) (node (lf 3318163) (lf 7010555471708161441828) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 8264979106917989695528) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 981901273039798336) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857387475110) (lf 8781505937789120135176) (lf 130857387475110) (lf 130857387475110)) (node (lf 92368037019688) (lf 972881980096708670) (lf 92368037019688) (lf 92368037019688))) (node (node (lf 127005875314855) (lf 7822338316140471222316) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314768067) (lf 1035953265466703944) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372026984762097385646) (lf 792710507210866700) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 116557292929088)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950724382792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 7822239241346715402292) (lf 7046832169) (lf 7046832169)) (node (lf 5436465227) (lf 9150539935839179931724) (lf 5436465227) (lf 5436465227)) (node (lf 2040039) (lf 7305604288900155785236) (lf 2040039) (lf 2040039))) (node (node (lf 112711552966797) (lf 8633886960198017777692) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 837769591081353270) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 9150593986731289870426) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211569) (lf 7305658335394219212826) (lf 3211569) (lf 3211569))) (node (node (lf 118209782145171) (lf 8265123215508996046876) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 918836583665762362) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202699612367) (lf 5903651732698609958920) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457387) (lf 855775195645329446) (lf 3457387) (lf 3457387))) (node (node (lf 123156108116112) (lf 7822338313941447966760) (lf 123156108116112) (lf 123156108116112)) (node (lf 98531217821735768226848774) (lf 1053965465221333056) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751488355205487820872) (lf 999873891047030792) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 98965375221812) (lf 8781623065464292442182) (lf 98965375221812) (lf 98965375221812)))) (node (node (node (lf 7158066364012550996100) (lf 1080983766665396314) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 954862082686713908) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 9150666036628746534988) (lf 14966972615) (lf 14966972615)) (node (lf 210015244632158) (lf 936830093333495828) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 1433739) (lf 837755296893321244) (lf 1433739) (lf 1433739)) (node (lf 132503030800529) (lf 1053942375476887606) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120901705) (lf 9150639026026098540640) (lf 8120901705) (lf 8120901705)) (node (lf 3195205) (lf 7305676353091263610912) (lf 3195205) (lf 3195205))) (node (node (lf 50031738724379) (lf 9150620974244193681436) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956063) (lf 9371900854828492554298) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976446263456) (lf 6272640657369000624136) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408249) (lf 8781505956480817807402) (lf 3408249) (lf 3408249))) (node (node (lf 88255274378863047984037892) (lf 9150620980841263448104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 1117024657037197376) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857655943338) (lf 666609717644263436) (lf 130857655943338) (lf 130857655943338)) (lf 837769595577647158))) (node (node (node (lf 13221798021) (lf 1080992562758418538) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 8265060178308352278580) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670284) (lf 9150593983432754987092) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3293449) (lf 7305658333195195957270) (lf 3293449) (lf 3293449))) (node (node (lf 10805715085) (lf 1116978477548437532) (lf 10805715085) (lf 10805715085)) (node (lf 4228309015) (lf 8412634131997808754742) (lf 4228309015) (lf 4228309015)) (node (lf 14899962058) (lf 9150666053121420951658) (lf 14899962058) (lf 14899962058)) (node (lf 3211601) (lf 8781541979780278698016) (lf 3211601) (lf 3211601))) (node (node (lf 1946329101) (lf 6863008542915004121128) (lf 1946329101) (lf 1946329101)) (node (lf 4765294659) (lf 136347495497792) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 765686710423339016) (lf 1892455) (lf 1892455)) (node (lf 85771235688476) (lf 7969876249829001691198) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 1368103) (lf 9150422824656682041388) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1053958868151468104) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058063) (lf 7010501415318493364236) (lf 132507192058063) (lf 132507192058063)) (lf 1144014370239397942))) (node (node (node (lf 1138699) (lf 6641602571436743295004) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 9150566944242804670516) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 8855419057754612645974) (lf 48934106488855) (lf 48934106488855)) (node (lf 3391773) (lf 7674728322658879438870) (lf 3391773) (lf 3391773))) (node (node (lf 3557007381) (lf 8855355975473992138780) (lf 3557007381) (lf 3557007381)) (node (lf 8120623145) (lf 8634085132875273601078) (lf 8120623145) (lf 8120623145)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911)) (node (lf 3391845) (lf 7231979450987862016036) (lf 3391845) (lf 3391845))) (node (node (lf 6375596059) (lf 918826688061112360) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 1053958868151468096) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498665) (lf 7969876220142187741192) (lf 57731273498665) (lf 57731273498665)) (node (lf 1116985075893731368) (lf 1071961172301643838) (lf 1116985075893731368) (lf 1116985075893731368))) (node (node (lf 8486322021408760414342) (lf 8043735273822407524396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634058123378647646346) (lf 1053968763756265544) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856913457) (lf 8781505939988143390732) (lf 62129856913457) (lf 62129856913457)) (lf 123154362794048)))) (node (node (node (node (lf 1335429) (lf 963882479503720524) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 8412535051706494795828) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214727) (lf 8265123241897275113548) (lf 5302214727) (lf 5302214727)) (node (lf 2089175) (lf 7010483405318030360596) (lf 2089175) (lf 2089175))) (node (node (lf 7527046286980976582794) (lf 819740898383806492) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62125695672361) (lf 8412553067204515938358) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882121) (lf 9150621008329054142554) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326257) (lf 8781442897289941483546) (lf 3326257) (lf 3326257))) (node (node (lf 117659959222406) (lf 9150566931048665137180) (lf 117659959222406) (lf 117659959222406)) (node (lf 104466155389082) (lf 1026922976333267002) (lf 104466155389082) (lf 104466155389082)) (node (lf 1144037465621446862) (lf 7010483398720960593928) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3285391) (lf 8191327237512327004198) (lf 3285391) (lf 3285391))) (node (node (lf 2885984291) (lf 8486457129393218813992) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 1035953265466703936) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807751488355205487591464) (lf 5903624713299868942348) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 963869285632622644) (lf 8191327257303536304202) (lf 963869285632622644) (lf 963869285632622644)))) (node (node (node (lf 4630585349) (lf 1117015861950873696) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1026919677798383668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 8412679184486756958292) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718431) (lf 5903651740395191353366) (lf 17114718431) (lf 17114718431))) (node (node (lf 1695919) (lf 9150422815860589019164) (lf 1695919) (lf 1695919)) (node (lf 1080961229026295952) (lf 918834384642572342) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1117015867454570708) (lf 9372063005305799114848) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227975) (lf 8781442900588476366880) (lf 3227975) (lf 3227975))) (node (node (lf 120409073885339) (lf 9372062967922403770396) (lf 120409073885339) (lf 120409073885339)) (node (lf 96114251522628260181950494) (lf 9371972912422530613306) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181492323) (lf 7453232278088559411208) (lf 7181492323) (lf 7181492323)) (node (lf 3187075) (lf 8191327239711350259754) (lf 3187075) (lf 3187075))) (node (node (lf 125906229436579) (lf 810742495222071340) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 981896874993221704) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574823) (lf 7674521151578461880332) (lf 69826572574823) (lf 69826572574823)) (lf 954863185621057590))) (node (node (node (lf 581639) (lf 1144050653854679160) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 8265096207105371308084) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080987069898653840) (lf 8634112170965712289876) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3211535) (lf 7969759134248457289750) (lf 3211535) (lf 3211535))) (node (node (lf 11879456905) (lf 963856087936204828) (lf 11879456905) (lf 11879456905)) (node (lf 12819292327) (lf 8265096208204882935862) (lf 12819292327) (lf 12819292327)) (node (lf 122060489179290) (lf 5682227753418909384712) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391829) (lf 8191327234213792120864) (lf 3391829) (lf 3391829))) (node (node (lf 10537361557) (lf 8264961092519480180776) (lf 10537361557) (lf 10537361557)) (node (lf 13624713411) (lf 981896874993221696) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 792708308187611144) (lf 61029808136231) (lf 61029808136231)) (node (lf 1080949681804935196) (lf 7969885257028256448574) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 88859811120682653817520134) (lf 954857684640202796) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416455883) (lf 981902372551442504) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485287) (lf 747674510937079820) (lf 140203773485287) (lf 140203773485287)) (lf 1026922978950807610))) (node (node (node (lf 614411) (lf 8412490002516081475612) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 8634085131775761973300) (lf 7449468971) (lf 7449468971)) (node (lf 12617996333166656798742) (lf 8855446079352376918102) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3309861) (lf 8781541974282720559126) (lf 3309861) (lf 3309861))) (node (node (lf 117110136283283) (lf 8043735265026314502172) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705077) (lf 8855464076158700388406) (lf 8120705077) (lf 8120705077)) (node (lf 69825498701855) (lf 7969660047360073564168) (lf 69825498701855) (lf 69825498701855)) (node (lf 3539301) (lf 972867686445547556) (lf 3539301) (lf 3539301))) (node (node (lf 1318945) (lf 1008898681950699560) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 981902372551442496) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 7969885227341442498568) (lf 66527500755017) (lf 66527500755017)) (node (lf 94567328645164) (lf 7969930296323065118788) (lf 94567328645164) (lf 94567328645164))) (node (node (lf 26940786663461) (lf 9150539918246993887276) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 1080992560946430024) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138928) (lf 8781559983183671934988) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 128651921014848))))) (node (node (node (node (node (lf 286725) (lf 139647037456448) (lf 286725) (lf 286725)) (node (lf 2751782921) (lf 9150611975841031946284) (lf 2751782921) (lf 2751782921)) (node (lf 114912724033677) (lf 1144050653250650184) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124760752) (lf 7305586274501646270484) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1155085) (lf 810733699665920028) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 8855464075059188760628) (lf 11879702695) (lf 11879702695)) (node (lf 14967038151) (lf 9371981935014948159574) (lf 14967038151) (lf 14967038151)) (node (lf 3309863) (lf 1071939182069088278) (lf 3309863) (lf 3309863))) (node (node (lf 954848892909928580) (lf 8855392004271011168284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705065) (lf 9150620988537844842550) (lf 8120705065) (lf 8120705065)) (node (lf 105785658223678075989245982) (lf 7231799291609604079624) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178857) (lf 7969786164642314584102) (lf 3178857) (lf 3178857))) (node (node (lf 53330676293661) (lf 1116985074618204200) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 1008926169741606976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738633) (lf 909801898499457032) (lf 66527500738633) (lf 66527500738633)) (node (lf 1144008872681259052) (lf 909835983359918150) (lf 1144008872681259052) (lf 1144008872681259052)))) (node (node (node (lf 1597575) (lf 1026938371845161046) (lf 1597575) (lf 1597575)) (node (lf 92919873962120) (lf 9371765743541136310324) (lf 92919873962120) (lf 92919873962120)) (node (lf 14027448523) (lf 9150566957436944203852) (lf 14027448523) (lf 14027448523)) (node (lf 1144050660230742198) (lf 7969849205141493235732) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 385055) (lf 8043600157037493141532) (lf 385055) (lf 385055)) (node (lf 91882494649641645491191848) (lf 918834384642506806) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6510288981) (lf 8486529217773582450784) (lf 6510288981) (lf 6510288981)) (node (lf 3473723) (lf 8781559990880253329434) (lf 3473723) (lf 3473723))) (node (node (lf 270357) (lf 8855446047466539712540) (lf 270357) (lf 270357)) (node (lf 1482909) (lf 1144016568389795898) (lf 1482909) (lf 1482909)) (node (lf 123710025179345) (lf 8191075019440519381000) (lf 123710025179345) (lf 123710025179345)) (node (lf 3441009) (lf 7969786166841337839658) (lf 3441009) (lf 3441009))) (node (node (lf 93469629776035) (lf 9150566937645734903848) (lf 93469629776035) (lf 93469629776035)) (node (lf 48933166964805) (lf 1053968763756265536) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098538) (lf 7010429357724455305228) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1035926879670681652) (lf 999917871512141912) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 11074084997) (lf 1117018061242564708) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 1144013269854847028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573325) (lf 9371909876321398472788) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 7010483406417541988374) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 963856087936139292) (lf 2214731785) (lf 2214731785)) (node (lf 1482805) (lf 1035927976699035702) (lf 1482805) (lf 1482805)) (node (lf 136354476007636) (lf 9371999957110039068772) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162443) (lf 8191210140623480274976) (lf 3162443) (lf 3162443))) (node (node (lf 981886983751221386) (lf 6715425583125804515368) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139650796011694) (lf 112155286896704) (lf 139650796011694) (lf 139650796011694)) (node (lf 1603336999258325028) (lf 6494019600652427411464) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408255) (lf 7969849220534656024624) (lf 3408255) (lf 3408255))) (node (node (lf 125905424130181) (lf 6863008545114027376684) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933703852041) (lf 1117004865827602504) (lf 48933703852041) (lf 48933703852041)) (node (lf 110621361578709332299202606) (lf 7969687071156861091852) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1035927978913873974))) (node (node (node (lf 1122313) (lf 756690503600504860) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 9150539922645040398388) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544182333624451366932) (lf 9150639019429028773972) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227927) (lf 7674701301061115166742) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 1144000075715379228) (lf 1204243) (lf 1204243)) (node (lf 3691421737) (lf 9150539923744552026166) (lf 3691421737) (lf 3691421737)) (node (lf 794709) (lf 7231754255613330292744) (lf 794709) (lf 794709)) (node (lf 3490135) (lf 7010528450110397169700) (lf 3490135) (lf 3490135))) (node (node (lf 720662262378037388) (lf 9371765736944066543656) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412161093) (lf 1117004865827602496) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 7674701293364533772296) (lf 16040911047) (lf 16040911047)) (node (lf 837761898996252712) (lf 936853183077679166) (lf 837761898996252712) (lf 837761898996252712))) (node (node (lf 127004935774371) (lf 954857684640268332) (lf 127004935774371) (lf 127004935774371)) (node (lf 120410416439491) (lf 1035947767908483144) (lf 120410416439491) (lf 120410416439491)) (node (lf 9372026984762366017710) (lf 765688909446594572) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 1144016569262653498)))) (node (node (node (node (lf 548875) (lf 119856096297032) (lf 548875) (lf 548875)) (node (lf 2751766537) (lf 819754092523339828) (lf 2751766537) (lf 2751766537)) (node (lf 112713499443340) (lf 8412670172889455689804) (lf 112713499443340) (lf 112713499443340)) (node (lf 811059) (lf 6125012668180596998164) (lf 811059) (lf 811059))) (node (node (lf 112710479126669) (lf 8264952078723155656732) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 9150639001836842729524) (lf 12819226795) (lf 12819226795)) (node (lf 999917878962077846) (lf 8412724223781565628506) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3375405) (lf 7305631313796454940698) (lf 3375405) (lf 3375405))) (node (node (lf 1237015) (lf 8412679153700431380508) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 9372026953419035902006) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162959) (lf 7969669054559328321544) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359083) (lf 7453340380972290916390) (lf 3359083) (lf 3359083))) (node (node (lf 10805805200) (lf 1035920280117641256) (lf 10805805200) (lf 10805805200)) (node (lf 98530627489893313900199942) (lf 1117012562409111616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 8191327221019652587528) (lf 66528037642281) (lf 66528037642281)) (node (lf 98965106720820) (lf 936857581124190278) (lf 98965106720820) (lf 98965106720820)))) (node (node (node (lf 1335443) (lf 1144031962157006934) (lf 1335443) (lf 1335443)) (node (lf 32438747504683) (lf 9150422829054728552500) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198023) (lf 8486529206778466173004) (lf 13893198023) (lf 13893198023)) (node (lf 2040024) (lf 882786897804951572) (lf 2040024) (lf 2040024))) (node (node (lf 1187975) (lf 8633895967397272535068) (lf 1187975) (lf 1187975)) (node (lf 132503030849705) (lf 1008906378532094006) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769417) (lf 9150621011627589025888) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309887) (lf 7305658338692754096160) (lf 3309887) (lf 3309887))) (node (node (lf 729121) (lf 9150611967044938924060) (lf 729121) (lf 729121)) (node (lf 35738356244535) (lf 7896161328929044070458) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958062288) (lf 7010501413119470108680) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506547) (lf 7305766430581369323562) (lf 3506547) (lf 3506547))) (node (node (lf 55528894308389) (lf 8855464068462118993960) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874311) (lf 1080992560946430016) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973834922) (lf 7674512144379207122956) (lf 15973834922) (lf 15973834922)) (lf 1116991672963498036))) (node (node (node (lf 13221601413) (lf 1117019160485757030) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1116991671688036404) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 8486511196778003169364) (lf 123709085556881) (lf 123709085556881)) (node (lf 3482023) (lf 720658410730946582) (lf 3482023) (lf 3482023))) (node (node (lf 5436088337) (lf 1035913683047809052) (lf 5436088337) (lf 5436088337)) (node (lf 12148048020) (lf 7822338321638029361206) (lf 12148048020) (lf 12148048020)) (node (lf 6107521051) (lf 9150639029324633423974) (lf 6107521051) (lf 6107521051)) (node (lf 3293515) (lf 7969885240535582031904) (lf 3293515) (lf 3293515))) (node (node (lf 15944730714125) (lf 8412526037910170271784) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 125351037042752) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369535652) (lf 7453250292487068925960) (lf 15369535652) (lf 15369535652)) (node (lf 3539327) (lf 1071953475720249392) (lf 3539327) (lf 3539327))) (node (node (lf 8412490009117514285188) (lf 8264961094718503436332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527523827993837576) (lf 1008922871206674504) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132507192090831) (lf 7010483400919983849484) (lf 132507192090831) (lf 132507192090831)) (lf 1116992772206690358))) (node (node (node (lf 756683911430455428) (lf 8412471988117571960860) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 9150548929844295155764) (lf 1433647) (lf 1433647)) (node (lf 14295793812) (lf 9372062998708729348180) (lf 14295793812) (lf 14295793812)) (node (lf 3195163) (lf 8781505945485701529622) (lf 3195163) (lf 3195163))) (node (node (lf 10403111059) (lf 8412634117704157593628) (lf 10403111059) (lf 10403111059)) (node (lf 532535) (lf 8265123229802647207990) (lf 532535) (lf 532535)) (node (lf 696349) (lf 630578721601978376) (lf 696349) (lf 696349)) (node (lf 3342687) (lf 7969786163542802956324) (lf 3342687) (lf 3342687))) (node (node (lf 6375612447) (lf 9150422822457658785832) (lf 6375612447) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 1008922871206674496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 7305793433487435923464) (lf 62129454243941) (lf 62129454243941)) (node (lf 963862688562855976) (lf 8781623061066245931070) (lf 963862688562855976) (lf 963862688562855976))) (node (node (lf 100617059360931) (lf 8043699245025388494892) (lf 100617059360931) (lf 100617059360931)) (node (lf 8043708269824413548682) (lf 1080989262411497544) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9372022478413690945710) (lf 8781442889593360089100) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 117656804573248)))) (node (node (node (node (lf 1106053) (lf 136348502523976) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 7896026217641687826484) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465223) (lf 9371900864724097204300) (lf 5436465223) (lf 5436465223)) (node (lf 2040023) (lf 7969687075554907602964) (lf 2040023) (lf 2040023))) (node (node (lf 6346382602072256233604) (lf 9150395794262824747036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 7822257256844736544822) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 9371954915616207143002) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244337) (lf 7010528444612839030810) (lf 3244337) (lf 3244337))) (node (node (lf 100065692762246) (lf 8412697168098940895260) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819325099) (lf 954865381221597242) (lf 12819325099) (lf 12819325099)) (node (lf 1008928926708973774) (lf 6272586614173472079880) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3539307) (lf 7453376409769309945894) (lf 3539307) (lf 3539307))) (node (node (lf 15033704592) (lf 9150503887250951602216) (lf 15033704592) (lf 15033704592)) (node (lf 98531217821735768159698950) (lf 1080987063388209216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487820840) (lf 1071931485487693832) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 918833289358835764) (lf 999907975907491910) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 1089541) (lf 1117012563415990362) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 963869282075672628) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 9372062994310682837068) (lf 16040714439) (lf 16040714439)) (node (lf 210015244632126) (lf 8191327227616722354196) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1695883) (lf 7527109337371195686940) (lf 1695883) (lf 1695883)) (node (lf 797232803100295312) (lf 1080963973643763766) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709622509781) (lf 9371999954911015813216) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227973) (lf 7674638256163890004000) (lf 3227973) (lf 3227973))) (node (node (lf 85232590831888008332066826) (lf 9371981903129110954012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 9371909862027747311674) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709555343520) (lf 6494001586253917896712) (lf 123709555343520) (lf 123709555343520)) (node (lf 3424633) (lf 7453376411968333201450) (lf 3424633) (lf 3424633))) (node (node (lf 88255274414891845003001860) (lf 9150638995239772962856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 1144050653250650176) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999)) (lf 100064618348598))) (node (node (node (lf 73735) (lf 1117021359777448042) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 9150503893848021368884) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322190992) (lf 9371954912317672259668) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326217) (lf 7453232285785140805654) (lf 3326217) (lf 3326217))) (node (node (lf 11879456909) (lf 1144000075715313692) (lf 11879456909) (lf 11879456909)) (node (lf 3691307031) (lf 9371864823832450269238) (lf 3691307031) (lf 3691307031)) (node (lf 14899962010) (lf 9372063010803357253738) (lf 14899962010) (lf 14899962010)) (node (lf 3244369) (lf 7969930276531855818784) (lf 3244369) (lf 3244369))) (node (node (lf 10477894764999764770828) (lf 819747495453573160) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033730115) (lf 139646433034304) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 8781415865796572561416) (lf 61029942616135) (lf 61029942616135)) (node (lf 918820095219302428) (lf 882809987549134910) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 56628540153895) (lf 9371783753541599313964) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 1080980466318344264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058031) (lf 7969732107153134878732) (lf 132507192058031) (lf 132507192058031)) (lf 102263910039610))) (node (node (node (lf 106507) (lf 7527046286976412385308) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 9371927873127721943092) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 9150566962934502342742) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211553) (lf 882787997316579350) (lf 3211553) (lf 3211553))) (node (node (lf 5704491029) (lf 9150503880653881835548) (lf 5704491029) (lf 5704491029)) (node (lf 991287) (lf 8855446061760190873654) (lf 991287) (lf 991287)) (node (lf 53332690034775) (lf 7010429355525432049672) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424613) (lf 7305766427282834440228) (lf 3424613) (lf 3424613))) (node (node (lf 4228112407) (lf 954855485616947240) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 1080980466318344256) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642343) (lf 882780300735184904) (lf 66528037642343) (lf 66528037642343)) (node (lf 1144006673658003496) (lf 7674737355146901635140) (lf 1144006673658003496) (lf 1144006673658003496))) (node (node (lf 8486322024707362447494) (lf 8265096202707324796972) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8634058124478159274122) (lf 1080990361923141704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856716849) (lf 7453367388276404027404) (lf 62129856716849) (lf 62129856716849)) (lf 125353386082368)))) (node (node (node (node (lf 1597573) (lf 981896878281670732) (lf 1597573) (lf 1597573)) (node (lf 97318121824393) (lf 8486322028001467220020) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731147) (lf 8412697194487219961932) (lf 7449731147) (lf 7449731147)) (node (lf 2089143) (lf 7305631310497920057364) (lf 2089143) (lf 2089143))) (node (node (lf 7527046286980775231620) (lf 819740898920677404) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 8486340043499488362550) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973401673) (lf 9371981937213971415130) (lf 5973401673) (lf 5973401673)) (node (lf 3391797) (lf 7231979445490303877146) (lf 3391797) (lf 3391797))) (node (node (lf 188437) (lf 9371927859933582409756) (lf 188437) (lf 188437)) (node (lf 1532085) (lf 1035930175722225722) (lf 1532085) (lf 1532085)) (node (lf 1144036915530088654) (lf 7231844327605877866504) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3309935) (lf 972868785957175334) (lf 3309935) (lf 3309935))) (node (node (lf 2886000675) (lf 9150539916047970631720) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 1053967664244621376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205353373736) (lf 6051198665889813790732) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 981883683873701940) (lf 1071967769371410506) (lf 981883683873701940) (lf 981883683873701940)))) (node (node (node (lf 2483134469) (lf 1117015862219309152) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 1035926877187342388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843418185) (lf 8486466160781729382484) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718399) (lf 6493947550754970746902) (lf 17114718399) (lf 17114718399))) (node (node (lf 927837190414745734) (lf 9371783744745506291740) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1080961228892078224) (lf 954863182198407222) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123159866687700) (lf 8855473108646722584676) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260743) (lf 7231979448788838760480) (lf 3260743) (lf 3260743))) (node (node (lf 120409073868947) (lf 6715389554328785485864) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866551) (lf 8855473085556978401338) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 7969741112153366380552) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 8781623050071129653290) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 810742495758942252) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745221) (lf 1008918473160097864) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324327) (lf 6125012663782550487052) (lf 69826438324327) (lf 69826438324327)) (lf 963870384875814966))) (node (node (node (lf 1122439) (lf 1144050654123114616) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 8412670159695316156468) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 8855473099850629562452) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 7010555464011580047382) (lf 3244303) (lf 3244303))) (node (node (lf 14026940553) (lf 981870486714122268) (lf 14026940553) (lf 14026940553)) (node (lf 12819292311) (lf 8412670160794827784246) (lf 12819292311) (lf 12819292311)) (node (lf 794715) (lf 5903588682303826657288) (lf 794715) (lf 794715)) (node (lf 3359063) (lf 972865487422292000) (lf 3359063) (lf 3359063))) (node (node (lf 10537361549) (lf 8412535045109425029160) (lf 10537361549) (lf 10537361549)) (node (lf 13624729795) (lf 1008918473160097856) (lf 13624729795) (lf 13624729795)) (node (lf 13208364209916567371846) (lf 8781442887394336833544) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 1116978478823964700) (lf 8191246185913173721150) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 88859811120685952419553286) (lf 1008900880973955116) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206509478091) (lf 1008923970718318664) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994799) (lf 7010528436916257636364) (lf 131407411994799) (lf 131407411994799)) (lf 1035930178205564986))) (node (node (node (lf 1155211) (lf 8486276978811053899804) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 8855446060660679245876) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881991) (lf 9150593984532266614870) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162407) (lf 7674755344256643710998) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670533) (lf 8265096193911231774748) (lf 117108525670533) (lf 117108525670533)) (node (lf 434217) (lf 9150611981338590085174) (lf 434217) (lf 434217)) (node (lf 69825364451415) (lf 5903633718300100444168) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359079) (lf 1071946878650482724) (lf 3359079) (lf 3359079))) (node (node (lf 2214830097) (lf 1026913080728617000) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276964839618) (lf 1008923970718318656) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500754985) (lf 8191246156226359771144) (lf 66527500754985) (lf 66527500754985)) (node (lf 981879286095626284) (lf 936856481612562500) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 2751782949) (lf 9371900847131911159852) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 1117021358502264904) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792259289136) (lf 972854492306014220) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 128652189450304))))) (node (node (node (node (node (lf 548869) (lf 139647305891904) (lf 548869) (lf 548869)) (node (lf 7046766631) (lf 8855473077860397006892) (lf 7046766631) (lf 7046766631)) (node (lf 114362968260804) (lf 7896161338824648720460) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507124760752) (lf 7674521155976508391444) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 42333143932933) (lf 7527082315773431414812) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819243183) (lf 9150611980239078457396) (lf 12819243183) (lf 12819243183)) (node (lf 122609976533143) (lf 9150639020528540401750) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326247) (lf 6125039693076896153626) (lf 3326247) (lf 3326247))) (node (node (lf 954862087519248530) (lf 9150539909450900865052) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 991297) (lf 9371981917422762115126) (lf 991297) (lf 991297)) (node (lf 123710025195735) (lf 7305586267904576503816) (lf 123710025195735) (lf 123710025195735)) (node (lf 3228009) (lf 792724800862027814) (lf 3228009) (lf 3228009))) (node (node (lf 6510092321) (lf 1144006672785080360) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276964839556) (lf 1026940568519524416) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66527500738601) (lf 7969930263337716285448) (lf 66527500738601) (lf 66527500738601)) (node (lf 819754097288069172) (lf 8781560015069509140550) (lf 819754097288069172) (lf 819754097288069172)))) (node (node (node (lf 1204363) (lf 1035945571099918422) (lf 1204363) (lf 1204363)) (node (lf 96768366002312) (lf 837768491032854580) (lf 96768366002312) (lf 96768366002312)) (node (lf 14027448519) (lf 9371927886321861476428) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 8191210134026410508308) (lf 2039929) (lf 2039929))) (node (node (lf 647199) (lf 8264961085922410414108) (lf 647199) (lf 647199)) (node (lf 91882494582086001678942224) (lf 954863182198341686) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426865737) (lf 9371972933313251541088) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522875) (lf 1071941381092343834) (lf 3522875) (lf 3522875))) (node (node (lf 172041) (lf 9150593952646429409308) (lf 172041) (lf 172041)) (node (lf 1417373) (lf 8043699252721969889338) (lf 1417373) (lf 1417373)) (node (lf 123710025179297) (lf 720650714149552136) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457393) (lf 792726999885283370) (lf 3457393) (lf 3457393))) (node (node (lf 1351717) (lf 9150593959243499175976) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1080990361923141696) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630361895557480490) (lf 7231790286609372577804) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1053941278180196404) (lf 8781650096957661364312) (lf 1053941278180196404) (lf 1053941278180196404)))) (node (node (node (lf 13221568645) (lf 1144039659006836836) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695816810634) (lf 918833285130944564) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132505178595533) (lf 8265123246295321624660) (lf 132505178595533) (lf 132505178595533)) (node (lf 3252619) (lf 7231844335302459260950) (lf 3252619) (lf 3252619))) (node (node (lf 3288473609) (lf 981870486714056732) (lf 3288473609) (lf 3288473609)) (node (lf 3557072917) (lf 1080963973643829302) (lf 3557072917) (lf 3557072917)) (node (lf 1794139) (lf 9150666049822886068324) (lf 1794139) (lf 1794139)) (node (lf 3195211) (lf 855771897110446112) (lf 3195211) (lf 3195211))) (node (node (lf 1286173) (lf 810740296198815784) (lf 1286173) (lf 1286173)) (node (lf 1144019321196298414) (lf 116553870278720) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1603338648727093284) (lf 7010528434717234380808) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3441023) (lf 855780693203468336) (lf 3441023) (lf 3441023))) (node (node (lf 125906229502117) (lf 819749694476828716) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 1144026463994478664) (lf 57729796874249) (lf 57729796874249)) (node (lf 110621361574202983892762670) (lf 8781343810401557757964) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1035927979182309430))) (node (node (node (lf 79791760605864921497911300) (lf 7527028272577902870556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879686285) (lf 9371900851529957670964) (lf 11879686285) (lf 11879686285)) (node (lf 119311307415701) (lf 9371999948313946046548) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277079) (lf 7969849206241004863510) (lf 3277079) (lf 3277079))) (node (node (lf 1812127763) (lf 7822338307344378200092) (lf 1812127763) (lf 1812127763)) (node (lf 450613) (lf 9371900852629469298742) (lf 450613) (lf 450613)) (node (lf 794701) (lf 7305541231908302716936) (lf 794701) (lf 794701)) (node (lf 3178845) (lf 7969759141945038684196) (lf 3178845) (lf 3178845))) (node (node (lf 2214846491) (lf 837761893963087912) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 1144026463994478656) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911015) (lf 7969849198544423469064) (lf 16040911015) (lf 16040911015)) (node (lf 92368036954152) (lf 8781587032269226901566) (lf 92368036954152) (lf 92368036954152))) (node (node (lf 100617059377319) (lf 963864884029227052) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206509461699) (lf 1144034160575987784) (lf 129206509461699) (lf 129206509461699)) (node (lf 8855513644349823500462) (lf 7010555458514021908492) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 9060286528)))) (node (node (node (node (lf 286739) (lf 125353386082376) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 819754093060210740) (lf 7046766629) (lf 7046766629)) (node (lf 114362968211596) (lf 8486457149184428113996) (lf 114362968211596) (lf 114362968211596)) (node (lf 203416228479026) (lf 6272586620770541846548) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 112711552868493) (lf 8412526031313100505116) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 9150666023434607001652) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 8486511200076538052698) (lf 1777753) (lf 1777753)) (node (lf 3522861) (lf 7969714100451206758426) (lf 3522861) (lf 3522861))) (node (node (lf 5838921751) (lf 8486466129995403804700) (lf 5838921751) (lf 5838921751)) (node (lf 1414164371814629418) (lf 9372062982216054931510) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245099727) (lf 8191029983444245594120) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391851) (lf 7969849215037097885734) (lf 3391851) (lf 3391851))) (node (node (lf 123156108116112) (lf 1080956277062434856) (lf 123156108116112) (lf 123156108116112)) (node (lf 98531217785703672605851654) (lf 1026943867054456896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 972852293282758664) (lf 62129453998121) (lf 62129453998121)) (node (lf 98965375156276) (lf 8191327255104513048646) (lf 98965375156276) (lf 98965375156276)))) (node (node (node (lf 1597587) (lf 1008926172627337306) (lf 1597587) (lf 1597587)) (node (lf 58827026571307) (lf 98960878862388) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972619) (lf 9150611993433217990732) (lf 14966972619) (lf 14966972619)) (node (lf 2089087) (lf 891794097059708948) (lf 2089087) (lf 2089087))) (node (node (lf 1433745) (lf 9150404801462079504412) (lf 1433745) (lf 1433745)) (node (lf 132503030833321) (lf 1026920777310011446) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510288969) (lf 9371981940512506298464) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 747685506053357600) (lf 3350935) (lf 3350935))) (node (node (lf 729097) (lf 9371972895929856196636) (lf 729097) (lf 729097)) (node (lf 69823350956091) (lf 8855392020763685584954) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709958062240) (lf 7231862342004387381256) (lf 123709958062240) (lf 123709958062240)) (node (lf 3252619) (lf 7453340383171314171946) (lf 3252619) (lf 3252619))) (node (node (lf 55528894341157) (lf 9150611973642008690728) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 1117021358502264896) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857655943338) (lf 7969660049559096819724) (lf 130857655943338) (lf 130857655943338)) (lf 1144013270459334708))) (node (node (node (lf 11074183301) (lf 1117019160754192486) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 7822338320538517733428) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579089) (lf 8634085149367948017748) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178761) (lf 7010501420816051503126) (lf 3178761) (lf 3178761))) (node (node (lf 5436219409) (lf 1053928081825726492) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 8043699250522946633782) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 9150666050922397696102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342667) (lf 8191246169420499304480) (lf 3342667) (lf 3342667))) (node (node (lf 1946378253) (lf 8486313014205142695976) (lf 1946378253) (lf 1946378253)) (node (lf 4362477601) (lf 126450682888256) (lf 4362477601) (lf 4362477601)) (node (lf 15369535652) (lf 7969759126551875895304) (lf 15369535652) (lf 15369535652)) (node (lf 136348770959367) (lf 7305793463174249873470) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 8412526037914533249156) (lf 9371765739143089799212) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 1026937269984591944) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 7305631306099873546252) (lf 132507192090799) (lf 132507192090799)) (lf 1116992772475125814))) (node (node (node (lf 92368171745412) (lf 9150341751067296202780) (lf 92368171745412) (lf 92368171745412)) (node (lf 3288719403) (lf 9371909858729212428340) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 8412697199984778100822) (lf 1761367) (lf 1761367)) (node (lf 3277083) (lf 7305793441184017317910) (lf 3277083) (lf 3277083))) (node (node (lf 84672462880915) (lf 8486421093999130017820) (lf 84672462880915) (lf 84672462880915)) (node (lf 8120705079) (lf 8412724203990356328502) (lf 8120705079) (lf 8120705079)) (node (lf 630813) (lf 5534689829625983565832) (lf 630813) (lf 630813)) (node (lf 3514795) (lf 792723701350400036) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 9371783751342576058408) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 1026937269984591936) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 7453367386077380771848) (lf 66527500755045) (lf 66527500755045)) (node (lf 981877087072370728) (lf 999903577860980798) (lf 981877087072370728) (lf 981877087072370728))) (node (node (lf 6715398561535624495238) (lf 9150503889449974857772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634004080183119200394) (lf 1117018059967332424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 7231979437793722482700) (lf 1974385) (lf 1974385)) (lf 117657073008704)))) (node (node (node (node (lf 1138821) (lf 136348770959432) (lf 1138821) (lf 1138821)) (node (lf 7046766601) (lf 8043600170231632674868) (lf 7046766601) (lf 7046766601)) (node (lf 6376005711) (lf 8043744298613848326220) (lf 6376005711) (lf 6376005711)) (node (lf 2039991) (lf 6125039689778361270292) (lf 2039991) (lf 2039991))) (node (node (lf 7526974222789667537028) (lf 9371756723147742019612) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 7896044233139708969014) (lf 1450033) (lf 1450033)) (node (lf 5973401685) (lf 9150612001129799385178) (lf 5973401685) (lf 5973401685)) (node (lf 3260721) (lf 8781415875692177211418) (lf 3260721) (lf 3260721))) (node (node (lf 117657878806662) (lf 8486484144393913319452) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819325083) (lf 963872580610555962) (lf 12819325083) (lf 12819325083)) (node (lf 1144037465621479638) (lf 7010456377123196321800) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162479) (lf 909818391173873702) (lf 3162479) (lf 3162479))) (node (node (lf 1335331) (lf 8043735271623384268840) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 1117015860944044096) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807456308923179341512744) (lf 5534689831825006821388) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 954862086109429812) (lf 8781650087062056714310) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 872488965) (lf 1117012563684425818) (lf 872488965) (lf 872488965)) (node (lf 58827831861283) (lf 981883680853590068) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 8043744303011894837332) (lf 16040845519) (lf 16040845519)) (node (lf 210015244501054) (lf 972858890352525332) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 1433735) (lf 8043618171436002656284) (lf 1433735) (lf 1433735)) (node (lf 1080961229026328744) (lf 1116992771199598646) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 136903762043093) (lf 9150666047623862812768) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162439) (lf 7969786161343779700768) (lf 3162439) (lf 3162439))) (node (node (lf 85232590957989897410068490) (lf 9150638988642703196188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 8265123232001670463546) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 7010510420318724866056) (lf 6913040483) (lf 6913040483)) (node (lf 3449251) (lf 8781541985277836836906) (lf 3449251) (lf 3449251))) (node (node (lf 99517145063587) (lf 9150666016837537234984) (lf 99517145063587) (lf 99517145063587)) (node (lf 48933703852101) (lf 954875276826345544) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929895) (lf 7231799293808627335180) (lf 62129856929895) (lf 62129856929895)) (lf 100064886784054))) (node (node (node (lf 188423) (lf 1144042957541720170) (lf 188423) (lf 188423)) (node (lf 1351106279510458404) (lf 7896161325630509187124) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080978823360118928) (lf 8486529211176512684116) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3195149) (lf 7969741119849947774998) (lf 3195149) (lf 3195149))) (node (node (lf 14026940557) (lf 918820090991411228) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 7896161326730020814902) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489179290) (lf 9372063014101892137072) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293521) (lf 936836690403262496) (lf 3293521) (lf 3293521))) (node (node (lf 88521223397525) (lf 819747495990444072) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 954875276826345536) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 7010555456314998652936) (lf 61029942616103) (lf 61029942616103)) (node (lf 981870490002604060) (lf 8781532989073698357310) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 88858040197222780681601030) (lf 94562832351276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 1117009263874179144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203907735759) (lf 738667311682322444) (lf 140203907735759) (lf 140203907735759)) (lf 102263910105146))) (node (node (node (lf 221195) (lf 7822194192156302082076) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 8412724202890844700724) (lf 3154468903) (lf 3154468903)) (node (lf 12617996333166656897094) (lf 8412724221582542372950) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3195173) (lf 7674737329858134196246) (lf 3195173) (lf 3195173))) (node (node (lf 5704687637) (lf 9371864809538799108124) (lf 5704687637) (lf 5704687637)) (node (lf 4362510377) (lf 9150593966940080570422) (lf 4362510377) (lf 4362510377)) (node (lf 69825498701915) (lf 7305577260705321746440) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457381) (lf 8191210142822503530532) (lf 3457381) (lf 3457381))) (node (node (lf 6375596055) (lf 963862685005905960) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 1117009263874179136) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243913) (lf 7453376393276635529224) (lf 62129454243913) (lf 62129454243913)) (node (lf 810742500255236140) (lf 7969885260326791331908) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 8486322024707295297670) (lf 8634031084182186917932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1117019159478976584) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 8781532961585907662860) (lf 62129454063665) (lf 62129454063665)) (lf 126452897726528)))) (node (node (node (node (lf 1138823) (lf 1080976068271767559) (lf 1138823) (lf 1138823)) (node (lf 97318121808009) (lf 8633895980591412068404) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989319) (lf 8486484170782192386124) (lf 6375989319) (lf 6375989319)) (node (lf 1892567) (lf 7969714097152671875092) (lf 1892567) (lf 1892567))) (node (node (lf 253969) (lf 7527091322972686172188) (lf 253969) (lf 253969)) (node (lf 62125695672337) (lf 8633913996089433210934) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901719) (lf 9150666044325327929434) (lf 8120901719) (lf 8120901719)) (node (lf 3424565) (lf 7305766421785276301338) (lf 3424565) (lf 3424565))) (node (node (lf 270359) (lf 8412724189696705167388) (lf 270359) (lf 270359)) (node (lf 1532077) (lf 1053944574500143162) (lf 1532077) (lf 1532077)) (node (lf 1843297) (lf 7305631303900850290696) (lf 1843297) (lf 1843297)) (node (lf 3342703) (lf 999890383721447462) (lf 3342703) (lf 3342703))) (node (node (lf 11208532131) (lf 9371900844932887904296) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575865442438) (lf 1080989262411497536) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1925227) (lf 6124985642184786214924) (lf 1925227) (lf 1925227)) (node (lf 981883684142137396) (lf 972891875701358672) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 4630814725) (lf 1144037459715145824) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715875) (lf 1053941275965259828) (lf 129204361715875) (lf 129204361715875)) (node (lf 62128917192777) (lf 8634040113371674230868) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773386943) (lf 7010456384819777716246) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1187857) (lf 85766739329052) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 981884780365283382) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454570708) (lf 9150621013826612281444) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293511) (lf 7305766425083811184672) (lf 3293511) (lf 3293511))) (node (node (lf 837755303000948874) (lf 774711499179786280) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105015844192430) (lf 9371981919621785370682) (lf 105015844192430) (lf 105015844192430)) (node (lf 57731139018789) (lf 8191102041038283653128) (lf 57731139018789) (lf 57731139018789)) (node (lf 3416479) (lf 1071950177185366058) (lf 3416479) (lf 3416479))) (node (node (lf 125905692598437) (lf 7822230229749414133804) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166948361) (lf 1035940071326974024) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324303) (lf 6272586616372495335436) (lf 69826438324303) (lf 69826438324303)) (lf 981884783653765174))) (node (node (node (lf 1237127) (lf 6346436651858344083484) (lf 1237127) (lf 1237127)) (node (lf 11879686315) (lf 8486457135990288580660) (lf 11879686315) (lf 11879686315)) (node (lf 6107619411) (lf 9150621005030519259220) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 7231979443291280621590) (lf 3260687) (lf 3260687))) (node (node (lf 11879587985) (lf 1008892084880998428) (lf 11879587985) (lf 11879587985)) (node (lf 12282290327) (lf 8486457137089800208438) (lf 12282290327) (lf 12282290327)) (node (lf 745557) (lf 6124949611188743929864) (lf 745557) (lf 745557)) (node (lf 3408215) (lf 1071944679627227168) (lf 3408215) (lf 3408215))) (node (node (lf 88521223348365) (lf 8486322021404397453352) (lf 88521223348365) (lf 88521223348365)) (node (lf 111063963566275) (lf 1026932871938015296) (lf 111063963566275) (lf 111063963566275)) (node (lf 13208364209916567371814) (lf 7231979435594699227144) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 774711504212951080) (lf 891817186803892286) (lf 774711504212951080) (lf 774711504212951080))) (node (node (lf 88859811120685952352403462) (lf 1026915279751872556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 1026938369496236104) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773485263) (lf 7231889365801174908940) (lf 140203773485263) (lf 140203773485263)) (lf 1053944576715079738))) (node (node (node (lf 1269899) (lf 9150359765465805717532) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 9150593965840568942644) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881943) (lf 9150611998930776129622) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211559) (lf 936831192845123606) (lf 3211559) (lf 3211559))) (node (node (lf 117110136348821) (lf 8412670146501176623132) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120606761) (lf 9371972910223507357750) (lf 8120606761) (lf 8120606761)) (node (lf 69825364418639) (lf 6124994647185017716744) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408231) (lf 7305676356389798494246) (lf 3408231) (lf 3408231))) (node (node (lf 4362346525) (lf 1035920280117575720) (lf 4362346525) (lf 4362346525)) (node (lf 954875284410613892) (lf 1053959967663112256) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273269289) (lf 891787499989942280) (lf 57731273269289) (lf 57731273269289)) (node (lf 1035922481624170540) (lf 8191327254005001420868) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 3288670247) (lf 9150548925446248644652) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 1144042956669141064) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191877809) (lf 1071933684510949388) (lf 132507191877809) (lf 132507191877809)) (lf 131950455947328))))) (node (node (node (node (node (lf 155659) (lf 116557561364552) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 9150666019036560490540) (lf 57727112241161) (lf 57727112241161)) (node (lf 936861435992506508) (lf 8043735291414593568844) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16174940336) (lf 7969669061156398088212) (lf 16174940336) (lf 16174940336))) (node (node (lf 42334217805837) (lf 7822230220953321111580) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 8855473082258443518004) (lf 16040468655) (lf 16040468655)) (node (lf 14967038103) (lf 9372026971011221946454) (lf 14967038103) (lf 14967038103)) (node (lf 3195179) (lf 6272613645666841002010) (lf 3195179) (lf 3195179))) (node (node (lf 954862087049461892) (lf 9371900838335818137628) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 991273) (lf 9371999931821271629878) (lf 991273) (lf 991273)) (node (lf 123710025195727) (lf 7453160220494521352200) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309929) (lf 8781442903887011250214) (lf 3309929) (lf 3309929))) (node (node (lf 87046201075363972919820304) (lf 954855485617012776) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 1035947767908483136) (lf 1630279) (lf 1630279)) (node (lf 57731139051561) (lf 8191291192222633558024) (lf 57731139051561) (lf 57731139051561)) (node (lf 819754097556504628) (lf 7969930297422576746566) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 1335435) (lf 1117010364392734806) (lf 1335435) (lf 1335435)) (node (lf 96768365985928) (lf 7822257255745224917044) (lf 96768365985928) (lf 96768365985928)) (node (lf 14966989007) (lf 9150593979034708475980) (lf 14966989007) (lf 14966989007)) (node (lf 8121032793) (lf 855765300040679444) (lf 8121032793) (lf 8121032793))) (node (node (lf 81605370723245044590002182) (lf 8412535038512355262492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491159056) (lf 963870381587300406) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5973385289) (lf 8634112177562782056544) (lf 5973385289) (lf 5973385289)) (node (lf 3244351) (lf 738678306798600224) (lf 3244351) (lf 3244351))) (node (node (lf 729109) (lf 9371954881531346681884) (lf 729109) (lf 729109)) (node (lf 102266662387868) (lf 9150503897146556252218) (lf 102266662387868) (lf 102266662387868)) (node (lf 123710025113761) (lf 6125057697579801018376) (lf 123710025113761) (lf 123710025113761)) (node (lf 3482023) (lf 8781442906086034505770) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 9371954888128416448552) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 1117019159478976576) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411765419) (lf 7305577262904345001996) (lf 131407411765419) (lf 131407411765419)) (node (lf 1080962875944468532) (lf 1071975465952804952) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 10000375941) (lf 1053968765970890854) (lf 10000375941) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 954862082686779444) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353743) (lf 9150566961834990714964) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293443) (lf 7969714098252183502870) (lf 3293443) (lf 3293443))) (node (node (lf 5435957257) (lf 1008892084880932892) (lf 5435957257) (lf 5435957257)) (node (lf 1387137825643986964) (lf 1116992771199664182) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087627) (lf 9372063007504822370404) (lf 6376087627) (lf 6376087627)) (node (lf 3244363) (lf 8781505950983259668512) (lf 3244363) (lf 3244363))) (node (node (lf 18143888236565) (lf 810740296735686696) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592305) (lf 117653516124224) (lf 4362592305) (lf 4362592305)) (node (lf 1876164) (lf 7231889363602151653384) (lf 1876164) (lf 1876164)) (node (lf 3473791) (lf 8781541988576371720240) (lf 3473791) (lf 3473791))) (node (node (lf 125906229436549) (lf 819749695013699628) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745161) (lf 963886874261880904) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192090855) (lf 6125039685380314759180) (lf 132507192090855) (lf 132507192090855)) (lf 1053942377691824182))) (node (node (node (lf 756683911430455428) (lf 7822176177757792567324) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611185293) (lf 8043744285419708792884) (lf 11611185293) (lf 11611185293)) (node (lf 14497259716) (lf 9150666041026793046100) (lf 14497259716) (lf 14497259716)) (node (lf 3326231) (lf 8191210135125922136086) (lf 3326231) (lf 3326231))) (node (node (lf 10134659219) (lf 7896125283639350624284) (lf 10134659219) (lf 10134659219)) (node (lf 8120623157) (lf 8265105215404137693238) (lf 8120623157) (lf 8120623157)) (node (lf 794653) (lf 7453115184498247565320) (lf 794653) (lf 794653)) (node (lf 3277151) (lf 765702103586127908) (lf 3277151) (lf 3277151))) (node (node (lf 2214846487) (lf 7822257249148155150376) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 963886874261880896) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 855758702970912776) (lf 15503777959) (lf 15503777959)) (node (lf 92368305389608) (lf 8191327250706466537534) (lf 92368305389608) (lf 92368305389608))) (node (node (lf 127005338443943) (lf 1116987273641525292) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314800843) (lf 1117015860944044104) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372026984762365821102) (lf 7969786150348663422988) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 112159514787904)))) (node (node (node (node (lf 548899) (lf 125353654517832) (lf 548899) (lf 548899)) (node (lf 3288670217) (lf 7527091336166825705524) (lf 3288670217) (lf 3288670217)) (node (lf 1695823) (lf 8634031101774372962380) (lf 1695823) (lf 1695823)) (node (lf 2089209) (lf 7010456383720266088468) (lf 2089209) (lf 2089209))) (node (node (lf 112710479093893) (lf 8486313007608072929308) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 9372062981116543303732) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 8855446081551400173658) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178801) (lf 7010510430214329516058) (lf 3178801) (lf 3178801))) (node (node (lf 84023517546408279781031942) (lf 9150548916650155622428) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 102259413745722) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202699612375) (lf 675614717875765256) (lf 140202699612375) (lf 140202699612375)) (node (lf 3441003) (lf 8191210143922015158310) (lf 3441003) (lf 3441003))) (node (node (lf 15033704604) (lf 1116985074618269736) (lf 15033704604) (lf 15033704604)) (node (lf 98531217821732469624815622) (lf 1035951066443415616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500509225) (lf 8781623031379431981064) (lf 66527500509225) (lf 66527500509225)) (node (lf 98965106786356) (lf 972886378143219782) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 1597603) (lf 1053962168901124186) (lf 1597603) (lf 1597603)) (node (lf 32438613270563) (lf 918833285130879028) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040714443) (lf 9150621000632472748108) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 7674755343157132083220) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695889) (lf 9371765730346996776988) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 1035927976698970166) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120967257) (lf 8855491120846208843872) (lf 8120967257) (lf 8120967257)) (node (lf 3547567) (lf 7010528447911373914144) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 8634112140179386712092) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 9150539925943575281722) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709957996704) (lf 738665112659066888) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375481) (lf 855777394668585002) (lf 3375481) (lf 3375481))) (node (node (lf 88253503491431971867082756) (lf 8855473075661373751336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745223) (lf 1144042956669141056) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772237994) (lf 8191020978444014092300) (lf 15772237994) (lf 15772237994)) (lf 1144013270727770164))) (node (node (node (lf 13221666949) (lf 1144040758518464614) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 8043699249423435006004) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353681) (lf 8855446078252865290324) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227913) (lf 738672809240461334) (lf 3227913) (lf 3227913))) (node (node (lf 9731940489) (lf 1080949679992602652) (lf 9731940489) (lf 9731940489)) (node (lf 4228309031) (lf 8265060179407863906358) (lf 4228309031) (lf 4228309031)) (node (lf 122610245001371) (lf 9372063008604333998182) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178833) (lf 891800694129475616) (lf 3178833) (lf 3178833))) (node (node (lf 18143888187405) (lf 9150395800859894513704) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 131948912115776) (lf 1597507) (lf 1597507)) (node (lf 15369535652) (lf 8191120055436793167880) (lf 15369535652) (lf 15369535652)) (node (lf 756690508633669660) (lf 7674728344649111994430) (lf 756690508633669660) (lf 756690508633669660))) (node (node (lf 8412526040113556504708) (lf 837764092986343468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 1035944469373550664) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203907735783) (lf 7969714092754625363980) (lf 140203907735783) (lf 140203907735783)) (lf 1144014369970962486))) (node (node (node (lf 92368641532038) (lf 9371702679952213475356) (lf 92368641532038) (lf 92368641532038)) (node (lf 3288719399) (lf 8265123228703135580212) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 8486484176279750525014) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293467) (lf 7453367393773962166294) (lf 3293467) (lf 3293467))) (node (node (lf 1220629) (lf 8633995046589074866204) (lf 1220629) (lf 1220629)) (node (lf 450601) (lf 8486511180285328752694) (lf 450601) (lf 450601)) (node (lf 12839366270349736509468) (lf 5682263782215928414216) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3375461) (lf 8781442902787499622436) (lf 3375461) (lf 3375461))) (node (node (lf 4228112411) (lf 92363809095720) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 1035944469373550656) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 7674728314962298044424) (lf 57731273498697) (lf 57731273498697)) (node (lf 1053934681110429736) (lf 8781650082664010203198) (lf 1053934681110429736) (lf 1053934681110429736))) (node (node (lf 8486285992611741450374) (lf 7896161321232462676012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478226456714) (lf 1144039658134208584) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856913489) (lf 855760901994168332) (lf 62129856913489) (lf 62129856913489)) (lf 119856096297024)))) (node (node (node (node (lf 1204357) (lf 139647037456456) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 8264961099116549947444) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449747535) (lf 9150548943038434689100) (lf 7449747535) (lf 7449747535)) (node (lf 2089191) (lf 6272613642368306118676) (lf 2089191) (lf 2089191))) (node (node (lf 7527046280383705464964) (lf 6863008536317934354460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 8264979114614571089974) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288983) (lf 9371972930014716657754) (lf 6510288983) (lf 6510288983)) (node (lf 3309873) (lf 7010555466210603302938) (lf 3309873) (lf 3309873))) (node (node (lf 963870385950048390) (lf 8855419025868775440412) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911211163) (lf 1008908577555349562) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621479630) (lf 7305604282303086018568) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260783) (lf 8781559997477323096102) (lf 3260783) (lf 3260783))) (node (node (lf 2617548835) (lf 8265096200508301541416) (lf 2617548835) (lf 2617548835)) (node (lf 963883583311200390) (lf 1144037459110920256) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751456828358694338600) (lf 5682263784414951669772) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 963869285364187188) (lf 1071965570348154950) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 2483101701) (lf 1144034161180262490) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1008905279020466228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 8265105231896812109908) (lf 1712209) (lf 1712209)) (node (lf 1720444884026638398) (lf 1071938082557460500) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1695879) (lf 8264979100320919928860) (lf 1695879) (lf 1695879)) (node (lf 1080961229026328720) (lf 1144014369366474806) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136904298930389) (lf 9372026976508780085344) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211591) (lf 792721502327144480) (lf 3211591) (lf 3211591))) (node (node (lf 120407060603027) (lf 9150666010240467468316) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251527134608588390430) (lf 9150611983537613340730) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181475939) (lf 7305658325498614562824) (lf 7181475939) (lf 7181475939)) (node (lf 3473785) (lf 8781587021274110623786) (lf 3473785) (lf 3473785))) (node (node (lf 125905424130211) (lf 9372062974519473537064) (lf 125905424130211) (lf 125905424130211)) (node (lf 57729796874309) (lf 963882476215304264) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574827) (lf 7453160222693544607756) (lf 69826572574827) (lf 69826572574827)) (lf 100064618414134))) (node (node (node (lf 319495) (lf 1117024658312331376) (lf 319495) (lf 319495)) (node (lf 1351106279510458380) (lf 8043735278220454035508) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080987069898670224) (lf 9150611997831264501844) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162383) (lf 747680008495218710) (lf 3162383) (lf 3162383))) (node (node (lf 10805715081) (lf 954848888547246108) (lf 10805715081) (lf 10805715081)) (node (lf 105015642742935) (lf 8043735279319965663286) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698496154) (lf 5460866824533992112136) (lf 14698496154) (lf 14698496154)) (node (lf 3342673) (lf 8781587015776552484896) (lf 3342673) (lf 3342673))) (node (node (lf 10805813403) (lf 7822239234749645635624) (lf 10805813403) (lf 10805813403)) (node (lf 13356277955) (lf 963882476215304256) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 7969786148149640167432) (lf 57731273252903) (lf 57731273252903)) (node (lf 1008892087766876188) (lf 7674737351848366751806) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 88859811084653856798556166) (lf 918828887084367916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455107) (lf 1144030862041055304) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203907735727) (lf 6494001588452941152268) (lf 140203907735727) (lf 140203907735727)) (lf 981886982677020730))) (node (node (node (lf 352267) (lf 8043555121041219354652) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 8486511179185817124916) (lf 4228243499) (lf 4228243499)) (node (lf 12617996333166656897046) (lf 8486511197877514797142) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3227941) (lf 891795196571336726) (lf 3227941) (lf 3227941))) (node (node (lf 117108525670547) (lf 7896161312436369653788) (lf 117108525670547) (lf 117108525670547)) (node (lf 532533) (lf 9371954895824997842998) (lf 532533) (lf 532533)) (node (lf 69825498701911) (lf 7674512142180183867400) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506533) (lf 8781505953182282924068) (lf 3506533) (lf 3506533))) (node (node (lf 6375858207) (lf 981877083783823400) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 1144030862041055296) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243881) (lf 7674737322161552801800) (lf 62129454243881) (lf 62129454243881)) (node (lf 819749699509993516) (lf 891820485338775620) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 1384489) (lf 8855392013067104190508) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 1144040757645852744) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662138960) (lf 7453376395475658784780) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 126453166161984)))) (node (node (node (node (lf 1204359) (lf 1117004867103031372) (lf 1204359) (lf 1204359)) (node (lf 792726454291169416) (lf 8855256909476329340980) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731143) (lf 8634058123372137234508) (lf 7449731143) (lf 7449731143)) (node (lf 1892535) (lf 720657311219318804) (lf 1892535) (lf 1892535))) (node (node (lf 385041) (lf 7822239228152575868956) (lf 385041) (lf 385041)) (node (lf 62126769446953) (lf 9150422830154240180278) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287332425) (lf 9372026973210245202010) (lf 53332287332425) (lf 53332287332425)) (node (lf 3359035) (lf 8781505947684724785178) (lf 3359035) (lf 3359035))) (node (node (lf 188425) (lf 8486511165991677591580) (lf 188425) (lf 188425)) (node (lf 1532061) (lf 1116994970222854202) (lf 1532061) (lf 1532061)) (node (lf 6510338081) (lf 7674566185375712411656) (lf 6510338081) (lf 6510338081)) (node (lf 3375473) (lf 1071947978162110502) (lf 3375473) (lf 3375473))) (node (node (lf 11476967587) (lf 9150548923247225389096) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 1117018059967332416) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076604459) (lf 6272559594774731063308) (lf 61030076604459) (lf 61030076604459)) (node (lf 1008905281906409524) (lf 999913473465630800) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 9463472261) (lf 1053967666459263076) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 1080962874132135988) (lf 129205167022243) (lf 129205167022243)) (node (lf 101553901283135817486237712) (lf 8855401042256591503444) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203706269886) (lf 7674539171474529533974) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1140957193) (lf 918820090991345692) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 1008906378532159542) (lf 3959857203) (lf 3959857203)) (node (lf 136354006221012) (lf 9371981942711529554020) (lf 136354006221012) (lf 136354006221012)) (node (lf 3342663) (lf 7674701306558673305632) (lf 3342663) (lf 3342663))) (node (node (lf 981886983818403978) (lf 7895981175048344272936) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 139650796044470) (lf 9150639005135377612858) (lf 139650796044470) (lf 139650796044470)) (node (lf 1603338648727339076) (lf 747672311913824264) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359103) (lf 7305766433879904206896) (lf 3359103) (lf 3359103))) (node (node (lf 99517145063557) (lf 8264952087519248678956) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259970569) (lf 1053954470104891464) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361578709332567834670) (lf 7010456379322219577356) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 1008906381149601846))) (node (node (node (lf 1368199) (lf 6641584557038233780252) (lf 1368199) (lf 1368199)) (node (lf 11611234469) (lf 8634031088580233429044) (lf 11611234469) (lf 11611234469)) (node (lf 1744981) (lf 9371981933915436531796) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 7305766419586253045782) (lf 3293455) (lf 3293455))) (node (node (lf 14027071633) (lf 1053928081825792028) (lf 14027071633) (lf 14027071633)) (node (lf 104465886920854) (lf 8634031089679745056822) (lf 104465886920854) (lf 104465886920854)) (node (lf 745549) (lf 6493884492663606050824) (lf 745549) (lf 745549)) (node (lf 3424599) (lf 6494001601647080685604) (lf 3424599) (lf 3424599))) (node (node (lf 10805813397) (lf 8855256902879259574312) (lf 10805813397) (lf 10805813397)) (node (lf 1613893) (lf 1035940071326974016) (lf 1613893) (lf 1613893)) (node (lf 13208337187768711561254) (lf 7305766411889671651336) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 819747500218302504) (lf 8781541996272953114686) (lf 819747500218302504) (lf 819747500218302504))) (node (node (lf 96218610196643) (lf 1116987273641459756) (lf 96218610196643) (lf 96218610196643)) (node (lf 129206375243971) (lf 1053959967663112264) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773485231) (lf 7305676342096147333132) (lf 140203773485231) (lf 140203773485231)) (lf 1080966174479351866))) (node (node (node (lf 1400971) (lf 6715425576528734748700) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 9371954894725486215220) (lf 7449600047) (lf 7449600047)) (node (lf 119311441649815) (lf 9371972927815693402198) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227943) (lf 972859989864153110) (lf 3227943) (lf 3227943))) (node (node (lf 117110136283269) (lf 8486457122796149047324) (lf 117110136283269) (lf 117110136283269)) (node (lf 991285) (lf 8634112154473037873206) (lf 991285) (lf 991285)) (node (lf 105785658228184424664121374) (lf 6272568599774962565128) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424615) (lf 765703203097755686) (lf 3424615) (lf 3424615))) (node (node (lf 6509830173) (lf 1053934678895493160) (lf 6509830173) (lf 6509830173)) (node (lf 1026932878448541828) (lf 1117010363385823296) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642341) (lf 8781541966586139164680) (lf 66528037642341) (lf 66528037642341)) (node (lf 1080958477897957420) (lf 972885278631592004) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 26940786663433) (lf 8265123224305089069100) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 1117024657037197384) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175186128) (lf 5903633724897170210836) (lf 16175186128) (lf 16175186128)) (lf 136348502523968))))))
set_option maxRecDepth 524288 in
private def p24467 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40a41c6472b80ae4052394c057201d1c9e0208fd88c830164320423780ee08da38ec079209d1c6e02c90348e33018483347158826416211cc27504711c461e18fec80cb014c03241d580ae0752099c075026504d603a8134871f01641c7438d80b20e321e9c07907a50e2e02c838a872701641c9439180b20e420ecc05703b1077602b81dc83af015c0eb41db80ae076a087c055021d0f4603c83d0811301cc044423b80ee08ea1eac07907a91c2e39a87288dff1cd437f46df8e6a1b7a379c7350de519c639e86708e0b1cb438246778e5a19da376c73920991b0e39c87148d5f1ce436146a58d5e1a92346c6af0d191b8e37686e28d831bb436047098e4e1c42380c7270e011bd639386f48e0f1d0438546fb8e821bea356c6ad0e391bae35687088dd31ab437546d78d5a1b5a373c6e90e351b9637487068cf31ba433c46b18e321b9a33ac73b0d61191e39d86748c1b1cac30644ef8dca13ba008c6470021404e02b90129fff01fc7ff500180fe400212fc07f04bd3ef60308fbc9f8b036c7e243eb81020faa04dc07b0135025e03d809683db017c0f643ed81020fb21f8c08107e107d602f81f483e3017c0f841ef80be07ba0f9c05f03e5092603f8248848301fc120424380fe090a122c07f04893ee603f8fb8848f01fc123439980c20e6208cc05d023101be02d806e812b01ec04a409380f6024a04cc07b0131045e02e8116822b017408a413d80fa04f20a0c07d02810e6e030839a873b01841ce439780c20e5a7f3c35b1fcd41e60228fda9f5b017c7d65077852640ea348c0e70225099e068807b04ce024a089c05d02251a1e3488686a0eb010c7ed5073803e00b41cc439f80c20e7a838c4d70a2d41be2e4863e8d57037c22a46838dd21aaa337c66f0d0519fe33f872d0d4d394e16782d11ca51b3635686cc8cd31ce4334506d805a0e0a835c07d20c901ae021806aa0d306740e55037a06e08ea82fc0451f813fee02b905e8cbb15d47fd40a78cba029a833c0e1084a02ea832c0e11163109c05d4897912e0cbc45840698176005403450638be610fa830c6b50c99413e1aa904ea01f403c053501384ea404a362c73b0d890fbe04083eea0bf0b3c0ee465780a6029c32b87390c9a01940019014855f0abc05d43f381020fca82ec05f050602ea82dc5b517f9414e82983f2a0af1044029835520ad41660299057875a0e3232dc65b014d4156367843ea0a7008c05d5051889a02ea32dc65b0c9e0192330c661014d413e2cf83d48c8b014c322504d8cae029a825c34d054d405680a81d692a30cb44a8501b8bda0ae2807d00f03b51aa638c86a88c870044053901b0c851a263748688a0930a1c2f546b38e5a1aca35fc6ad0d7d19be374866e8393067c0e446598cb2029a823c2870bfd41160ce81c8846f0c2c11b472580be1c92821c077046d41063a186a18e7a1a82812c07b01a6098c812472585061c92399c7350e65197e32f80a6a07f1b8c37687488db31cf436c40cf89ee18d201fc03f019e3f6281ec2c106660c3a0aec0d102b91cfe3a0873f0c6940ee21480baa0730104036467b819e19ea81bc0a720361a1a81ac19b0ab20772819c72d0cfd193e396864e8d3f1d0434f503181be14a40c946558e761952817d011054940b67d986eea04b0124049423980ee015c0cd9025047219f4810c73b0d0d403e810867e90f7015c812467b80f600fc049464990f6223c0d689288c8319ec34186410c92193435e900e8d73196c0534645814e195c32d86410c8a193435c900fa01e0192815c72d0d7140a634186e90d79409e216851aa04b066c0eb4b3b84622cea811c0411fb51a4639d86908cc71cb433150218e5a196a34bc6490d2d403e002838c82bb01ec0ae900e8cdb1c64336501f8e7219ea033c05b00cd19ae39d866a8d6b1ce435a501d814e19ac80dc73b0cb104fe03e813e9fcb02047f250198c921a0a80bc7430e1b1cf438650158d06029c324865ea027066c0ea5011814e1a3c39c8656a01f011c0494725833a07b2036c05b00d9192e3258724a01b18cc7dacfb50c513f0e0228fc2a01710dc202414380fa050a804c607085217aa803c5790c511a6e39e869aa00b0e2423a47298e521832801c0dd05651b6e3a086da8d3b1cd434e5001851609027ffc28904853ff61f084049ff718c42fb84598e7e1d0438f445188a202bc22c4ff9802e00b41be425f833e097c1204ff7890a03b27e7c35b1f9d3fd6040842b06b60fca769cff51d960eac7694ff587820ebc7644ff39fe636141d58d789fe73fb46c483af1aed3fc61528fef8cf61ce4347418d815e06327f6c3c1075235f2332c7190cc93fae05980b700613fa630e848b00c210ac1cc4fe780c210ac1cb4fe5885a0fca7f1c05b01be01a27f0c0d703153f7e2ff8607050e3f7621a80ba9fb7035c7ecc05b00d13f5e073810280d7016c06c821d00d53f5606e82b69fa71ad439c86ce9fa30a1c2f44fcf810210ac1f54fcd8382153a7e5c48b0c3a3f227dfc08106b23efa7e4c4251f8f01841ab83989f8b109422b4fc380b6036c0354fc180b6036c0344fbf87fe108c1f54fbd884a0e5a7ddc1c7037200c27dcc1a104813ede39886f18e7a1bc27dac72f1f671d0439f4fb1853617ea7d7c2c106560c327b7cf6f1eb615647874fad83420a240fa4fab853609521e4c3890791) (q (ReplayFast.packedGroup 6 0x4636189825e9b87053c0a38dc2a317462c1dc83bf1f15462e7b983c51eed347e23584c29a3b346c68f83a11a394626030805b231235ac6bb83b71af946263748d73074236228c3c05d00b6340c688c3a11a111ba61d58d108ccf1ba433351858db2118a8c1c157031546061188faea2ff16e42ad517d875e0eec6b5517ba2f63dd41e38f76a2f70ef41df8f8ea2f30e9c1d983b11efd45de1d883ad07663e728bac19b0e5521ee13a887aa1b30c9415b4d819afa0e8c6b941f983f2456a674cd8107f633a2745d0d90ab537066e083c3078a3e3a6e0cf87078e3e2a688c3a51add33c629a853e99df33bc745814b1b9933be0a781471b81336e1f085a899b333646788cd7029233ba66cccd919b6052c6884cd9829e051c66c5173835a15128b8c6150fca45be17587b6a0c3003c0019060a00b116c802516d823634128b4c05d00b645a28b0c06100b636447c983c51af536461d683ab1b213ea67d4862a99f7048467d4fa9816e017402d860f1f52146425a916122ca45a66ff9169024645ae08e8ceca2d301746ff805b22cf33ec08d8cf0a2cb007c009916382060c8c0834dff8252049408f8dfe9f5301748b08fa9023e04a47244fa980ba016c686811d1a453e567d48f930aaa3e527d4c5570ab23ea28b0c0ab032507360e68321039518363069004a2bf065c35b86bd0c8e406437281b303b20b9c2cb515d868e07f4153515b84de1caa320c64103ad4566124831d0485455e1a883a3071545560cb915384fa075a8a8c04500d9453e7f583988d970d641f543d387a6170437386caa29b133409a410f82da039408741dd84ea07728a5c04f06fd45260b9810ea28f0f64286514586020bdc4a7514382b204228a0c05d022a009405d513f80be07bc01380baa27b0d9c89dc5370a7d44e6293852909a6055423450df8b5e437c2d4513787c2102a86bc5490a8e014486b50db8a6e436c2d051358b6a14e42d0506d802e41b2899c6f30e4544c688d84db106936e621d85f689ab020403e84d49b6b44c46dc83f71b6944c61fc83fb1ce13c3e73382d31e1d44be7d98632a25b020403f85ae907f0ccc873476f810201fc2d7883f0ede1e94895c1c10a91206e27684e1103544a60de8268a24f12cc2344ee984a209346f24dd19ba2093c7745125810201ec22484089c2f14dc2a04e0d8462372603f8e0d1b9205240a58e169b93383403d807f1b3e051c6e451238eb6138441a5121804a044a188c2310622168c88fc7090d453a1e2c088149c1b01ec03f807d1b7a3a1c0a78e0ca23b0ccc40250b5883242d288ac08100fa143c26c4dcb810201fc84b4dbf9b7e445470c814b1b9536fe6df8e88a237020403e84d6a2331f34400911785c21eaa707c2e10f1136fe707814f1b7d44560a381491b45373e0a58dcea2270a240d081eea2230a0c0ce821703dd43663048474812b43641928094a21f149428c4e9b9d76052474d510d89a60fca280c5210a01442e18b813ca213037405d510588660e7212dc28104b63c160cf82409ab344146ac82031e09441e06b873aa20b08440fe820f1a7d3e9e2c1857f17e52fae2b985790ada2faa39fc73f0e5d3c6e2bc8fa71e3615647c751038a6e150a880c3f907ee369287fc5f921fb192c39b50fb81be03446d54e799cee39e42aa8e50a1f3013408350f780fe0a2c05d42a184da0a843439042a1eb107c2a9838ca1e7006403350f18be60a9a877c0eb022d11ee23d90ed88620e7286ec42b21b943ae18b90e985160cf215dc0d3012d0ad615d80ad0569439e11885b71e6139561688e54a1cb14d42a050e38df61bba084c0e9027904160848017020943862db8632a1bf0a3412f50dd86b60e6286dc53f070b1bcc387437b86f6006c1c250d981aa025a86bc35906f943561b3853ea1a7112430350d187c242aa867c37308d543360db8030a197070416550c98e0e1a2a863c3e109ad43161b9854ca187112429950c18272134a368c28b06810abe33a86d085530aa415750bf87c21342785c35f0809398624e86288e671ccc3874e539cc2394c1698f0aa17b14dc2d250bb80ae1af481590190d7200240eb50b98096025219cc30b067142de1f783f306b21032843c0df210d42d61aa83b320c30e348308064a167037c4584df98072031410983bf00c937de6fc85591bed39867298e60a16303ac089450d8a1a1342857c0eb027942b62f785530b8142ae28284d082ab03a40aa813ca1530f043138598a14f0c8c081503780ee09dc1859036a14b10941cc50a39fbe14aa850c433073140a681481d8a13f10c41cf509d8a4e064a84dc01500cd426619282b2a12f17242d65095863e0d0239ec0151fb11a2613a819b00ee015c35c865f20661a2439e5093850e0aca848c1f700cd423e1679012a11b017405d508b81ba062a844c4c50269421e2938190a10b16bc2f3508381b23f62840c5cb017541fe0738116a0ef017483b507d808601b283dc5510731419e08a802d072d41661ab8396a0ab09bc2aa85f10b813f761498fdca05340a41c8504f857e0c32826c485072d40d61ab847b072d4056017837e9fe309bc2aa85f11fe2075a807c473021d1bb637690548e7b075439e823a9fdb0a4c21980ba8e830584049460d8dc6183239ec2cd06120cf239dc04300cd1ce60218fd884cf01240b082668e6b188408a472d83b6) (ReplayFast.packedGroup 6 0x46ce9138c4b23660c7c46051b3a44e312c90982f9063e2412625c70b028a48c462550c98a7216ec8de4c4ba44e1c2c6259201239648d41ee808124520bd417086150f72255c866854898a7139c6284c4ba44e1c2c1ec831d079a312c2248c53236628c44ec8b6d21922dc28d9c2f714be299452d85370c2a17fc50885b30b42405c8f14c5388920f346298a3113b22db40d6922f16e1314e62991b324660be462b90c9835a4322629ca6305da48ac5084c4ba44e0c741e68c53239648a42738c4d189227cc0d68537179648dc2a0856f189548de27386ef0e0e4854625c6111895472e91391cb246b139c5b551cba452139c8e5523385f227e2914c4e714b1314e2738c52a44f1c2c18f9231244d411e8238606a44f0c7c275922d244e0c7c275923309c648a2824d0490c0d48ce913831f09d6138c17c8924a44f1c2c18f84eb244e48c6224852f236a037430350cd83864332917c449079a432629b90c8a4530b8430a88a4a19348a4864522d89c6231a915c5ff0c0e0a1c30f85eaa19314dc881835f081a17fc30380830b660a542d090c904b148a637787070b4216cc2ff5227863e4896271888aa4471124297521b889214aa905c4490bfd3bce15882ab017539369058a4290eb29fc2dd8a768e171c2c30d831f10ea393444f88c105c2221a726c70b10ea3bcc726520395be0b845b84ef38c363bcc55282e70c1e2dd2779c61b09da0b845654c0b89da302a726c87509da293243ac70b09d621d430d831f13d213a4170889c980b13a447549e989d222fa43ac31f09d22212385d219063a0c7c38589e910ea221c47e81ad120e47fc46082f9120a48441f6802f0036073c30984d311ee0c5430a8e4d113d27a690c831d0e1613b46098a4d13d20c7c8ff8c0b035a480c60891e724220fb4017801b039e184c2698c05062a18545658e4da1de0cbc7268ef508e63bca901c2f923cd1c2e18f84e909d6221490c831f09d613a447783cd11d614dc90188f30c26239c22d86150c222274385921aa44310dc90fc5b30c094876024809aa43723d490a88eca433477490bd21107d9485629c85bb0b41480e27584e92405484e18f8886a423108c907c42f0bfd23a61be854c91cb23a490788e509ca23ea907c4e709da3022474c4e909c613ac47451fb920a13b460851e796aa13b446051e1a3c2298c8fd8b74a3c3479c8f0520d85c22bd2905c5bb147532c66588b9105f229e2904c53f240f3edc314520585e22512901c2f9117d471621191c4a40304ec2694bdf892612945ef51ff86b610ac1f651fd885e17aa8fdc2e115c5253e4a782e9144147e61498604a3ef0ffc2335061a0c2122a8fac58f0af226a28f9c4230a5547c689a873323b546860408031020246828f7c17f119147b617b8bac98db13dc63651eb80360d648e1c46b01d204028d4d1a9238647a63ff82e70f65479e17c82e715492be65ce82ed15f1479617b8bb2a3bf008c8ef51e3865e18ca8f0ca3105da28428e9d1d3146d477e05b83f2a3bb0d642a351db8ae618a28ecc5890c51475e2dc85732019475617c8b6ea3a70bb450b51ada35a23328e8c5b90c61473e8e78c6097572eac2dc8ba2a39f16e462c51cd85ea0b844b14dc18b6e16ec5f94ca98b6e16ec6544c5b8b6e16ec62d47119b821c428e5c2f918a131de27d8c76a3930b845764f0f89f63c3a376c0cd0dd9471e22490b6a38b10bc30251c385f2470617087caa2bb45743c551bf8b6a317a8dec3890ab52fe61968b3697e32fc45fc51bb8b6e40328dcc2e115e11c2638487470c651c2e15e870b0e1d46de2dc8632a36b062c29741d383a63ab28d9c2f918c546c63998628a35f160489e44a185da21fa24fc49f0942123c5f04a1f947e287c1768a8ca35b0be449a51ab851a179a8d4c78b0f5245761768784a1e328341768a4a87a7106c1e9503782de40da774c27122b937467748dd08a0303348784415882a140219cc277067142b620f90ac9fe308047f8517b81b61c9a7f9c4371fe51ba61d986e8a2f345e48bd514d82e245328a2c30522893e9e2b68fa6a34f0a14884423784ee08da38ec4190e391c6e13c871a9b9f08646e751a58ad6439204ac0d501294636145918c9f730a247dc51a387da46861ac846aa33f1564320519d886a466e14680baa06b10c481a50618c421a42822c571035243923a0c0d10e813a360ce81f09b9f010c8224725842e1c921c7c351071d1906830864083ab065c0fd81d483bb066c0ee4dc38a1e134a676cdc31b9e3a32093c12719d9416e2c085750b1232f27f9c3ad23152fde5f8905b17ed2fc62dc85b717e115de2bb85730b16262a2bbc98f0aee2fd26e0cdc11fe545de18282ff14591c466e08d890e2236326e0d1771b8146662b585810afe2fd25f5cbed17d62fa28cbc19704f607527ebc0411fad3a4602b80591d213ffe0cf81ca9f6b3ed4318487986ae3ef2438c1a11ffd21ae13d82cf0e51217e06b806e86d700f41db853d06d521761a0861b067906ae1ef85a8834f21740d38871035621e20d3c1a70352223242ec85d10d606b442f509981ba42640c545e3833a07d22f0c5e10172178a0d9c19703aa06cc323867c9c0f012c0494cf999f2047c703519580ea03940b68642a327125424b9191893a31428c7c0451fb1454e2ac9152a30f01748c383a7075a39c20fcc19703f1))) (q (q (ReplayFast.packedGroup 6 0xbdc5a84bdb89c613745c1490d921a0b84171898285fb0be417e82e712a5127e5ed849f095e464c6204bdb986e2f6c6144c37a32230da5edc493094a2f6a636c3970ad130a65f3849118f52dee29c85b50b45288651082eb148129ce260846694db16242ba8a8894cf299c53984f314d9299e27b84f514cd253e4a78a40949f139426d8a4e96f312742588bda94f30b9417d8952948f0bdc17f82e5156924ce21e8fb0921b258417a8ab492170b9417b8aaa912b0d641f6489189ee2de2437c3cf246919c627d86308c9316e42b985f68baf0bfc61444b588660e5a0e9c38922fd069e1ac83f082a7175c0e985d702a648048609231248d054e8608153034e22442738a78834f069c8608153096a0bdc46644b589ce2e4430a91b8878347741f641a782a6430465881a709ce46b218ac2ab043d069e273889082a7175c0a981a7096e14ac21191f707da0d6423341a7834e074c2eb42bd89ea31b20e9d1df063e48441f9802f005a46820d3c1530c1e175c86084d323d6485c0a9861107b2069c1ff84a0834f175c0a98613034e430426983c1062a0c741e691c3009a18540e984b509ce220415e832f10dd12d6273889483a729fc51b8a1703a629da0d3c1530c22175c0a990c109a6069c1ff83d9094341242ff42bd93e6243432484f71de9074e19789f2834f0f0418e83d901020f348e1846b08ce004c0268047008212d42068fe7089a02ec523890b0c2a14dc0e98601044e16cc5bd85a109ce1c3c0d38671057a21bc45741d3831e02041e6905d05562dec27381d3119622f446184a111a5074e0e982e110df22a463a88a083a721bc49988af030a15c40e94b7ba17a2e3c5bd8b4909422e5a85ed0bd05c22bbc57384a1157d42f61708af6948f174c2b4892985061802485c3cd0c2a291c2738929121624b463ac4f72469291e8e48b8c87830dcc2a7804d2385054e0a98a470781309e17b8b8a8c17182c26f84db184d182e64884e518450b1e30582c6989706b433843c1863e0f040a988c6985348345ca4a6f808e034c0494a6989f613d463d48c7918e32442708924918f136c273891891130c1451d43c1863e0f040a98a471111222e05c83429113222444584e114dd222626d84e71111223e44784db09ca3092447cc2909be324a3dcc7b916b6137c5c147b989b613945ac43c182a60f0418f8a4705f21a7646284db118d0f060a2815307820c7434e43c182a61ee21d7c3c107760ebc7b9488d89f631d23dcc4e109ce312a34eca550a5e49143dc46718d3a1bcc16392430a85128629b85bb242a0e242b7870f0dfe156a0a9c153243212840a985d721820dcc235888d063a19c4920488d8bae12840a9831d06e611ac860867105ee220e5ca84e711a112860a985d7094221d61b985468943175c90090c1248e128492546f5836e1522338c4490a5e057420641538bae480486081530dea19c4860873385ee2342338c5d702a6430490086f509ce19c491882f717291bd637a923124811bd64498671a48e48f20a9c31d05fe054a250c4a105f248e446344a189da139c86641538bae4804860924b02a62234440888309422254399867109561bd2399d0c10942225424686f48943186c25046f5911a0f348d882ed111e187c43f41538bae4304900924b079a139c92685370ce212340a98a37145a112429785830316037430286290b661cca338c5d723ee14ac233835f0a6e0f34524858322761bbc37a87070e6e16842d991cb10ea18a424c861d14d1054e860923109a604bc4df8a490b06123429b83cd0c521cc437886710e1a150429f90bd04a20d7c23580ef02fa054a926c3051471492e9238884a297119c2348359229549261798a0aa48f49141f6802f0046468600d91a0a48b02bc21191b4a4870d7c077846aa48329f42738892a47f48f447984e5124948f627684e7184d48ee91c8b5b09da231a91cc4e509ce22fa901d203185213b4493520389ca139c47a4a5f8e1e1bfc2ae4885910a2944276888a910b13942738884809b0144026846a8baf0c7490185d7063e297c47c49f38b761c2490a49f195ae136c56c48fb93e2136c4f948f991f2136c27088fa91f3311427388f8a46f137c60851b1a42a15b48d84a5789b6295a91ad215202e471a488c4eb1221489e1828a3ca40713ac2eb831d14be0c7c488c4dd09c62442523ca55063a291a52ac42314a91ee61f987b9216d47f61828a42a38f16ec31850cd85f22d6a625c2f91705306626e84e314dd2b5626e84e909c6306252fd211148e295622483ee948f48441f7852f24220fcc3dc91c692930be44bd47e9a08e47f23dcc01b0e811e5637286bc8e1713dc31845d78e160f64625861b239616cc2eb92270f2a1864901861701020f343dc87e916de2d145b380bb0a720e2422685a10e1e1bfc2ad857d0c0e0ac44b947b98c2e186c1708081079a2b743dc8ad5157614e405d83890b42113438786ff0ab615f430382b112ad1cce39985a08f2b489c625870b2396175c2d9861724020f641ee831d01020f344de879514be297429c85a10e1e1bcc37f923514b6291c30c8a550712156c2be8549219a252291ac61714ba1e548228949017611348d9523389c62292917c2f9115948ae37d872ea4271cdc380855aa39718fc18a84d2a3670ac43034c4b9896489c90991b3063e23041708615113d) (ReplayFast.packedGroup 6 0xc143f384df0fdd175e533889088a732c48d441b7a28a025c47486f5063e091c2eb928f05620aac2a381b708a50dc61b885468baf182c2eb87b905f2293a474d145012e0de437a85470a9223a41f8831f24fe32c46f083e70c42146494a48e98a920c7c12d4097812e143630f83f0812f4514286831f07e232c447492a32542291c37a80970a8e055c7fc8de109ad056675a8f43069a3b0204bc6f505620aac04b854720a23fe46f08158948f1804303926f088e17ac0f2924e8a1b4a94286928e8baf175c8e9450da28a1434155831f098632c42a38ff90dea4a8c6f0837d06ae152410e8ad509ae1344835929e94433c6c53b450da28a4a8c15582b10dea46a456a85471ff20df46f080290a1a188a1f8ca21148e49221e0c3c107e249e47f552a5863e23a2951d14503861522950d23705fe0c1451884dd14694a7e3888fca86f30de477a41b7a28a06dc05b837106f202cc93486210981114e2f58452836f06dc0f081a2a53b3f64111505182c601f405d84470a0e14ba474d0d711d1114e22985fe8a1b143405d4fcb9f96138c2748bba94cf0be45334c91809e041a534c44520a120f6534883d19212ece93c8030961b2c345d95255815602dc22951458646251692a914512894a5e183928585e6254a0acc15909ad4a062e692930c0909561188254a48f141426951dd879e27ca8e2d28923893c8e1b8846a9dd7171c2d543f1a3ba0fc212dd28104b6491a772c5490b8e49fc2d58de79f724a5a474d27f11d137466e88f211bb6094c7714de181024a124cec4e31339374e6e98f231bce09447754dd39ba609341298de09ba7374c1278ee493870cbc19689c293b7276427189daa537109c28c5277815202c41594b49a4ee2d2294cc0ab016a0aca94bc5690c3a3f9a94ac13709a531b630e8c6ca51302e4944529385020a1c2d5529185020902947cab524de18020e4c549039201442a3528d85e62a82945d273050a0aca849d26f21254a2605782b2a50f067c1235247a4fe3e7c2e591c50b5133e667c81250236342a642cc73248e3212942c359006123a62d49271003200bc474528381720902940c5ab0b5e172c7cfd1dd07d5251617f830712892d0614985ea94133e7c5044b0d96820cac586527f8b5216bc0cf9270a4fb0f7420247358e6a0b7a93dc3a51af149e609b9279188a135a93cc4d109a60fb409b8feaa4db0cb45934ab58c0e49b43004a9f953e2ad2548c32d152149d693a8b74a4ef22445a68f951e310f4e2cf83d2a35b1c1c2d1496d865608c4583496392c625b4195898492a346b44a88952a4eb138c5ca4b79895e2de2939c0ad06813e7e6698231168136467c98d911f3d49c62d785cd048107262d781c90a9132c602f80b5196149be05680af0bd549b62148452a4d7109c22951ad865e0ccc4b24e4d852207ba628c4a9095e2f2a5b3ca6714912ad658f8333156920f627b8c728947128c8d68c50906f393451e482b907a20dc279882a93df2d9c4f75269806203dc23451fd92fa15e44b751e5a4d247f48f2526997660bfc52151fd85f247f254ac32d065e2a52933cfd9043d499653884fb14d53ad61a383491d69495692a914505f6260a930d26124c70bac1808960a4c32ad41778982a4bf2c4c1998aa49ab30c1455b4a9f865e0cb454f4d33928629e66ac821504220814699494394f2250c175894497e702bc0c9498d8aee26345f9857b17fd49760c98162a06f066c81b51df865a46da658c05d06820b7a4a7ca3509f628ca486c90d129d30f68ef8b7685fb0bf465849ef93de2dd25b3c4a916cd26ee17c89ba894f4974253849517c127be24a8b7e87af102485b83d71fc927964f784a5092627924f7c9ef0932278a5efcbdf17a2126461e4b67968a12645b34c35986a12942498bd8986b30d424c8bc8a4bb310424d8bd493fb27e424a89fc9a0739c468183ad1cd92d1e5a3810d1541496e558810d16f9496617f9249860a492292bc2f7174d49568a28a40a3cb4794547525386ae0e6a928c5370b41405e2179016a49f089439c8220a49715bc6665247879e305a87fc5b721fe18a291ec369247946f62da91bca48b0bdc5315239a4721ea28e5d03f0c6109668e58258a48302bc28d5237a482137491b5241988e13a4611523d86ce2f0a91cd1c10ffd110e2258443017548c626e8aeaa4330c143c5521786da11aa908c05106fe00bc0e5503fa07e11da510ca471441309e6138a70a41b06d40df8030a40b25cc1768956a3bf0be45324faba3be3eaa817c0cd0be609cc8174fb78c523edc70b512fa25e1c7a829c437081141261778978a02f02048294ca99952412465b4637a3d6405c31b4c7189ea13dc63851f789c623ea448c4f511211c2638491ea94f30bdc53c51eb8a6e168a8efce1723971a3437c4a5789c6295a8e4c1ad238715bc87251b9815e14628d6c4ad17a946861e69134a3270e247c7500b879a402a1f7c42307dd3c2e1e68f0aa32318ac30984baa19b1b942cb50bd853617e2824c5b51959293627284e31499311621683ec980f192487e91da95ab2b546034c09803200bc1be4c079812139426d8c069813302426f8c449f972ed42728bca933326642bc857b130d3bd60e1854e996332c417692049963250c1818a0a93332f3c2c7899898eb06dc2a644a38946129c5f34c378d223f2a614d1771496)) (q (ReplayFast.packedGroup 6 0xf6428384d0969316045a450438866423281fc4cf0a25100e20190b8a07707d410f40f5920a03d4449502d822600ac0fa50158a1a17fa280c0cd0a014046870902d1c2d3eae1188faaa01f06a470b500b8212135a7fcc01920293e16023809a9f0706f42a44f1786e6119a286c4350a193c4e2ba91bc891f00d432d40cf88b6033c27b848f207d0b0619982c10619387607484d29b7711242024c818b8e16a20a7c2cf1c39051e0a781471b751256640849518b9387613d81da9753036c39c472d8aae09ec3964b1b97522c6c1998aae9c37107c8cf4e15817e0192709c425073938461b2853e81bf14ac06f852c9c1726bc78a8f830ab23e6a4d7c9af1e26154c78b49af8aae15547c249ab9356369a4d4c9a91b3905266d68e13029238724d5ce1b029238424d4ce0b029238522bbc5771ff226bc4d58573135126be2b6857f135d3fe62bd85850b1632ea2bbc577131e26b42c089b48aef15dc5ff8587198915de2c685769c7b02ec01381ec9bb307fc6ec4d0b823a04a40958d0a9af735ec2668d7482d305a471e4895884622527f5c3cd09a1380e1d68e029f4b04f47ccc0171f310c3e160830e9f47048c0bc8dff22d536f603b80751b79140613990110a010a860cc824d05413e66016837e9f1b228c26f889c90570b4c415491f923e061446548e391c6237427a88da9ecf044c00b806c9e87068414481ec9e73036414182b89e6703ac08a4f1b8082041a0c9c0d703253c66215835b073d3c26070821b00cd3bd62aa91550d0a1bac2ca48e98aae23a41c64ee5a1760e34005800f0e553b367668b9702fe234a766c18502fa249a75ac3591889373e21085c49b1714242694c91852207ca5d9c50723e613425c3c411087d073e02881ce96cf1b741af918493fb10b41f549e593ca27f25a4c43b06ca17dc899853e95ab16cc8064a718b9616aa534c7010e8d196680591f08cab46dc81691a48a1f01446f041318a1e1342044c3550832016403c816d0cc2196436690210caa0f4482181310111299e06690628cb7014c32d436b87ee0daa523c41308e2455a458c0db00b622c242cc07f051202ea425c41906aa0e2a41cc5a9048920ce0ba900e904f169c8d548138b9218023e7c5c90b551e8617282f70f65114e3df84530f4218943098a47092e0bdc3cb47a18f7e114c2578453104e125c3df44538f421f3c7d487a9148e299c40987a10f9e20e405b846d0a32291c3df806108a6061476644538f9e02dc41c846d0a321e847d487bf0156064422990c109b620ca409c7a10f9e20e47d492391026187c1c4884a90731e843e78fa9104d1f3e3d08a470f7e1f3c413860f0c2a184c41c82e10f2d209e52387a9104e18848e047cf8f42291c3df846d0f9e1ea442c8a678c3647023e7c7bf09ee1e84523860f0c2a1eb417087ce948f1efc3ff8fa90c1e184c40184f70fd51e86523878b0f421efc3128a670fd613dc401861b23d1299e31091e8948f0be43d087bf22ba188430d8a470f2d1e8602f805d14ce0be417687850c3e186c16f87a10f5a0ca425c85790f1d299e02f805d0f160b9c3d9861f0c360b7c3fa8803065212e42bc87e494ab0bfc90c4a4f857e0c3a523c4f70f5920ae1688f0890430e9c7bd48178f7e20ac27b84f51041202640484f7102d216642c84f7104d20e63dd84f70f9d1fc605a805f00ba0c6c16f861b06811efe3df8839060a1fc23dfc6150f7e0bac3f8491194aa42da280c2730a010ce60b783388123024420548f9922223e2510c0e7022923a6106915e91230b3c8cb47e7809e3fe4081473f81be40ea305c3051561143614391088a17142429744b98e7e18a20dbc0ad015e179a04bc323064a025c18f854708a60dcc8a28097036e112489286070562428c25f84490c0e0ac482385ff224a02ec285842f0a5e058420441b7812e21d418f8453036e151a1e9d1791ae249ec6c6425b84b602b41558fd9044d096e0fa929d056208820dbd1450dea025c0db836f0c16096c94a813709ae0f641f886210a31096e1f8861f0c42127c18f91450dea025c26185491852143412381b706de182c01283f123ca0fd42f686210a2a0e6c25c825b0fce0b6c44883d311d249bc7ec4891907a0bfc182894e89730dbc26183f1004a18841cd851523ca30a42a4889124e61ce43888445168223a416c84b891d33e8c7c683b31b1522461f887e705bd22262bc886f85fe2222286cee524fe0ffc86e850d0e211f9e6e781e514d21c42305c031192201f403d80a924b9135603e808120e213522ebc80105c21f321e9c3d31e7209dc7b3450d843a181a25cc515093e12e441e85d705f214321e9cf391f1a3e947d18f191f32155c1aa83d28baf175c5108b668a1b2d2478d8b8709b62e3a1e0c2910c01096e1ff920f07e506de1bb8ef4812f0c948a286f5012e0de41b881b7063e114c12d911b006249a494a85230c0e0ac47ef425ba28a1bd404b837906e20c7c1f891e504b60f04286861f063e1bd412d824718520e6c30587e705ee49945388a89151621bc52947e797162dfc4ef8bad174e2d8c58f83cf071208c4799460b860a0bfc51a8a2f147a28ec4a7886e8a1b06dc18f91450dea025c1bc837108a612cc305926884b7096c2a441b7a28a025c1b883790dea23a418f8453036e446c5d941b78a1a06da305c60b0f73200417b87aa8c17) (ReplayFast.packedGroup 6 0x2c4307814b068202cc01380c10c7a1e24196861522421e1c3088613223607d428d87991e1e1e7231ec6150162183c0a583410166020403f80270c22184c896911b03ea17ac28d833b046626bc42882e11ede13343de433b85c21f12060c60f01821eba0a5c0b100fe01f430a834306310306307861505c21f42042c3b32315007600880850c2a02c403f807d0c1e0d0c309911b06320854059851b004a045c0588343003a02a471e87670ec21dcc3b1876d0ed60cac7874085802208543b840118022199c04280c10296004430a8771004e02c40f78a788023021430a801085c71f5c118882e846708cc2aa85531df90046008814b1a8203048968853109a1e0429c88010c7a0cec3f0823105c618042d985a30e261a3435286430f56413c1108347034a0952321c1c104410cee060884d225a214c0a58085016601fc03e831906762d0442d85bb0c861cf414d88568c7b2004008814b1a821e04060884d225a214c05980b100f601fc31e85e510ae16d414d8f271bd6356c12882191ddd18f6008814b1a821e04400912d10a6030442680850c861f8411886070c7a086482f854e8c8702cc03f807d06320cec5a086008c7b02cc058807f00fa344c6a48d430aa60d1c6a9863d0bd50b8e060884d225a214c05980b100fe179442b85b504673cd42ab8f0082970b8c042814b0c2a030411a82ad0f02213489688530166020403f807d042e087411982310fc20c6419d8b4110b626bc2dd896d0aae35fa171c549002108d630a884d10ae15d440a414b810a18543b88801015202c41598321108503960a58dc68183187c042c011010a030411a832101c908d605880a9056615240e080e58c224462060c085002208d493b912b01820392119cd490aae34c2072c0e51a7a00440428233225a02cc05885eb0eea19e486040e580fe01f40728318846b08d40088321010a08cc89680b30162243430787dd0bd61dd486042359f060042119c0a9002a019c10e8548810b021469e80e5863602c41a180c18c1e4462044ccef13550216008912d010201ec038807f00fa0b8c3bc874d0f9a214c40087a522421f843bb832b1a2a35146708d611aaa34041198231046a030420c835502da039404480a70c860f3c336808502651e9640087cd0636445a3bcc01105c61de430887f70c1e1dd23bcc60f00220b8c89680b3016218442f587750c021de23bac0b1225a02cc2f5802703ea1dd469b4779816202cc2f58849109e1f1442385b7065e35a233cd12d0cf21dd4423477780fe01f46a48e871a2d1dd62ab882885c7352c30782e30ef24484896808100fe01f43fd832d0eea1ddc333912b0f8e08641708e530f4a446c118879d09963a4a3e3c07b00fe37423bbd12d00f601fc3e382311bb63c8412982971dc61d840e08d070f0d1dd617187750eee0c846a0878705ea1d823bac6672256350417087748ff71f443fd8783064235048e687ae8ff70cac896885500f601fc1188ddb1e42094c14b8ee30ee60b840e087ae8ef30b8c3bc87b10cce44ac70742e38ef20b8c3e9477980fe01f418c42e38f6a0b8c89687fb0ef208c43fd80b3016201fc30788050c220ccc67f87f685c71ed41908d410f1a0b8c3b34d4b90021f346a582e90ee1352e6a582190a91352e3e682211002070488b4d4180f601fc894473d9e0e155c7a340118e7a004269ec0b1067934ae6cd853d1b491cf6054873c9a0f0bdc17287b499ff17ac2dd8f3090870bd43d546678152426a19dc07f00fa0cec18c463d8c5a0b34040807f1a9635146a9841905ae18f467f8d4f01ca05b423984cd0a06199c41940119a0e00446958d3d0c2a210a69ecd070ade185440a4d2b8c2a2132683c0110fba35d2414c0b1016620a489685ea90a30c2c3e987b1065e1f8a414c0b1004e07d40408d3900fe25b46a085530b5a211a3eec0b1004e07d401287dd0c1e186442681171052155c2a98cfd1a8211cc31c8d3c8fbb02c401381f500fe01f41a183190cf244b43e3884710aa1f742ab83331a6919e689080b1004e07d4059807f0b3a17ac33c885112da155c3e2884f06661f6a4b6cd310b3e3502428cd450b3e35a233cc0b1004e07d40408d611a0e34e44d782d50f89004605886170022187c1a145d788ca0e02008c611002106be309851a807725b43c140118c2e216c6ba80590162020403d807100fe009c03e85d70f560c6c3f0861f0f9a44841998d0119c2358468a8d4501ca0b4c1aa8d3503da07dc4288d2b0076066412880110cf206ba428c07f1a8a01ec67082170376355412787808baf187c2eb477f8efe214411887de9d0f0c2c6af4d7b86161f826bad1330c22210c03f8d49010235d489688530b3e35fc6bd85cf1d0e215a6bdc07f1a9202046ba859f1afe02cc0588d7b210a44948ae5133a26645148afc8430ade20528aec81f079e446c41a4d7b8166020403e907100fa345c0408d7b09b220d28a2c60f016602c4013912d0c2a17ac0fa8d379afe155469b5133909a02c4013861503ea1f1469b80b10c1e0d0c1678d5ea18344b403f8d49010235d46bf859f10a6184442350b9a1ba429420450b78b064142851c02d20d704f426b506396d6139c4605051a40e44ea649c90509c6249259ac4e709c623f245bc8b7166a139c45a48b789c2136c45b4b839236139c649469d8d3a139c2708b8287b3)))) (q (q (ReplayFast.packedGroup 6 0x21a2010c517005202ea009c0130c1e05340104235865e2a42119cae516620cac5bb422b96662ba41958b80817f4a4c2e686008043184c94d40138c5600842ff85c70b9616cc30390470026123405f85470456184c25b823504ae18541194257978e13a426e8bb71ffa2f62119c4f10c621d0c3788257100e2f3c5e680bb05520ac4119425788b6472c08684e909ba2ae47fe8abc846b183c5eb84e909ba2f147fe8be4845702fc010860f0c2614547fe8fcb08d608d45dd84ed11ba03f41158a48846b139c27288d501fa2914115c615045508ce4f19045130d02fe05f85fe845f37fc7d1916684570b9417b8aa0838b03648c740218bfe18ac01080bfa25a172c009860f0c263f7c92080bf0a3100862ff85c700d200840e286e903923dec1d38d8883930eb41d08d72838b181c00980d91fb2181c06c80151fbd01a624190ec8043008400985ff0b96411c30380691afa44b488481291d9d06ee1c08359081101a62ff85cb208e181c00980d900d100862ff85cb208e181c0098011004206be06c80ba83230edc7c340218bfe172c008860f0e2200846bb83b71ad606bc0c880bf8bfe172c3038013096e0aa47ef82b101a606ec1f080be837710241bd854921be0c6c0e441918c1e17fc2e586130a3102fe86b837a8043004c2ff85cb208e181c0089109078a04a4764401380b601840098021017e45c438884b722ca064429291688323018402d91611b22361c1d98f88830712dc315414d8a4618aa05fc013030618aa010c4f10026184c055860f0c2a008422490bf0a5e062c3d083230f361e5c27d87ac804313c4009862b096e053405b8023017e0fac0098607015600842d485af0a5e09740c5831f24e102fe00980bf09a5060e25b814d8a5245948b440bf8c5612dc8b291690156460a009c0ab00c2008c009860f0f7e3ea4308861308a602fc4049255156a05341bf91892316060c23991868307209440c843910460d942b78f7a829b152489580c1838a4a6205fcfa909e2184c85f8816807713ac2768c0c802300ec0a68011223620c42c4880a807702fc01d814d00220c6c3ef85890fa900ee05f803b03760c240c8912d029a030400883210306162c190807b00fa058c29d85490ede07043a78e0d0eb906ee0a680c109c206ec3d383230eb106ee27080c10022009400a858922c61e4407e87508323053400881910b0615fc4084191802205344208589101d060e03d807d02c61d643bf8dc8829b0304038414999da0522038d11b029a01c4191875509be136c0c140718f3a01c426d91250f3d060e3a991250ead053627384e11036449441640c185fe004201dc03b017f018c00840718f3a137c3c94063860a0bfc3c6403b815200d6191818a803b0c143da4011803a0044898883a805302cc26a4011802200a40128015004e18448a7401d802202cc014801d0c260e5a00ec01d224a207c88d84df1069007642b80b3016202a403d807d100244b4429801d006a216c2f38341212a16dc18e875b0f020adc14d8deb029a3a6201ac011016600a401a401d802244b440080b3005201fc03e83190fc2007401ac619072d00764298857016602c403d807f00fa216c2f385b7065a37c48738e9f0f020534192875a802300d430a8801006a02fc30a884d22be004400e803b017e00d430a81bb10760c6c3f083210f0221340fb8063015201fc29d912d0382214c113832304620a5411a875b032201c42f6818301820ecc75841bb80760c6c008801d017e00d430a87e106421e044268063037644b40e08853044e0c8c1188295046a1d6c0389125010e207a0ddc0bf22be213201ac0bf00760c6c00e80350fb644ac3ec856f0fa900d600e803b017e00440318035100206ec3fb4035817e00ec00e801100c600d40dd80b1007602fc01381f5003a004403182230382457a0ddc0b106360cf401381f50166020403f807d0c1e088c11581bb0622184c896911b0a3617ac70582331ede1334171877a806b02c401d831b067a02fc01381f5003a07dc00880630f8a0cac111803503761df4118912d108d02fe30880be845708ac88e87b484570cc419587d0806b01ec03f8034817f154401d831b003a07dc008807b00fe1f8430f87cd04560c843c08d3d10020cac05f8853046200d601a8dda817f020403f85b0806b00d405f808100fe3cb485a8f2a8457004401d861f06360c8489087cd0fc2014c05880a9010201ec03f807d0f0234f4400832b04ae215c15b829b1d2e3c8479f8de51e82396c117822b08320d5405f80352329095e2d9807f1dd6173c429885b04620b0482091e28297095411891ad0d1500ee008801d00761ee2060c0350b363854375865280e314e403d807f04ae377c3458553235900ee30a860f0c7a184405886150c1e0d0c0a580c100c602cc03f802700fa07d4112827700e20ab489685eb04660c44198803b0fc50cc6196832f0f610c4674e85571d1d01c630a860f0296018c058802703ea088c13b8343018202cc040807f0bd216b403887c905c21e9a13bc33b0f4501c60fb856b0aea01c43d787e310aa211415f85390b6a06f4188878280e3020403d807100fe01f42dc8e951d3e3a846e28ea304ee0cc420c80bf091d030630780c10c2a18f6402814b0fa602c41a080b3004e44843da83330c22184c88d81f50a361fb478787ee8183) (q (ReplayFast.packedGroup 6 0x36846958271036209346cf8859081e109432f80cd1b5506ce08f8cd7023a366406b806f03ee3f6400d87391b3601f40b986e51b42086c6ce8db104f634ac0d982f7066e18bc6d986ed8ac64282372c061052a09c41a383370c5e36cc21990a10176079c11046d58866035c02d807f23351b3e00885570aaa369c7f68db2832f07f40668dab013e075c0cb8ba91b351b1e18581348ceb17cc37645959fb2335a2c8c2d70d1d14f61d98db08a43135c28d450d8b3a09220d7c05b035d11c608e8d948723169c8ac438b871a43d42a885571b66367410d90f31c99064e2928192855f00dc85a41cd86120d12051c3510d32104c0088005007a14f46d080cd0bea028c2ab8d9d052207342178da906220abc1b541cd81ae016c05d4065818e0192051c595071900f600290791b4a0d4406b8699082601ac6cd8d2b007a08344748d9d0436019c16580191c9a15442a6838d12961af417f90cc800b41e46d283511b6600142f78da100d60e2c6cd400b81ae016c0058da506a21b1c0e68da10086366c0518db30bde0e2e106864e814734ac6cd8da506a20e1c24680110d32104c143850d1b5e11bc1c586b70cea0dac6d4842f211a152c2458bdc8017004406b805b008a0734005800f06aa36a429080a3085e0e442ab8d9d052202ea1c8c0d70d32016c209839108da11c42378d951b5e01b479991410a1a3f740fb8d97052236846d1816f1b3a03348ad4521808a123434c8413070e36cc00285531b42189c290839108da11c46ca811900da185410d84690ad21252290c5ef0aa6035c35e86e5212242a20e6c6990a4236cc2a990f50bde1af437290a90c4e07dc102820d0b2236746cd853b033a0732290c0d70d32104c051838d0716155c236847108de36746ca8daf052210d48a040a38022035c02d86bd2032028c29086cf1b41148606b805b050e02ea051d02b0da61af480c86bb0d62035c34c8413017210d46d7846f0a421b546d0806b00ce366c0fb821b1b3a155c44881972052075c6d182cd01460d0c31684148dab03342fa84408d8f00146d985f50d3203343638435085e36bc6d4846f06223f4c42546c7800a36cc00880d700b61b1c35e90190d9f02ec135828d0522367c6ce819b0aae08040eb46c786a2035c34c8413148e455c1c68d9508da155c8a082911b391a661d683a119ae1a4e83c8da48c9f154c6d28d2b074a43d42cac7950b2916fe1aa871d0d8e40ac87a83a50766369482f8cd6862f015c330872b0d9a003c1ea42a580ee45d2137c2011b610656066827d03fe0eb470d415787fe2252004c09d0aaa080443d86850d5a076c2ce859f1b52055c7fa40038be21554100801104de015c0ca8009001e000c0cd8d9f0516090c124824b062e0a946cb86932056193c87a80651b4e335c2df8daf084205c40b545bf80c20a2c21888b121ee36ac06b8417205e05946cc41db8be21554100801104de41542df841f082e10843168da71b5636bc03086cf0336367c14590b31b321a640ed82cd06851b3e2f88555040209bc0eb86850dd616648198693060a0a9a34cd0330d26412a2e1c5f10aaa0804137816b00ee01d40048d9f1b2e3fc40eb83170516092c34282450d5a16742e0416b84de1cac0fc819b1b3646346cf4157840202940ab843709f243ec6cc816502d6170a27cc42b00c217c42aa820104de43dc6cf819b10f63fc4342901f049a1ab43268d9b0b8216748ff83ff1b4a37e439c8cd682af02946d580051b4e13e434c81571b451a660bb816f0b8736bc2678d9689f30d6c21585f11f9e0fcc1fa859d087e415437386d482af36ac0028da70be209bc0ab8d9702da05c46ca8daf090a3c640bac61f0231055e2aa80a5099e36bc0ba816b1b2a366407581572216367c43d86850dae1ab422084f90b851a3e08f8d94842336c4002c2110aa60eac2f980cd082600141c6902b0d1d00162f980cd0756104c002868f8da61c4a002c3511b4a003c00285f304e6033434782a50496154c1d584130c9e40cc382806503ae165466b8d9d0a76011434c8d9b049a367c438859d215a1b0c36787128d330864834468f8aa60eac13985f3019a104c349868f0d3240ac36186d721ea0e4485685c314ce11041a7835509ee16741fa8da9188a36ba328cda104e617cc0fb80cd075a36c432886970e7a0a9a328c6bd0ca243d400280648e7b154c37283050b311c4e53384e508811a2e08c811308fa005c6d683a9076236ac7e08cd68cf301ac0fd8d9a8ccf00442f785f11b56368414287188c870ac430380db044d18f631e8d71075a3de231ec3a1074e3612251c4a3096231422e7c4e11835166e5cc82f71501084e10982ff05ee2d8a109ca2f060a294a104c21304123be22c5cbf9173d135658d8b3d06562c12247cafd17420cac59c448389062ab41998b1889070cbc1968a9888a72c6c197832d15350cee19d89c5139e0ccc4f0433b9386273419589d283e70cec0f944398872348408f8e46887304b467d43fb953e2c3219ec2ed15f90cee2f18226866304a408f8e44863b0c7471783fb1b550c761fe83f71b510c461fb8b8685c7011403342a986b20e0213bc2771dc2085469342778416083469f425d84ba09dc66f820119b909de10382131bad09766f48dd919d5095e196832f152d053627184e710cd00a6014818502fe218a014c97902fa) (ReplayFast.packedGroup 6 0x3fdc7de400d82de0ca402b807504520c2c0ee8319153a1a0481986a90d7216f419c400585ba00ac0fa80050ace369a002c02b03ea15946d9855103da03ac6cb8007070e00140068cd7019600dc0b88daf085a109c6d48dab03261942065c41f01c600ac03c8dab0846109c6d48daf1b620d5426683b3071a16fc35b8d9f0cd61b148a680c987aa0166184850c806f15940068cd71b66107c0fb855100ea00da006cdb3083e01641c381f700ea00040658d991b4236c40b2834d0192197c34b8076800b00ac0fa85651b6607b400f80250176003466b800501b636aa006c025003e02ec05e802b03ea15946d9841f03da07dc2a880eb1b2e01d4003800d006f14f4322400d804a007c05d81651b3243ec8848650800f00ac13580dd029e36cc003856503e9001e0a78db301ba15940a78db301ba09ac01581ef001a36841388006801b444410d8d9b19ae36c400680371b55064e6d381f503da1c942a881f70196366c66b82af1b61053e13f8da301ba09ac015814f03ea185c1a1414f84fe368c16c80dc800f368c16b80039b2a000c00340dd9b3a09ec13a8da31b3e0c4c6ce827b1b4609d46cf827d1b6618ec368400d83ee36c4008800d20ba03740948d98801b10cc0068da6821f16cc1c385688197086c2b440c79752088203cc0c7019601e2066c2030c8103162fe8456814709241f983092111027e06480c500f336640008cd680ef09cc2f882a68013018400880bb21ee09ac14782851b3e36746d0807703361b3c0eb80c522b61a1400486ad078a41546d5859f09f236a2032c06719ad00f6219839e806f004401e8da300ca367c04f826b01c2417438c84290846369c6d98da90aa600dc66b85911e861c940fb82af1b3500de10d80371e8500f6138827f007901961368279007b36846d980e108524172001c0031b2900de10d8fc31b623c240218d9b1a560b2c2a6820d129618544a489ac80670374846400d882600dc1e280650ca61b5c063800d1b6617bc22084e5087d00362098037078a019432686b5085e10d46d48daf06aa415c425847308da36542a88037078a019432686af0cd20a0c08a902d1e66038c16b8d971b4605bc266800b826613b41e84005843608446d04003800204746cc40019b62000c0028da30002369c005885f0432366c0518dab001a41e46d28d2b074a3f8c00b854f02262b041688d94801b41e4001885f03ca00046d3800b1b6208646cd80a31b56086c6d0801100b636941a8835280030004005c1f71b62035c106873b1b35000600180011b42086c42f400181ae36c400880030002002c6d99079000a368c2f8803310be0d1c00640339b6236cc2f88271052a36942078431084a10ac6d78dab0c0636a4203831d02ee0edc03c881d0ce9003600182191b3600146d182711b62004406b805b017621640f28d9f216209340cc8d9705461a1c11b400b8522410a000cd9510be000c0028da3043636841688001024236b2001cdb101ae367442f81f70006002c6d69079001a369c36a8fdb0e72367c00d80331b3634ac0cd90a1096a154423f887b1b2a19f432381b1049a3684169810e801b002c6d681931b5e41e46d2800310be07dc6ce8db10022035c02d8557074a0d4420e838d0d7a40ac80c86d310f6367c146800d1b2a423439f842f1b5636a401e8da1019a17d4188400d9b3a217c0fb8db10aae002c6d690791b4a0e941a881931b5e10741c686bd20321aec33282d303b20034419400b8006217c0fb8d9d1b62004406b805b20f236941dd800b1b5610a40a78da706a2065c6cf90f7051a368c859908d1b5e365420e82d50e59065e6ce8db1029e369c2ab800b1b5641e46d283bb10be07dc06b887b0d0a1afc1c7846f213a36ba005c0031b62004406b805b0016369c21986d51b3e02ec001885f03ee36746d88293050e368c6d080cd0bea0b3c7748fef2025053e001843310be36c400880d7024236548468739050e0882001d0791b6236746d9855504fa217c0fb8da506d60e2c6d683bb066e08746d086270b321c0c80f86c3029e075c0cb8da3000616740ed438b9b660dac6d28db11b3a155442f81f720ea366c695833722aa0edc3428dab0dd614a42c986251a3d0dae6d28db11b3a155442f81f701ae17b42f785f11b56368410e8d9b1a56455434286bf0dd60dac6d681930a5236bc7e284211b4e0e941a8838a86d70eec3138596866f366c6958ef48367006c7ec400581ae0cdc0338337051e035c02d81f70432366c6d88011036602ec6d38005085236ac051c0a30d2500160028fe31b550cde147805b002a010c0228d9b1b4a0cdc0fb821b1b4236c40d98da706a2028c6d583538e7e36cc2f8864e866f36c40228da50086366c0d98d2b041a15346d383a5131106ce02d80d700220a3c05d84251b5610cc6d985ef085636a40d9860320f236942039101076e2f020d9c05b01ae004414780bb0866109410d85ff1e71043e83c806b1b4a36c42a68d2b206236ac1db861f158101561cc83571b4900060008007823e335a000c17301ae064c83c87391fb201bc6d78da51b36005400d80010d4e1b92000c6630d6600042368fe71f7a36a46d58db106a60daa000c06102e6015408791491b2e047408f8007000200346cc8cd7032641e406b8daf0e7201bc6cd81f703661a9c34186772066465c6ce821b1b62))) (q (q (ReplayFast.packedGroup 6 0x1646d480791b6602840068da301c600b439482cd068a0c2409a84c507e616742e086671b61030e02c8da900f236cc0508025003e002c05d80bd001a368c0028d9d00ae03ac6cb8075000e038c0168559083e03346cc8165014e197c064872921761cac33686e71b5e4434166800f0b3a0e4c2e284fb0c5a073409a405980f236cc0508025003e002c05d80bd000a367402b80eb1b2e01d400380e30056106c061862d0196369c2ac80cd1b320594053865f01920a9433686e71b5e367c8a680590b89033605e800121f61a6470d8cd68197002c0168397018618b403c8db30836009400f800b017602f40028d9d00ae03ac6cb8075000e11b47fb8daf02e2133405386b10a05030e03c8db30836009400f800b017602f40068da3000a367402b80eb1b2e01d400380e30196369c06181111fee0d146d7830902e240748a640c38196369c03c8db308360f340508025003e002c05d80bd001a368c0028d9d01d6365c00380e3005a0e7c2a880c30a4236ba065c0791b6600146ce8559019501e600680791b45032e0508025003e002c05d80bd001a368c0028d9d01d6365c00380e30832030c6d780c902ca366400090fb0d32190466b40c980ea1ca477282cd0d15030e02b807502e21ca405382cd0cda0d14184914c8143009400580051b3a06346d840798c760b6c1a1400b800a367406580051b3a01e40648d9f081e00346d180eb1b2e002c6d38431085610cc6d78da91b6605c42cf8688801702846d580051b3a01e40648d9f081e015c0758d9700ea001c07180c31b6610d42178daf1b5205c42668355014e198433686cd0015030e0cd840f01d6365c003801722a6156434282a50d7e05c406e8daf06aa10b46d440a180f203246cf840f015e00346d180051b3a03ac6cb8007004a109483b84271b4e36cc6d7855902e20a9203cc0051b3a03ac6cb8079014236ac6d98425084e108c6d38daf09b236a42ac84cd019a335c0618d99206236b41d8810f17c503366cb80791b56108c6d484271b5e13342128db30002058c2b480011b32367403c8dab084a369c2ac817b1229032e1378da1040619e466b40c9881e00146ce80eb1b2e001c064817102ca36bc6cc84350862109c0008db31b4e36ac66b85590d320332064c40f015e00346d180051b3a015c0758d9700ea001c00b80a70cbe1ae4330866d20321b9c81586cd019236cc065842b0846369c6d5855901ba003c8a981f704de36840a7859d203617020a7c02b0626092206ec0af0e2a1652065c0eb1b2e01d4003840f000a367402b80a70cda198436680c91b661ae481580af01c6005c0158da90b520924184914d1b5e10c42138da71b56156482b85948193103c071802b086610d42178da71b5e36a4266914d06aa0322006c0051b3a015c0758d9700ea001c071802b02de003405080dd0cda053c2078433086a10bc3308da71b5e36a436684cd229a0d5418580cb07a9053e06e866d001a02840758d9702de00146ce8075000e0094015814f0aa2158c6d38db1031a064c6cf915902ea16742d38daf1b5210742668316832705bc00380e3005a066c18582a510f604d420c867d098a36a481083f30b3a08ea0c6c201040e36840d78cd682eb45642d384d7032d053e012801f01760374336800d014203ac6cb816f000a3674071802d0056053c0c981751b5206348ac8fe51b3e13143634175805a00340c981751b4e02840758d9700ea001c0b780051b3a015c012801f0176053c33086cd01ba19b4071802b06aa06648ac8d9f0616132c09a41998b3a0f5426281978c72121c28d4193801a02840758d9700ea001c0b780051b3a015c0168025003e02ec0a786610d9a037433680e3005636bc0c98da9099a45341858d9f22b216741ea83550301064e6cb910d031b015c2ce85a7206e367a0a7c14f1b5e10740c0cda7091200f20a7c1751b4e104c6d5814f083236a20a7c14f089a113c62285c9090e14620bac4850079037600680a101d6365c0b780051b3a015c03a8007005a029c06e8daf02ea104c2088da71b5212142b18f1882eb00b400680eb1b2e05bc03a8007000a367402b80a1014e009400f840f017603746d786950d0200ac6d590fb20ca036c6cc8da119ae0d2c0ff82a70bda1bb46d384191b52053c2a8887b0722367a0a7c6390bd1037620e86ed1b4d028600f8025017a01e405d84291b5500360758d9702de00146ce800701c6007c012802b1b66003405e8079017636ac21284270846369c6d78da90ab218bc26680a10e2e1b246e7871d019716748ac8d9e814301e46d584271b5e108c6d484cd014219b4358813309fe051428e8181031a3662006cdb301d6365c0b780051b3a015c03a80070196037432f80a70d724064358902b001a11b40a78da70ab20e4c0078ffa829f11b40758d9702de00b4242847f1b5e36b43178415214a36aa006c0eb1b2e01d4003816f000a367402b80dd0cbe1b9c80c802d029e36bc00685590736369a006c62f000a3674003802b1b9e16748ac8d9f03ba0b34006414f800a367402b80eb1b2e01d4003816f01ba197c80c802d213e369c2ac82cf10d6075413782031b3636840358cd681bb03ac210841f083636bc6d38da91fee3c62065c61d02e900360758d97000a3674003802b22b2367c167800c806f03ac0168421082e107c6d78dab1b4e) (ReplayFast.packedGroup 6 0x24821a9c8bd030a23721a8cfad03ea0a442d5434b88fa42bc269434586320ce617f924c866f120c247431d865a293a18ccb9f05ee2a1218bc45d09f611d2188c83d194108fe2b5823e83930eac0e4430b87ba428a062c0e10189066e141819a801703840054309885e209a039c0731b79035606a840280c7018c3dc42118422129a16dc30524c50b5628e91f6858f160c8fa42af86ae11aa025c04b06b210041bf42a7899e3f92051c0a30c7a0ec41d483a31add028e05182a7077a0ed46bb42a79ee60f0c6b540a381463dd2152c17f030a23320adc4d702b6102211bc5b9046d0a8e36c811b08c50a2e1c48f9684ff12dc23441fb83f6119a13ec27d147a185413f428980961d0213fc2eb143909f69138a8a84f714d486a42798a6a15bc2ad40a381463e1a13bc0df08aa14aa13ac38100961022139c1ad21c909c650f827115660be4584427185c20b9c5d8426f84de33342dd8cd084df16dc2dc8cca84db333c66a85b519a5031621480c484d714e42dd855c84c317642d4425987c2402a124c4a9188508fe29a91d114d245fa11dc5af0b520a342f44237a25e17da108c4b1093a12a45e3420da02a181a103c04f0bad080605780ad0aca17a20ffd1270966141485583591fd21a44830861f21b907ee61b852a83f30a3c0fa40a1814227520b8c1ad0de21a6c163854082d705ac0b841f188fa046202ac0570a9a44dc0cf804904c201520f6c6db0df63a2a087c42d021d07766b783f91ad9076e6da8e6e83b30c041778aa083af0064015810283ab02b40c541cd805e06c62a48380835f16dc8f5419b843607ba0ccc32b06662d4a0cbc42307d506561188b7a832712641c49213200d06362d1911f0619060654a8aa682f720f465c416b840a09da004c00920b605ac2c18579197505ae82d816b198905d65a88ac705c2292a0b8c277040607ec697416b8a76416c925406580ca160c903414f805e0904123828d0355052e0158017039504d612c8540824f1734840411386ea11aa088c31b0681043e1ac83f2820313ac46d40eb805a006c080400d801a37a46ea824d1bc5037606e8e05024a342206ec11b023e33da066c4f3190d032e63784f7191903266478c71193d030e0618e49023e348a061c129023a3432053c3890ac1029690a853914bd028e31e83b91af1028618282eb13ce18544e3409f9a1610e204ec12f0616135c1e689f280f316d42ba85f680ef08c41604075898211a2032c5830a890166018823f00af0f842d74055812602b406a8ffd0485014e64984eb18a500e6202840b006f0354049401f8b6a14e40a5400f99f204840968126801b003479282511dd90036129824f1dcd002e14385fd056d00265f58fa723322ffa001c5e10bd210bc2d740018002000a003c1d105bd000600081130c42000408a4005885a40fa000c00719ae00046cc800508e1001e3478005805a002c6d9800f030200140058db3050e36841488d9d03fa0a4c6d1828d1b3e423c002800b1b660a446ce805701d6365c1498da3051a367c185819b050e368404f8009017201d400380e3005a19f481990210cd61ae411d813508321674006400f800a002c6d982911b3a0a346cf819b050e368404f82931b4602e40758d97000e15442b18da71b6208040c9866f03ad002e002800b1b420a1414082831b46367c6ce800f0cfa007c2a882cf03b9007e007867d000a002c6d082831b3a0a146d182811b3e007c6d382cf0e35007e00280b920e5003e0758d97000a002c6d082851b460a046cf830b050636740cd80090172001c071802d204219ac11d81350b3a167c006c4c507e636a2005c005017200b4015800b1b3a00346d3800f0ace0e7c08881f0801f00346d3800b1b3a001405c802d03ce0e62006c00b1b3a003466b820f00a603ac6cb8005051e368c04f800900ea001c20f865f0d2e0d1c04f80771b6100360758d97000a002c6ce828f1b460a246cf830b063202b400b90911b4600046cc834b013e0a846cd821912c9002e00280ad002e002c0fb81ff00c9002e04f8009000a02e40758d9700ea001c016800b1b5e10840068cd7001e369c83d809f054a367c145886b1b45003e04f855903f2366c1088ba91b550036004805701d6365c03a80070d7240ac32f9019001a369c2ac91530e52003c166839308da0462006c00901d6365c03a8007000a02e400690671b6211fc1e38dac801b195c32d855100720152005c02d0016105c20f8dab0146369a005c09f0012002c6d1800901d6365c03a8005017200b48268da70ab221aa005c09f0b8636c2004c005017202b40758d97000e007c012809d014a05c40b2816f1b5e36646d18fdd0002469c1478db319ae36846ce81ff0012369c70d8195076236ac8188dac801300246d8400581d6365c016800b0186369c0028171209a36ba002c025003e002c05d80371b3243ec03c8db30066368420b80a1017a00346d180051b3a03ac6cb8075019605aa01bc0791b6600dc02c40a3890a3ef202cc0eb1b2e059406580591b5201e46d980a1004a007c00580bb017a00146ce805700ea001c071802d0056029c32f866d0dce032415285c51b3e167405140cb8186369c005802d20f503260758d9702ca002c0618da7005a18b483d80051b3a015c0758d9700ea001c012801f001602ec05e865f0dce029c33680c31b4e)) (q (ReplayFast.packedGroup 6 0x26222e1c8390b5917062358fa509a516fe31284be8b7b171c2ff44ff81fe13fa2ccc0110892486c10690c28b0b2d142c18b6c8493127412441418c4a30a42c1833881d303a40a044ff81f200c226cc30512f51336073814888e32cd423844b3917a13b45a14421899a1362178c2f10b0a236a16bc4ff05ae2ed2207cbbf09da237a1fcc4b308cd07ee89384b303f50c3e1f485a8849b08c4384412f86663ecc34f863509e20c3c09784d2835f43fc12681ae8203040420742358842235a0ccc235154208d40cc8b0e846b0fe419582351591165e2cb8a2d05f625ba2cbc2f70602251a2cad0350ad115ee2bd8be88b270bcc18389548b230bbc56345878dde1c1c8f5458589be23522b3c60f0acd15c61828bec8acf186c055c0ab251a2d42264c45d099211da2b1c0ed022600c2286c50d09da139c5dd450d91ba139446a43f790ba18fa0bac50d02e9076e057818a812b076c08f809519d20fdc1fe8ce68ac3363408f8e7e8abb0bdc1758a0c8a1b143455082e71459088611190830441071611181c50441124e2c2856d13151086470849311b1026606980988047008c210407d804601f2106c0230419156e0118ef2824f008c093450f8046143a010c0230041155e0118de08887008c22145418046483229ec02320c914860118fde8a33008c7dd40bb804602ea018c0230061143617c90f08a07172466d4501a0de186c26990eb0f9d13fe27584e911a913e6284906f0c361f3c8758d8a89b32f2c27388d6899b13ac27188dc8997142485f448f85da2d3a130c3e104c112261768b4c84ef14245d98276881f103c5e444198892486c29983d701a21d04203801b1fc9040626e8100869b0d3470b440f89c2235a1bacf0b24a10d361a686f886d317242d442f189da13845dc42d186da0dd402c413b97aa48f45f6405980460dfc863813b00b109d61b48b4484df09bc20741dd8a1214b20dec2751ff903061b68466816b47642c490fd1b7102ae18282eb158d02560ee8ce280c314e4789405f9a1e04a4725405d823e0474692405b8b6a42f201ac09502c5008e011803500ba1fc402d405d860a0bac3e5405b806a016c52a87a880b70bdc01140358c2a02d430783430046018402f805d015600d406082f100b60ecc4158e5e80b7017c02e805b1a6a0b4c68040c180c2017c02e805b08320b441678cfd0766394201ac023016a183c1a1803500be016c3e081bd0ebe0bd40b58a7901821e120ded12b0f421e12055c0350f6e203417082e90f1e44ac3b44035a2de1844309803505d61f0a01ac06100ba016c2b7803508321eec1c48e77023e35f201ac06105e23d741c487ba804702d4055805f00b6008c3fe87e5091e122411282b7037a1fcc2c080350c2a183c3d9834308320bc201ac03514aa1ffa01ac035091d129e0fe8d28806b129c1648034896b047468d4035815600d48b444a7804602d4055805f00b6087c19082b6891f008c05a80ab00be016c3b282b914f1122602f805b044605ac3b2441980be0174189c2d1059e395a178c05f00ba02de20c8f1080471f942448625016e017c02d802306261fd430f861d0f6647a43f582f10f1612643b2912b18da088c3f985c7034a160c7db87f88627122418987eb0c42123a189c7e5091215e402f805d0932129c30d82df100632c4194900d0b6616ec3fc83130b55129e244848f85e61eca244c0b500c2017c02e87ff0fca184c3f5860f0c2218541a187f50f660e244158e5f059e3942243c5b50bed121629a856b0a7d120e2418485197a161c5fa44858afa15c45f64483931e26b42b789b0839307246c488211f1511fe1368f7088eb3bfc1018d5083933fcc0e48d7c870b0e149284473966a3124238c4eb123901f603e80ba882f105c280434d8d1a09520c8c3a503210a7e7bf8f8f07423e7210cc21920f90a5e14b829f140d0d261a4834d1cb511be2378afb12b60c0c556446f88de26b41748b9e88df0bc4176897a88db11b4237889905e22342237c2e9060622b2236c86110da0bb443141db9b6a076c6db83fd1cf511064da89410536260a21fcedd1d9e15647564439878608ea219c30505fe28fa0b9c44f0c0905be196863482db2ec417b8a8c81130e2404441698982452a0b3ca8305ee2e720b2c16502da059c0b98e8882cb05a40b2816f1c8505a60b48e388863047c08d8cf2885738040928d00884b32a4657442180fe467220fcbbd181a0d9c61540f5957e2bbc1c48ae681e703d407988ba883b2234652415382a6134220cc2d31cd10b5e27684e911ad07e616b81f8882b47ec27584e911e5104e7ca8f1c84df11b45bc849717cd09b6137826c88231124303840901a6101a207cb7917c212b463d44078812381c202440389ba2462200c56f0a6a38421cfc32511a20c841cf43c98ade0e2437786f70df61b0413c922107910fe611a8b2287ab137446243c785fe28d21e2c341050a47e21ddc30507750f0e2ed85a8877b23442758b74872348bc43f40f5912e03ce1c888d30666226206fc0df031614b2078c0f501e603c453143bb85ee28aa1cfc2f711250e5e17b8a7c87270bfc51b42399e2208e47974391865a0cac457438f89d648921c6c38d1d6617c476b438d8bea17bc75c438ba0c613ac9164387870e224c1828880870f0bfc399436b860a2e621aacf9920d50a961528b9102fa) (ReplayFast.packedGroup 6 0x5f48f78b8c858f0b1c24145ef88921032052c5bb0149064e2bc8192839b00640e644958bde1252038c07124b112a646481851239127644c817f155511c6254849d165510b67ae8d67074e3d4a1c1c6b511dd0cf680583ed021210b2038c32100e104be027838280e344ac30f831b00e204bc31280ab0646185c258833d08e2482c89290d30ba2156a238c69908e213b41828aa288e322ac44e8365216d0cf600884b10c521cc438686a108e2482c20885b3079a0bb419e900d0d120ccc9288b1c867b191419e4471802212c431487310d420bb40a6867d08e213b41b29051119911c623889d68cfb234c2768b6480e301c435d45d984660c1492f407180e200443128b790646063c2608edb08d2047483f8e7e80e30b0c0978071064604bc182923b0d3a451c2ad86070cfa1762097c61f025d1ab63568ae0825f04bc138460b95e6138c570411181620442264c01117fa3edc5f7412f8c3e04ba14ecc4d09ce2402097c61d0c2e0c6c31280ab096207dc3648011053a182c36380110c521cbc36d87310d420bb481e812f16fa496c2648b888d930bcc6ac42a19966138c632429d8c521cc438691bb0b6e43fc19b833b23d60a747db829b04620a82363c2ed16391b165c184db09c2249a35fc3050d7d1b0e36184eb09ba228a361cad709c2227a35fc8c909c22e1235ecadb09c62bb235dc3230b1d1ae6182869c8d6f27c427192308d6b13842768c1e8d6729dc2718a5c8d630c145d146ad98c231a44fb807716590aee15b814684c7098c15d46a9a0fe11a233cc02d07d9178e1798ab28b9f19e427685ce8bb712742548c3e8077178c01d85da8d4f1a9c48084e911dd1a9e27584ed181d1a6656884ed114d15b62b6890309ce313a2b6c4e309d6248a27ac56d08a5135615e841c88a7114c26a414783e60892072c9a9028e0394742448f891e1a62065c0cb09ea31da34dc65105da0dc234ccc0b11f9178e01d88fe87230e4491d43c1844e08941e085e28d2f293452c84e914a11a3e11984e915a62d941958b288ceb19d456784e915b11a2e57884e315bd19d627284e31595198e5cb84e316ed0e46176839109ce1a2a330c661120e13a447a466189d613b46094651a3ce13ac4f44645a4a22eba2eac89909d62a922c7c38b05da15ce33a8ad909ce227a247c4eb180912261798305113111c6588807716c10e4644e84e511490dc61b88acb09da227a1b8c4eb09d22272173c66309d619820a6cb5d09da23220a0c391029a265a008c01106e205041738573091e1a5a173c37102820b9a1b8c589002215e40a0836b16020bb45d242e786d61224561401186d61a043478321064611c4347801105ce0dc42c781c10dea13fc165458f8af2163c0a0836b0d3111c62bc814108e219442ed88fe88e315e42c1858f0d1e050431285d5071611c434d8fcd06de17d425184c3031e19047698ecb20be191234dc391133111c62388c548bab15e42c7814106d600442eb920b21a617542ad869883f714140fd469992ba0bb44be441f86c6107a34bc36b158615cc562414182820dac340427185e609c22e9c5d311e2137c48b45d389da13846104271860a2aca0a0c36b0b1e16240a085d30b062be489582708d0f490429742718b120504312836b04e1174e1b58686810b02143748d6b076e35da17ecc9709e631fa0a0c58f06d60b9c2a4814105fa07042b8c30525090bf61b582fd0a8e0dac2a4861d0cee17442e980110ae11a5627684e115990506173814106e2152431280110d1e06e430e869389fe01d2347c36b24b11a2e2768ace8d1327745cd807716311a164ee8b9b04622c6233cc91309be23aa173c5830cf105d645384e715d90506173817502820dac34281c10b250b9e0ba82e702820dac2c785890d0a0704343c98105da257a0bac17505ce0dac312858904e11a162a4814085cf05042a482e706d618948f081c10b26163c902439189d6138c43442e78282152417381c10c4a185c04b836b09d611b2173c6250282185c04b836b09d60e4417382ed11010e461c888988cef180439285ff10f215a233ac4eb246516162758860867b0cf45d041418cea050433b83230b0a0bb427588c88cef0dac56d83230ced05d61b581748d0702b493546818c4a02aa0bac62502e919e61b582f30cf119f605681e7249d19e61828aac8b0b0bb42c2467789d6229a33ac36b0c4a160c055466f86360cfa0f7c19d03dd19b605782b685ab0b5447d84dd13fd15c62b880ba8cd30a1c11246678bba0faa1c7c38f2452221a332c665238d070e37a81c30061199690a84f11fd5198e4c884ed10cd198627488648cbf076c297464d85fe193232dc4352369195e27683868ca713842768c1c8ca30b5c2bc803a8c9f0ac4093464d860a28c2323d1131c9a16aa266cf33099918b60f78e4d12510dae1b5862d225645dc30f88888c8b0ecc690464182fa247a31ec2f9110918b630f8305060e47f2313c30710c517f64dd89d48beb3f2485085fe8bb3113422280ba8ae3156c227c44f0c0d0dae2fa861f0bb218941b585790ae117d62c1856d0c3e0c145a645f1893a12a461c45ef8952127461d45db89d223b22eccb990af22d2a2ebd20b08921fa420845c5a372101a2bdcca309c6315226cc30709b1124e017801b0395107620e8c8a885b134c216900a858f0b1c24982c70af6))))) (q (q (q (ReplayFast.packedGroup 6 0x19b608e8ec08cd308ec05c87528ad302b405785e889eb13d42b44287850e0ada2b4c33707f6481c2a243b59ace04a4762422b84560a44334422b8bd219b40a34181845606041998a9516290ebe63491bf18c90ea63728afe85db0bb436140cb81961d3a1d1c5690016089214fc5790b0631520c8c191075e0e8c7bd83a91eed064614f81911ef20eac7ba43a3876a0e8c7c5469f9ace3d8c1d68f5c8d33002413685e11f0111fe004847e86c71e4c1b18c568cab195470b86ef0de21a7c38387210d5a1a5480886988cab195463044ef81e613ac11944038806311c270890487ab0f5427742338466497c196832f152502862f086ed01423bdc79882511be101c6113807104451e5e2d7828d0b511e56619808712710d8e1b1836718591e4e1b283671821127690b876720d60f8c8d140c98a2a03220bfc17f02fa2e521aec35d02b21274760479196120bac5d845d981e60fec27585d88f1f36fc3b0424f9e5e3d141278dee89eb0cdc27a83fa8b8f171c311478d87423d4a3c5c3ab074a3d3a3bccec7023a39aa3acc7790eb116262c482708d1f3d446b283bf1ed10dc6328868f065e0dc204ac0950ef71dec479478980220cfc1fd81218242399408f8d64824304840968d008f0b0cfc3c283fb0f0f10c406e87291a011e1603285ce80c30bac030451b8a3614ba3c1d14b20151dfe008923e8efb1dbc02e477b89c2308a3bcc7610ef20e8474d8dec8ef33af408e8e5e8eb3398c08e8ebe81931d640648e67023a3b0a3bbc0ad03e91dd619f818f03321dce3b98129023a34023b9ce43023e34621a9c18f06a51dc625d861309851dbe229856f066d170e1cc90a121ba02e42e1435391c60d4c761476d9dd632042e38de68ed7155c3b4d2710b511d9e01687508ecb184428a80c3019201723b1c4c1013d1d8624488ad05d623421d3cd65074e3d623afc2b720751d6e7dc821e8eb339a408e8ec48b270e7494185928eaf0fa480547558b72329a15ec26d0bf1032615e80c88ea70904399475187d241aa279cc6b09d624e220ec3df0b5d0bf62398fb705390af620e80cb0ad60af417e40cb8196326c2798c82883b1d3c2b5841c8e9f032c656431189c232720bdc83d02f60c442798c888e5739cc1d08e768c8b2aec3228bd1107e2c82256c72b09591d362708c948e83021438e87108407336410180e48e7b109c22a471d88ca1f9a0e4c1c919c50f4e1e9917922fa1c721dcc7410e7a0e9c1dc8f568e833d3c6ae83ad1e991cfe365823a8d77101486e8084848b09140d14253815e101a104cdfb1e923be46c68e7f04a6082435d44759efe0f4c23a8d8c8e7b357c1d08d628e373b6c08e8e7e8ac3158409681211a1d16c645684e715e9164e7f385b08b2329c41f544b58b26263c2c98590895b347425a811d1a223412137c4ad04dd1c56258871a8ddb1c5437644ad96f212b22d8d1050b611cee7ff85aa8e67000c2d5428d851a090235dc6bb127518ee31d86228e5b013c1c041fd8e5a07f41018d568e5b34ec1078f0286bb0d7416982cf1cc90d7672a8f0c80bf44141ae405d80ba017a392cf7f1b1a0f4c1dc8e131f39167e016801b020511d61dc8fbd1f3908566ee8df30b3e37d2102c2150e4a08143964215842a080c23a8f1f0b3e3c52105c20f0416080c76f4385870a385a38acbf70e291cb64b68d388393351c1288d2c810b02140e4472b823e1cac68144b5896a340a395c3b9074e39d2394c125023e380a2bdc5750b0215ea392cd831aa2167c6c9471da2f2360238dc49b133d1c664cf89610e32043473b4719933e0e244d844ad895a126c63d40cd815e3f62064c0cd01911c5e59d8a04879f264c1e789a28e2b3704600471398f605fc4874703846227e2201c4eb0805032663c8cb709f60322066cc71019a032232acc590caa3192103c04f040e00b408146ed97e22ff2329c2f10e06194c38986ed2192138447a4713982a138447347059b760fcc7f281db24451c0e26f84ed1236242486489148ca7194c47646eb8cfa12cc37584ed1186432446546ed984a2ee48648c1c8dd72d945ab8b4321922d7a374d21b204e36ea0ffc1ff07f11b9e37384ed09be21da373c87309c227aa367c6cf09da137c45a46cf964a138445946af8d9e2d6427088be89df23042708b6886eb1bc4386837522750f7627885071f6a156c90f43d189de1abc1e841318262370c1ee813700610d1e1a385f88dcb16dc2dd8b008daf192c7d846d582ba024c22585328da7272427189ca8da322942708aea853b0a7427184eb12410f5627583d484eb0d9413a46cf89da137c46246cd8d9a2d542728b6a8d9b138c2748b5a8d93430c0ae85ee893343ac31f42358c4a23dc24c82348d8f26f427189be8d03289c2718a28832714e40c94011802212c4340436f86de49f22c2c58512ad004618282f300220c1c4a946bb821a24fa34ec86303f713ac4b9401d8822434c9059047056210bc05d401185e61a7400e8011060a226427085d503f62aa234ec2f3003a0c1455584e711311a664fd805b18bd1a564ec8b7316de0654589468985fe26e2322c56717ad01c614181f480c31a547c64011802200761919258802301c400886290e6e1c0431280ab09120bcc00e8305155e2ac4553853900c213b4273819304e22a8c2708aab0b662aa422483d90953156c30244838952) (q (ReplayFast.packedGroup 6 0xd2e8a1924681370ee48ff822714de103204ac04b0192184404a809b05da0b2a188c6871fb10bb6232902309ad026e165831b0c3a41fc2328788812b012c064861106460c6c1fc82ed059603fc80580951fb2408c381409587f20c6c00883fb06420cfc19180ff20fe402c1528011080a026c04a42ed81920fe4308831b009600441fd8321067e0c8c7f382ed08d60fe408c867b1fce00441fd833f204645ec084875885db0fe41dc8423054a42c4354811703e200b488642a5824214a43b941e787de1e0c084852309a5012e18d86112256012c0f3861d06420c8c11c834b07c2100c127c2ed07a9078e25f821103c61ce41d3423989de0dec055833f02b2078a0f3c2cb2256012c18d8321064608e420e872d06ee093c0f382a186e2089a127c377040308041524239a256012c19186110d3610520f1c4bf04223d420acc363091e0d94336404b8192184418d833f06420c8c05581e3224e11a4235848d06be0a840d281b502b20d2c2878fe700963e641ed83e107fe093c78285ab0aca08e43b083110b121d32188c5830b020c42127c1d50a3508e62ce855103ee1a7c127823886970f0c78285ae85430b2c0f1c2c901fe0c6c19082a103c60882169cafb05d62e7a152c37106ee087a150c0cd0b563ee41209291015a499a066c5650441032618d833f06420c8c06681a5059206d40e081bf01920d7416986110bc20a942778473069623e4150830b07023d521a5c4ef0ada10842bd83670ca90a96123833f08d60d7c23483cb031e1094152817509060d2a212c5e10dda38a40918ec6854b063c2d886ef1f6619a41528ecd21c218d4319851f084919a675786e51d8916c62a2910323861604664434b9d5e0bac34242d386ba00441918053019a0d7418d82c9064611a42c984c100220fec19f834b031e10ac2d882190ec205fc16945938022231a24ecb370462280a1aec0c9019a06fc0e081b506420c8c18d835d093a164c2e2c41d0701164e21084ef050e0cfc3568037226e23e224ec31b064203340da80c906ba070416481a5064611ac234835f0796127430984f5031e1d4c056873902321d9224ec33f0012127471344f587c242fc94d85c4893b063c0918ec4879712340cc833708a61dbc27a91c30c261bdc0c0818f0d820e241e581191bfd0d760da831b06420c8c308861d0f2e0f8447c85151fce0c6c0e080ab0592069419f832308d60d7c1ff8469091a05641ae817b0d8a019426a435d9ec23d6c1d58f6c82b30cdc03283fa81930c8c472831b064603340e0835d059206fc2c9815908d60dfc7cc849d0bc2004419f847f0c26063c08b80c88b2700441918611247d0d7619080cd03820c8c0df81b505920c6c1ae850d08d62392143c2870b2514367cc85570cd10d760e081bf036a0b2418d832311ca11ac7cc85570b5e0f0c12f40cd819a0b2a1a8c5e30ea616ac949875a819b0d741a880cd06420c8c895859f097641fc0c7872d06ee027a261c0ad0ea50d761a8850d019a0c6c19f83210646431407f818f20fe0d742bf84c30ee515fe33d917b1fb20ddc20480af23720db4084910c8987066483f818f0ef90d761ae822086a3184c1a843778cf645ec20643518e360c8c22880cd0e360c6c190850d0e3a15341bb832309de0d421aecfad0afd0d4619f818f0986128c0eb81030ea60d44073929306b91c76286831b067e0c8c00484ef0986128c7b4471b8a1a033418d833f218a184c07f82211f5a15fc00885e10e2f0fec23f457f8b560a44399450d8c22152430e831b01560cfc191818f098209bc83f857f031e0fec19b85830e3511460088052872b29bc10f437194de0adc070840c819b0b2c19180cd11c904ae1dc839d073602e4057802f0ebd03361b8812b0c220e542f0831b067e0c8c0c7907f0a1a03343768778819b04ac315850d06460dc4095861108a20c6c19f871d019a00bc38b40cd86461c7428680ff06e204ac308845106360cfc3568071019a0e72286c31b064605621cac2cb0646239418d8323064204ac895861106e2056419f850d08a20e540178ff90e2f0e6c356439581fe44b42c9875309fe02b405c87571fb21cfc1dc43718c2604aa12bc1a71d6a1702100d293043d0566079923b2406139c12b412b85960c8c3bf812b0a920c8c472831b064603fc0c784c104de41fc3b18fd901b20562095c45106360cfc19082010c3a04ac14383710a9a013c1be8c0906b219a21b8c0ab06f61ab2143d0dd0b860e5411d412b8c3a080418d832301fe152409541a1817202bc39982b70342087a095c18f067e00241108ec51f5a3b3409585ab0ec22b540bf420186420c8c18d819906760fec30e84530af20dc407f822101363eb42d5800d04020a1a127c21d049d0b4e72182d31d5110c638b8edc885710c4215474f9cd6047c6b44703a2f61a1a336c30505e62a8a2f3cf291de209446f645e38ad20a1c3af8291043d135e8bd853282b30cfc0ac833f0e36135c2bfc66d1cc9135e1fd83370afe178a1f4c5e70e0504e609c83e909ad1c5e08e8e828e0701fc19f88530f021f8442d885707f6439a1d6cf5f1eca0eb46b446e58ade160438b8cc8875f2fcc88742a1875e138c2128ca90eaa0a82361cc630e062cba322c64517a50ebe1d78c5b239d191632289e28d5b1ab43c58f4d076e3d5a356cf5d0f1a3d8a20ec14f0839) (ReplayFast.packedGroup 6 0x12c22880c901aa040616581c1037e0dec1c083590821035619182c9009e167c0d840c986360c8c19080030c221db4025845100220fec19f80ab0192035433d85ef06b903567e6832106361db430882cb0202112406a840482030d8c066cd5d024a3882064c3210c220c8c16486430e4e089c53780a18bde1052025c61106360c84001876d00220fec19f804b0192028404d91270642184416586770156174489390590aca0e8c08c87868193012c308831b0642000c3b6801107f60cfc23583f9059203fc83f86431fb20a9406685fe8137011482f91b31fb1012e04d80a10c22012c23440a18642000c18d876d0c220b2402784650c863f6430e907f0f11026e30884670097187426040398072048c08e8e008073386408d8e42805b062c299400386360cfc0648039005a0664001804b2256026c2f086ed014238a430981a08143184c2f086ed06420c8c18d82c9009e0404095837b0e5a1b540a780a082570bb40954101896e081a04dd12b06420c6c04d812d08d20402096c09b22560c8418d84b702030b2c0df823881370b2404d4003863600b40cc8039067e0c84191804b00060b240da81bf08d6040409685e1250e1bb43228f551c5211847b5412d88d61d4c05680b9012604b420682d68203184c0cc833f020217843768e290343046c08c8e6a8203040426187388203066419f842b216207c42698100800700b4190804b0636066401c80c9067e0c8c001862b0bc21bb430984b70256046410081b6825735a43a7812520fe38a2001c02d06420c6c01c80c9064604ac23382cb0402000a096c455226e0402001c351034208ec00185ab025a3ee411e85331faa087a100c37705ad04ae064804b096e00b4191831b0596040412c82d6809702ac016c03906360c84191804b059207040df812b04560804129837b070200b41ac861309de0cfc08b842b0cf6417c2044253863600e402581c104560804315831b064600e402581c10256032411582010c2613bc19f82670d5a2ea4129426788f6384c32f839c84a70c6c01c804b038208ac10080c9064604ac30984ef067e094a115c31b067e012c19081b500720a1c0e081bf025608e419184ef0d5a2ea418d833f00960c840da8039050e07040df812b04720c8c064822b0c2613bc129c6ad02320a92115c33f09de002411542398b8a0dea115c6ad175210b2100c5e100220cfc38b412b8192012c1649127007209fc311404b85960324025812b22560c8c0c181e38b3e1cb204dd12b06420c6c0f1809b06f5078e895832106460c6c25b82ed03c607543998fd50eb5078e299852d084e08ec1ff914a825704ac16541b79cd6046c714412b82560324025861306360c84191809503c619ec8bd9023069606da0f1c0390192012c191809503ae01c2095c12b0595055e75d81231c4104ae064804b0c2600e418d833f06420c8c04a84ef0256055c8bd81b7a04601042978fd9201649020abd17b21ba1ab2095c61309de0cfc0958157036e16b47dc88390502087a0dbc4290475055e19f861309de04ac0018423025b16ac0968fb908aa038410f412d8b563ee410040038006178a04ac4b708cd012e01c80c906360cfc025809500220fec16585e104da0c84191804f025a06dc33d815722f610243f34157a046013c0ab83590a6614bc1be83d70a0a12fa0dbc5e104da35a40db81e31f923d7c1d88f6b0a5204a476341e3875a0d5c1cc825306f906de86e8157075904b623282ed1ed604b46b440958a920252001c3090006077c0d14095812a0c8418d837b0596026e20e872c812b00e40648321059603fc176822104563eb42d5404b80720c6c19f8095009600e4190832306363f3400482cb0136170c017828681370cfc27786ad22f610b2025c03906360cfc0258095802217841fd854d08fd012e16580ff00720c841108fad0b5615a47ec822a80731844055804b00221844191831b012a07040df809b06ba00e41b8838080730c8c19086110096025404d835d037e00e404a80c90c220c6c025801107f60cfc06a8ba906360cfc064804b0c2200441fd809501aa026c0e082c9064606dc13382391fce112c0f14267a48e42bc21541b79fea0fbc225861d03c5035635691ff1fea3f9c206850504ce14ba04dc09505920324025846b08d2026c83a87390432417c29781b70b29026e18d8323019218440258095059211a4235801107f60cfc04d80d50a520a94153d0b10f1d026e18d861100960254164846900220fec19f809b074e10aa04dc31b06460324308804b0642026c04a82c9036a0704153846b224e0abc7cc8409080e099c34342af859211a4246846b06be07040d283230636150408b82af242e1e12153c46b08d2449c00883fb067e055c1ac8fe704ae043c1d38563054e14bc7f08786874f42c40f884d2821f0d640ab810f0cbe0fca04dc011016202cc1f440958c22012c0088549012a026c165837b06460c6c39683718616100a04dc2cb0136032430880950636012c00883fb06420cfc19183710cf60f0a1b8c61106460dc41d380470787102c20a43a78206039c1524371880a105204dc2cb06420c8c04d867b012a0324025902322f60d2e206852f0b3e311204dc2cb012a0324308831b009600441fd833f06420c8c1a5809a86bb004420a434b884600441fd833f0b3e0fcc1a5907f0549))) (q (q (ReplayFast.packedGroup 6 0x20e20cbc1b7000600442e4831b05960c8c0cb80ff0b563ee411042299f72172414f82ab252200bc114429f8c0a45ec10f41978c32167c0eb80110c4a05f40cb84bf03c61b2447c41978b92065c30292910f9d05f62cf8dcb0b9213e42818501097a144484f855b0c0a05f4055427f889211143e790010a2641ba0cbc1970ed108a64fe83f6836f06dc310822884b712c4178422984fe096c114848d059211a212dc1b70452123413f832305960c6c07f80f9053e096c2338b7904420bb40f28227056e490406f429f88ce41ac143855684ff06dc30f831b036e0dac114825b0c421894124847113de27942ed849501e7477c2dc80f284cf1d442a042539fae087a114c1b70c3e0c6c0db822904fe094c16481a506460dac235835f0c521cc437885450d7d094e13f81a5036e0dac14f86290e621c34129830504cd0a7e114911b04fe06fc0da825b06461d9c27f829f07c21e5a14fc50d08d509fe0db82290646096c1b5827f053e0a9c35c82cb01fe0c8c11081e505ba0a8423282ed0ac10a861bb82a0854f0dac31086290e6e174c35786e70e02192c7d882f10ca610ec1c1429f84fe06dc11482cb01fe096c191911b053e0c2c144429f86d618a439b8701060a402c19e83590c4247fc2f0923b0cfa079c25982210dd6021416e8bab1fb610c213fc1b704520c8c896829f04fe0b2c07f841d05110a7e0db8229059603fc89683230eae0a2627f828783c2088213fc3050d5d08a6191822884cf2e7458c89dd173206545cd42538c523edc39886f121ca1ac2098d115026108a60db861f0636094c0db836b0c521cc4386826704520c1410384eb119508a613381b706d618a411487370c961cc438686f119e20d7c1828651040e13ac467824f1199099e1148267007609641f082cb036a1e5a114c3050451099e0db836b0c521cc437890e5034a0b2c12c83050ca1096e30d81b684a70c141ea424f8cb2121a115c435047508a646484eb16d9081e34a8b70836f0c6c1918003002206dc10384890342138418282f31551068626581a0840f06dc12780030022132c34d415583ba0b2c0aa8d8a8403055c7d741b786461ae4008831b036e0f8419181f1a0d600ac3cb41bb81fa402a0dbc323072106c62e488130bfe4a4401781968343142426981090b8105fe58b84e3162505f61bd917b07a505660c2817d1249055e1148056829f33046168cbd198e477464a412da4de05ca034d0dd00d21342095c17f11a1043e3a5863282033174275893081e7116485e40d58b66336a068c46503c5033625f8fbd07a5032e08784070812034434340c584ae0d5204dc449081a0aa42034095a20a384c2ff408990fa1384500404b824e12a2022d0dd0b8600bc3b44003818a02540018321064602240228101232101160448003012a432c09580c506420c8c04d8449009619ec02281ba8097000c04a90cb0256026c22491250642012c04480c50646032c0ea81db051210241ac8381003206fc0fa855b043d032e8619223097e11f4117409b8636012c0448095219602ac06a833f0646063c3b8812c8113000c04a90cb02560314025831b067e0c8c90b80cd0c56184c0c1809b0bea063c1e082cb204a02240c78039076a42c40f883a71b7e0d4c0658e2502463b0a065c0cb0ade1354496408981e60664229877d030242c404440cd812a012c0ab831b0006025486580c506be012c19f8323031e026c1e082cb034a409423483cb019904ae062804b0006026c095837b18120704038412b8006012c062809b064602540958f99029e184c0c18117031e08ba0a7c003009604ac04a814f02af449c311412b83820de4095414f8006031404d8ff91f320c8c19080c50096000c18d80710a1e1da43bf40cd854e00e2062c0031f9a0254025832306360314315861308d60b2c8c8826709de053c0668449081a409486940cd867e03320a7c73900d6113a066c0cd05ae053c6ae83b31e99053e1df83a51abd033671381251acd031618d83230642000c0258095018a053c05580cd0892103433d86ba819b02ac06a833f019a05640d08fe102ad06861b1829f0af2107a0acc0ab01aa0cfc0ac8f52819b02ac06a833f019a11246dd90dd0771033605580d5067e03340acc159015503563b78233066e0d9c06a414f867e063c3b885d9025b128c71181231d8103162358095812a013c164804b00060c8c09581e308ca18ac19180950006012c164804f0256078c06282ed0006012c1648095009e04ac062831b08ca04b42cc8ff900e104b6232835f0156035419f8691024104ae37a825a818b025419181e3012a013c025800306460c6c23280c520be3f6405782b102121a447e3860524de171c24590710a2e169c02b8782818b0254232831b0156013c164804b00060c84191864300e2089c0e28093005e3fe47d690b90e2203141ff85ab2016164a06ac45307f60cdc67884b1240d0256191809503ae0b2402580030c861c9c03840958096035404a83f90c45035606a801100060b243218323031e03fc07c854f00960c6c19f8fd90256184c08b87750efa1dca095c33f019202ac1fd868f098212043b940d5864603fc19080030592190c049804b0636153c1108fd91f5a089c03885ab0b5e031401785cb21ba103404283eb0f060e9c3ba40c9891a119a025c61100060c6c19083230eda) (ReplayFast.packedGroup 6 0x31c07f8031008a0c840658f8504da178400482211df637f44388f3d04a227b426f8a00819700c42a684650195031e03080030c2a00c4063841482770d8c09d40c780c2000c02282cb02a2031c0188321038211ac234835f098204b40d286e70d9e173c16986f90d1a493c14a82550d6a24d20d1c65b0bd5053e11e814e82a300c420a803100c20c8416581c1008a487423581a704da178400482f124a63e6c71b8dfd1f2e32141c481511261066e2c887688197032c91f404580c2000c01880450c2a1052022c06103ba0b2403080030642091430a804503ba03fc07c82870ed6119c260822303460bc4303819b010908f62c58cc6844708f411190230621091603081dd045303fc0018321045206d411ac21b0ea602b4949924e8453000c1908221043707840f2875283bb0c8489582cb036a06fc23583510a19018630c8060832f127466040898b5e16a42ef8f0480c3183c018923f01120184284817d8212134a044c60f006248fc030808904ee0b2c0ee81c1032e12fa030c61b00c21aba044c60f046a0b2410d8089045208d4122827f097a127c6e581d706423e14018850102fa1444129855b1ba627b427489f8848b00c414e42358c1e02241658321046a186c15342358062086c14e822983823f343f382ca84370224018912b0c1e068491f412b8e2604ac1c486408113022401882448113186c3078235059208d419080890b921f3c11485a8811300c411a8321011244ac7c280ff05ae01c4110800904363eb400642d7805e0b5c7d6822085af16ac33385ae848b183c91b42358c360c84165860f048a070411a4245806248da11ac23504890b4e2a191030a6a332a0f3c1e720150a7625f80090ace0dec10883631efd09fe27c8277097e077213bc50903b6362c2688679027906c60d8836884b724c42b5892a84af0bac456419788d614240cb424985a615ac5d382eb1605091600d846b0b5e0dfc1f286ca846b006c2358f991ff2155c12085df0b5106de60b84df18e5065e12b84d0807712fc13b401b803600ec0cb85ab21d218fa0cbc01b0032177c2ee824107d616ba0c9c49909a500c61908030825f0f942ee85a88197037c920873d005900ee31c89fd0b5100c689580310c2e187c0014031863600c43108196806306dc01d8031032e0c8c065848d16f2186c861812d0315032e0db803b032e04bc1918031046a112430d812d005a032c07f80d101a617ba065c197064606dc22480310c3604b4892836b059611ac0d285ff06be032c2d9865b0bd6075491183dd099201946618cbf032631fa11ac1b70076065c0978323006218940c784c10c3608d400a802501523f6408a809e846b0c8c23480ff0afe03040f081b5029b0c5412240c1818213fa097c1b7007600c40cb8625029a127c224861b025d05360db803b0062065c31284bf029a112430d812d064600b20a6c323032e0dac01886290e621bc431284bf00760bf414e84730842069489d82cb06be0ddc392409b81a6026c096c2b10259034e04980d3025900ee0cb8621029a00ec246832308d21e0c12d414d832e00c413f836b064618a439b87010e621bc411a8305029908d611a83050dd508d62078235060a2d8211ac4ed080224ba112c305247500ee0cb8621064600ea097c625091a27bc4f2849508e22f7c12485f10a560cb42dd823109e218da01dc031007606940cb862504220dac3538fb7091d031e0f28217201204ba01dc1970c4200c413f819705960c8c1b58625018e084401d83cd2015031e0638c3505ae12942708234818f1a9c329922b0c5100ee353848f007646c433040318636065c31080c7006206fc0da81b70c4a0894179802501f211a42608309a416193c86942f3a25a0bca112c27f018e00c40db80450c4a06dc0df8239097e0874191842103220f4c2268738843b11247fe86e8818f0c6c01881b5018e0c240db40c7832e188401882c9036e00c4187819706d6189410e8225018e181a10ec21d042212fc092ce35024a3632187c31b00620c3c0db81b506130b242358f9906110c3e18d81970c4206dc01881b5061e08643128323069612fc1e982d686a33e643b5434b9e321da2187d06d0613143c3b4412f842e1802018c1970c4200c40cb831b059604bc07f80f9225a0a1c179412f8062065c191831b059606dc0eb8253061216ac09781e306ee0e54206430983ae094c2d582dd025e16fc0f186c9081a063c33d809e8063065c310831b059600c40d1823da2f6088a0d1cfb90b5604be8bd82ae807b0b2c07c832306361d9c27f81e1034608f40514031832e0b2c01e80ff050e00c2051c3410e6900c60cb82cb007a03e407f827f225a06dc940832306360dac018876904821d5c1ac835b0b56119c2d9848d0146088c0978fdb062104be314872f1f6622dc44786af065a18ca051c3090e820bc201ec19706460c6c16581b703ae167c129812f061e010401e82af0b5500f631285ff007a12fc05182d6861f065c16583230206009418d81d704a606dc2d58643024d0c260cd860685e7107401842af8016089a129cfb920024a4412982de855316ac03f830f006109fe30d8197863606dc0088197054e000c2e485ff036a0aa430c827e85530a9c0da80030ed206c60d887ce854f0b24001850309f218642e485ff1b960c8c2808267023203b426790970d06)) (q (ReplayFast.packedGroup 6 0x29428484d1008a433c25f404589f209dc13f91a3088e142a01dc2cb00060104004803b00ea239401883e121bd00ee00180310596000c02080091b1643bc052848d0a1242fc030803b0c76487415a8e8d08d6454453c805b130601144b0832b085501860c985aa80b716cc25a827105b602d44b8404592d622e459389d1010e0972020c015015244840c58067045d002600180310012000c1658493083a04bc7cf90de8013002400180318022498200dc4bf042211d405540098012000c16580310082072c02180510092006c20680cd0155010600182cb0012071c86f85471e323efc25f806d0e2212d2018c0031d1a00640cf81b90f9e15dc9308031097e0844055806d08e900c600182b522a229e42b8400980060b2c0048031007b072c028846a80630b2c28c8119027e03b2004c00305963a340d280190056067c0dc81170f9e16bc2bb82b51e3202ac0368a790e2a1c64235835f00ca11ba001c0030c3e0022001c0090c2e000a004c0310c2a0022018c0030c1e002618d8008805f110c204400986460022016c32d0499002601680030c4201041648041005e0024018854900a60c84022803c80830104017803d001200b419080310596432c0df809b00a501060178041007a00c40344045897e078c3644041805e00f4004802d064200c416590cb037e08e425f821d09ea063c25f82110a2a05ec71981231db100be0178045059200b40208009007a0c8423485d709810116020802d00060c84004803d059603fc022805b0442079416e80610616446c27f406180c217fc224818f0ec5018693782af202e101a02dc1e10299011607f857f05da0dda020c02d00060c8401e804101f203fc17981b5050d010616581b5037e11a401e832100120bcc2608025061100be0168044801300b40018621005a002402d8031005e0c84049826d0bc2075c10884bf048e13cc79d86c30182010403040c18206387480584f1079a040427592351269024e064800980b60b2401e805b01fe00b400180090616446c144400980b603a40168003007a024c07f8031005e09b42f083210012088475281e103ca3ee41508f3d05b2119423f8d7b0181024e0e090c480b700bc1908031059606940e080cb005e00b419082cb250e07040d2803104da1784235835f00123cf4504819705a61bbc3788fb30e4218c431984f102a20e141e684c709a2326464e8b8b00b62802017c03d005a00c4017822900d30964201402f805a000c16581b5064208d2016c3210c361864018802d005e01a413784c1031e220c0ac82571d96139c17580f4805f047c016c0c7007a00bc01684bf014900b625f802c805f031c01e8449224a00bc284850b09a607540ed807d0ab6035c1e0402f807a042416480ff005a11942f78093005e037a016c449083200b42e482b102e5024e38285ef0b9229bc0b980928213449416581b50211031e19080c68197032c1de8101025613ac495893710fa096c7d58934825727e462b8c6718c60a6c2b5834c819722e42758b2e819300c420140c78c36186401880c700a6031c01e80c9036a047c185911b0d25032601880c701961e4412482cb025a06ec78c818f0ace130413780c902563e3a096c0c7023f00c446340c78062031c25f80a50805037e33d8a6f008e087c3bb8092818f032c01e80df036a04b408f830b0342142427f84d107b211ac1ff80c70a1504b606f81b5007a047c1648108823f02a405887390575042690b8119027e158a06fc03101be446c89140df8596159c07f8221007a0424232925305da0304113871103be14f406f410986ee0a840ef80708197186401e81c1218a032c0188052819700f40e090c5097e00c40aa8402819313041378eda818f07542f283f6814b142406f403d864600f2030c26d0bc2363c08f8a211d0100f618d80610006185401e8061008b1884001403d80621054022806100060c84018806901923e1407c80ff20160f34895878302d2119401e833d005e0f8c12380c7034a032c08481d103ca0b7416c8219042e17ac0528603010a0024136838517f5029680583cd0149042623280a3015a07547ec81091442134c29184ad178613b447040cb985a24ac5018c7d197a065c5f680870712377a063c0452016018407c80ff007a0cf41f1800322560f341908031044207440f282dd05b217ac063812d03463f64052d139014a032c0a781a7126215bc47040a5829e02940d3c4ed03921dca052c931014a24d20a7cc3309da24e2065cc2d09da24aa063c33d005e091c3c184651f0a002413681e70d3211fc7d08dfd018e0ff40e4403da236000c133803c8193011403082cb03ba11ac0e080c4818f30cc5048c0319aa10ec79b404580c2000c3108061000618540188415008a0b240634045806201140308549034e053c065817b0a2a13040648f7c819700c403080030642011406380ff019615240a781a71f0a04b47ec821503c2079423381a307de0abc29481b6842b031c07f8220829f053c17883650ef507e62b790c8839349b45b141b790e21b9c36786af036e179c0fc8331039106de0a8832d0f2a08520d1c12d034617fa0d3c031247e01840018031008a0c8406380ff019615247fc80d1048e04b4176802d04420b7416c82a502a21b9c36781b705e208c424d8e59023e35320a8ccd3175a0cb459f40cb80c2) (ReplayFast.packedGroup 6 0x30a41ce828a819316ec29a819e809714d400191e5002a064c0cb816d0192309c27d84e109be11741c382130892012c61485330712123418b860d0dc60afc3a4816f1481032600180c901f211241f0808d02b60c9a07cc535000614ec10984ed073e156c614856f07120d9420086ef07921bec24682790abe11a423385b303a203e414f41978006479400a81970343309c27d823f071230a20cbc00323ca16e429a81a1032e084a0d0d1e5217e30a42788389047d067e0018197969230a20bec4dd184d048e00a8123002a000c30f817d02e5064e1dd8b1e831729ac17b8b7e82fb188430d800323ca00540aa84db184e13941098c2914e615bc1af8cf10dde008c7d987070cca05220b9cba705ee2a22076c16d01da15ac92b4171863e0e1a0aac3971729048e0018122829347b413e412d93820bdc4ef4127a48a2dd2091d27505ee047e53e84e314c5045e37786f11f661c8402b410986ea1bf2076ca8d0ad62a2203fca41151e01fc54440df8de21b642a282c508c5027e2248108813744bc85e407f818a1c0437f87470e46015a03dc4f7047d015e2dc8347236d008e85f8cdb00ae46e4011402199b642fc2e585cd2372008202cd0bf07c20522013d0a70595005606f80590136027c29d8015004e072c03d807f06d649dc006409f860e1d7204dc0590c4a000c031408b933a269a02cc08b0006027c0758305060e07ec0458003013e0c1c18280eb01da01640ff812c80b3037c182808b00060c1c04f80eb01da026c1b589751cc21cdc27684e10e0203d44bb805912fe187c4b790c912f903b60458003013e03ac18284e7060e25e204fc32301171884182862501160e1c0aa80df06d613b427584e1042619341e3861b01da18948f286890c521cc439b870d0e0205c4519805901a23edc8bb90c910de047c0d7843280b314ec08b90bf218e01640958f330a46149c8bd809e81d312c48bb408b8c420c14045862513de0dac31487310db21bc431289ef01be0dac30f80e881171894076861b063e0c1406f868906d618a4398818b1466189439786db1f6647944a2808b078e253c22e8671097211dc2d9832902160b7c0f48fb90b5620da045c30501be1a241b586290e62062c512862502fa084c38691e508be05140aa851d128a131404580d102e614dc118917706c2169409185a281170dac09383e1217e431c194861f01163ccc16f84490435062e1b5817082fb0dac31487310de21894614840102f7187c43741718de205c4921917282ab188430d836b02aa18a43978fb3060a020431284e509b6084c1e3808105fe18948f28a330e1616cc30f8cdb106d04fe5ed813e829f29fc2718a6481d303a40a7817d1475053e0bd8367029e1512084c1390211047e22485bd2416047c13e417d84f628c20bdc0cd239227620b9c6290e621bc4828917304f905a65b884e31721056651b84e31461053e29f860905f206b4162846313b1037e190861f029e21bc29a91770962037c312894506d60ab4869821306ca482206fd177096221bc29a862506d610cc8ed87310e6e1bc4380864b090a037c30d91e4829f18944a28325029d0556257808082a339348888604829f000c312838709ce020202fc36d03560f7c02f414d87160be41c74081860a0e4a025c18902c2102404083db0095022e20485a90b5e022c0114139827210720a4c22b0b5104fe5b484db16d504f660c8a5714b104ee10f918f007e102a097c87f09d62842096c4e112ed049e06a900c82273d742ac8f1080b3485c235811300b10236892844907c210240468265024e1812095c2d11ff9048e20d83d0823f16cc1ba411787c207c2084c3e10379040e36884e709b6228a080c3e1082103e67fc81ce81eb0c14183897081db12c461440eb860a189a074cb4d145a09cc2fe40df8c920e848bf40c58a6a074a05ac0b9087102ae05580c50169035e2dc8db881a30bfc13e40cda3aa2972065c4e90425032628383e709a1031e2768212818318f491d40b588d602ae075833c814b0f8466d823b0ad210a4203409b8c4a00140018305060e261200dc01b0881024e17383030ca1010e1188042800b186c18d800480cb4984182929680370a5c5d882970035014e09d8f7e8087161c70b40378092098a002c323000900c60218a7880370a644ef40058c32185c19080050036014c002801b0b1d0016002801b0062000c93081bb00220f8411240318036000c35c92608037006c284817d0009006e00282c900ca001400180310b3e078c1639039003500c60028003012600c4869920b08224a2453785c9122100c600182b50062001400180ff012640e403280ab083a0e6c04d86d5006e0344042409b800a024c001903900ca0b1c055809b02d63d0c64885aa813740e483f871504120344206852900b9024e0018093036200c2049c00500ca000c018857720fe02ac81c809b1e321d042118092813740e4055857720fe16a42ee91050e82024e355805c80d3264c276886c80cb0014164854880c30d3445c405b89ca30c2026d087041901168e283ec80832694273886c8077266c275886c801316344c640058006010400482cb0076011400280310296063c2e48503243a04f439d804d097a127c0a4846c800b0b2c02280030372071c018927f0b9214041548119000a03b2022c003008a052c09e8d8a808b)))) (q (q (ReplayFast.packedGroup 6 0x11e07c8108804f250443689b11366009c1e78df701c9009e43680871325001e43689b11326263c1c4808700a50006310861b0c3e011c0138007006218540168097031605cc0008c29097e08442cc9192804f187c0134049a1da3c6426840278c36009a000c213025a0e1c08280f10001009e30a800723ca062c0b6812702e616e426e8c27185212fc10883890196009c78c8e130091009e7c880590bc1001e0238615000e21d4109861b012e195a003c61f0c2a001c5358a8914962a3453689c11482126c013861b151d009e1c486150b72026c85e8329065a1c8c38f81930dbe1bfc0f68317014e13c461381d124021cd2003c61f0c360bdc018861502e6011c614816d0aea47942dc818b00b6017c5b184df0876035c6138027046e1c8c27883290dfe4a540538115000d017e0a285750c2a117c28e83f506e6431423580f703860d3c02f8bad2192012c37e84fd09f61c341e8913480b705cc0b6857523ca0e1c27084ed184e084c0528bad2192012c37e84f10e1a46842684001810e000433d8099243a089a029cdcd02523392028c54d07c2022201ec26b16f600f433f9012808718a439b864b049d00f60ca8b7b045a0cd2018c0310c2a30a2018c61b0c4200c4021861500a2025c0a68615006201440218097007a0302028c0150672010a018c0310866010a024d2530809010e02480428097471c53490c88093186c00a86150062138c27380490c2a005418c8097070d0126662805b18ce188401e4031809200c404040498062010e30a8154806318544a2843d0c2a136c27384e309ca010c25580310092012c32686150426433c1b9838701f631d4098804f860a0f1a025c04b187a301c30f80cc809721d4109403189ca1854109804b0086185401e861f029a12ac1b584e3087a17b406686290e621cdc386864b0bee17ec03c85b300620c7c66d89f51266081a025c0430093005419c40438c42185430d8042808f18540234043808e479430f8042808f005418c404389ca138c21e8043004e027c01e8c5c808713dc60b8c41007b0dcc5394031827e0a6c16a402da4a6151a013c5b90cb9005630f862102560c8c0be8615009614ec018803d058e04ac1908015009618540958005008605c418d82c9005a01240eb862d004e013c02380a0809300140b8831b005a065c0d482c9008603fc81c80d30bae34bc6ea81a1041e021c030402d930626dc4d889b312d616ec016404380360ad40ad403d8c2a012c0cf812b064200f2013c015009618540b881a90256001401380e705be49cc9458067015500f600a804b0c2a04ac002817d00620c6c164803d008640e4024816b0096005430a812b000a0c6c164803d207205c402181a903d634bc1078eed20062884753811d1c9d0126323816a808721b42708100807b05c429d816f00360ad40a981a9130626dc4d880f312d500c60be812b0c2a001402580150a760c6c1658321034a05c40a5819f006200f40cb900f0de21c840218049082a1124028819d02a101461e28734809311ac2eb9210808705bc00d82bc807b26dc4d889b312d616ec0214031802a012c30a812b06420b2c29d814b034a0c6c0be8005019200f401880490032067439d85cd014501260e5804900a217bc25f821100a500c615a81a30396191c018403d82560b2c025853b0642052c18d8615000a00f400c819d00da29e49458734834700640ce873b14f215a403340c9930626dc43689b1019213844da8101934613b4080899283430c045b1417182e225020cfc53b058d065e1808bac82fb04ac1918615009600540208301110505c618089de82df2ec418089b482b717841368f4a82a715dc7764149934a138c4cd412b8096048e30a8944822f045c4cb84dd1341045e26d84e313290426084897c81f30c0407c410985ee253207cc2fb147503b653d84e314c1037e5b784e3171d03160628b928193045c87240c589c62dca055c20b094e349a025c0030096018e30a8062813f32ac2728c2e80b7016c65a408d974a0bdc543404b8c2a012a03fca4505ee2d0a025c07f0c3201fc00a80030096049c09191e5011a052404f81730b7605f485583cd185215bc1b390da813f187403f408d802a000c025812702fa005400181230096049c03f808d0006479400a816d013e05242db8015000605240b6817d0a6e42ac1e685a10e1e1bcc8d78c28813f0054001817d21a2032a03fc61b002a000c30f81730316012c09391e500fe0524614856f227a438c864407f80060054025812702fa005409180030096049c03f808d8a76000c27484eb04260e1c046809e80ff012c30f861b002a000c0b680ed23ca05cc093818b08b630a41088367018a01fc06f86fc8097188430d804b002a000c09191e50c3e02ac0648003029205cc0c580f9184e13840b840f98b76000c0a984f10c621d1437f81f918510326001853b063e0e1c27084ed184e084c224812a8157000c30f80150316032400a800302da065c0b9404b8c360054001818b0246479430f8173009605242dd80c90156309c27d84df238e084c3a18449185215bc1ba40ab800605242dd8535032614ec07c812d064a30a4055856f2192112408440f98462168c384870f065a290415f8c4a81930054001814902e647940c5816d0bc2068400a800301da05b40b985bb0316048c064821307b2) (q (ReplayFast.packedGroup 6 0x1342aa85531d55016608e8349030e19cc33581331d22390471d84171c7d015e3098001023200fc315818300aa0e74246860f063e0cfc02b835f20f214bc8c7816309e202b406c92410c0e17a42678409008630240fa8001067e00e40c084530466116c02983890dba0a8c73c4057807e184c00081190c56060c02a839d0c1e0c8c2a3840d009e0146000855d00fe06645a38b4b04ea3972027c00100a21ab408d8453066e15bc7048e311c5a0e847159079023a387a016c56f009e160401682e1174900ce0b385750b3500b62b78581160100a65858b050b6a2c1a013c31f067d0086303806b0a91007e294846b0ee1004602b832300ae016c010831f003e0b34008802702fe05a493a860f0cc61844031807701be1a942dd810e804f015c02d8021063e007c17482e1004e1a0413e91810d4a1d2c307814f0c22478c2dd86b2804f007c16680210022047c00181488043008402d824b0122015c02f831f07c2009c04480290b5e336c0e6828c804f015c048802100be140c191801f004e03b417080c4804f015c048802100b6092c02f831f064609841f08139003e009c170868100ea1acc100856b00661a8c21b86d6804f015c191801f05ca0562010c057063e017c00f80270006018400f80210cc60b840a74027804e007c0bf82e90101009e00f80210cc60ba40454021803e024406a8058803f015c000806d00020084305806900ae024402d824b0d6e0c7c03c82bf05f200b400f86bd0c1e009c032868b065a021a00fc00100d20be4016805b035a007c3088092803f016c03480010042182c14d805701221adc18f8079234a15ac29a801f0de204d4345872101060f8482985fa8043008400080910d6e140c008860f0059008603480010042024c04b80670006023c17c86110059025e0008057012e01a2010c00100ae01a40108067012f0bd4036c323011d01a6000806880430004001808f0d6e01940488057063e01e4036868b05f200b430980208127000456e84e315dd009e01385488123015c04883230d2d0246366800105c219d2013c3e1004d021e1188086811f285c2718a10810f0c34352874b21c102064b484e312cd01e654984e3152d01d653a84e314b501b615f832d0b7614e4319818d0e861a8404e831c80c301843404069954a138c555406792ae138c4ac406595ca138c57b406386660cbc0bf406185c205fa02fc13f00be000417086b680bf04f4001811700020ba435b405b80ae0c9402d80010da5016e02b832513b6015c192832305c21b1a02cc3330c661d0c35081570581015e1c580010ae6015c170838e80af00042b9800305d2050202ac6110c3a12fa029c491200900f6001803c80a30144029872b1cf9014e1d283ab1ce1014673b8e75076e39b2027c5810ade2a1a026ced707563b42022c313016d010e021804d000201141728aa0809b28b4022c0010ab9010e0008003008607644aa404385d6000400181d912dd0106191908a807b0004032403b800205e47b39039007100ce2048405011e0e02018c00107e100b657184e315e900a618f83e101220142013c5af016a3c1200ec95112c5006e49d82eb12790056229823303020cdc1c483670ade3dda007c953021a25d2004c39d073602bc0d940018012187c0018001016602c40548025227e1cd408886150009002603180018c420002003c38d1daa3b742f98eb68003187c0008323000e000416485490029001e00e80010c2a0c8400384690012006c00080030126000400182cb20fa003c000800300760b2c83e8211243a3ccc16e802703fa07540ed80328037486c02690c280130c8400182cb042241f4004836b0249002610882b5003605bc7a480090075001e30a8007097d009e01883010075001e00e8001002a0b2c0dc831b0c2a0014190800308d63c8c1b99253005a18b40038f3305be4a2c1a082930c01001e00182cb06360014014862d243a41f40b8803d004e134c29280310602001a018c98304062342013d2890c5a48740189287008a424c2508529004e08140cb403d8c0e29e42948007800e267a018c0bf04be066a016d07d056a00b453c81ef05ba0754117402d80d200a607584ed01e9007600080150c2a01d424f84bd031e0b2c0dc831b000a0c84001907d005a18b401481fd204a4a2c39a82df02161334075801d127222e419688d0805b41f415a802d005200f40fe898d006207ba014c18f005201041b58eda807b3d241078d8c802b000400180150c2a13644d68301173d00060008122806302b405c845703220b8c388401d924a241449c80cf121d000600e8f830001007600a86150689000630d8621003a000431280150672025c00086250062084c8f2836b01d218a439b864b086645dc1b580d702f500c600e8001002a0ce431280970002189407480430c9a12fc30f803109ba013a018c00100a610cc00a83390c4a47941b586290e5e3ecc39b864b0e021cc43868031003a25140fb82cd10de16e402b91d723a219242fc84f102ee10dc14a831f252a00f41b7853101a2070c0c483e1043604ea021c001002a21d419c401d800218941c380c7000218944a28031008610cc224801c808701640008015067218941c3836b09c213ac027864d06e60154068804302f501660008015067218942468f170c9a12946144053860a1a22000c0010245) (ReplayFast.packedGroup 5 0x40c45784f711361844454856f0046012c455400d8646001c26d80310c26183c000800d0026282c50a8a231426061424b84f7141a18440248a1b0ade0e247678f8f075e3e4a009c6130c1e000417b8ab70c222a8455384f709b62aa40248aaf0ade0e240258f9300f62ac40098ab2801b000450c82f71559002e000832310ea283a004c011000f001c01881830012000c00582eb05de1a72005c009000600042c283010ba90026004800100160bdc097400b80021752004c2e505d622042758a30800f00c400580ad001a1ce430980010232002431580070a4614a40c1860f045e030c1918015000243e494a801705d6253c52140179426288c27d8a14802b000416182e505ee43e45538ab7252a13ec554400d8062184c000800b023202b400480070c5614a43088323001a250c023806f0b2e15f402e400d80620c8c30980010016046405680090c2218ac00385290c1e005c92782271f5a0a3c148803f0e4e417c134831f0a9618040218015001a0cec01c401780620c8c3098001001604640048611073a18ac00385230a52183c142828105563f441418043038a16ac2a58015008a10c401483a9082618bc0894015800200b4019400b806218ac00480070a5218440c186130c1e00040138323064a0c7c00b80e100160acc15b920b003e008400c80710e4e046400a4019803200ac0838034804300dc0b190f9004a02ea00fc0310012001c3088323002e038403e4015802e03841ce80310c1e000439c905f0a9e014400a8038802f000401780db1fb201bc00c81f5249d002600b8009088e02e405780310c22007c15c8323005d007e00480310c22000400b8447015e02e486c8146802f00242138423015e00fc7ec872720be005c018862b003e058c18f84d10285002618f80210062184402680010c26046430780af01720c8c021802f0012463c027402f800207cc0a38d32804300c4308804d0002184c08c81830c1e02bc05c80b3007a14bc84c800302c20c940af8fd5012a17fc217802f00a641e4010804f00a1014e0008052809f021439c87270a96013a01ec0af017202cc29090d8806300f4018404d8002183c44540078c1e0004013831f0c26000408c80070c56060c02a8613073a183c000804d00a70374215818108a606641c4872922da33d2026c60f0c26060c315848d00aa0e74003815f000214bc117877309e203bc0c084530466066422d805316ce0212003c62b03060154309839d028a14743078001007e046402b90230e4e40e429780ad017a036492081f70006181c2f48343098a0c7c78d80430056038c09b832503ea1d4c121816500e60164003808d087e))) (q (q (ReplayFast.packedGroup 3 0xc6c00ec001000a000c00640198c2600c200bc00912b20bac4bc4011803a1dca006c0090039002e002866e80130bbc005400780160b94018800d0c1e184c308800705d628ec5198a43021a13dc0048a2d0712139423c8a2f0dc21b8c43a87010e9228e431a856f0a6a004200ac2eb09ce0c8c43040058c1e0012009c323031d0046167855e801b12343158030800f001c000890b001a001c00582eb146d0036001800b000e0bac824400b800e0004005890b1556285c180800312b1002e003800109ca139c008800d001621d444e400b8002002c43a82f71545003627284e7000e0004018860f0c260034450889d02ea) (ReplayFast.packedGroup 2 0x19bc0008031001a184c00182c90037046421591070071004683f82ca801b00c4000831b000a0cfc0108613001a12dc354801d02410036000831b000a000c00682cb064600c4001802100020c6c002833f0c2641fc004801103aa000c0eb8005067e0c84020815d0482374400d4021800641f481c82ca803f)) (q (ReplayFast.packedGroup 1 0x41fc00d8010800b00240028003002e003400a800e801b007c0028003001a00ec0098e42801b007c002812108561dcc0c780fd0975001600f8001000a) (ReplayFast.packedGroup 0 0x380010032002c002801f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24467 : (runProg 6 (evenMask 217) (s24467,get4 s24467 0) p24467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h94 h96 h100 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s24467 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4464 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,Z5290,Z977,Z977⟩,⟨Z1957,(R Z5706 u100 100),Z1957,Z1957⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7044,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4939 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z5403,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u123 Z2225 123),Z5809,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3503,Z7289,Z3503,Z3503⟩⟩,⟨⟨(R Z487 u76 76),Z5017,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5500,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2426,Z6755,Z2426,Z2426⟩,⟨Z3789,Z7577,Z3789,Z3789⟩⟩,⟨⟨Z773,(R Z5124 u96 96),Z773,Z773⟩,⟨(R Z1762 u100 100),(R Z5624 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2678,Z6869,Z2678,Z2678⟩,⟨Z4248,(R Z7817 u116 116),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4590,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5325,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u7 Z1997 7),Z5729,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u123 (R u121 Z3060 121) 123),Z7137,(R u123 (R u121 Z3060 121) 123),(R u123 (R u121 Z3060 121) 123)⟩⟩,⟨⟨(R u7 Z306 7),Z4957,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1203,(R (R Z5431 u96 96) u100 100),Z1203,Z1203⟩,⟨Z2254,Z5837,Z2254,Z2254⟩,⟨Z3591,Z7382,Z3591,Z3591⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5038,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5522 u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2459,Z6789,Z2459,Z2459⟩,⟨Z3827,Z7634,Z3827,Z3827⟩⟩,⟨⟨(R u65 Z849 65),Z5165,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R Z5642 u96 96),Z1819,Z1819⟩,⟨(R (R Z2740 u54 54) u61 61),Z6890,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4294,(R Z7848 u116 116),Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R Z5350 u96 96),Z1070,Z1070⟩,⟨Z2055,Z5759,Z2055,Z2055⟩,⟨Z3318,Z7187,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z337 7),(R Z4981 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5448 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5858,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3658,Z7457,Z3658,Z3658⟩⟩,⟨⟨Z650,Z5071,Z650,Z650⟩,⟨(R (R Z1603 u79 79) u96 96),Z5586,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6817,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3881,Z7699,Z3881,Z3881⟩⟩,⟨⟨Z905,Z5206,Z905,Z905⟩,⟨Z1835,(R Z5660 u100 100),Z1835,Z1835⟩,⟨Z2848,Z6925,Z2848,Z2848⟩,Z4346⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4906,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z5379,Z1108,Z1108⟩,⟨Z2151,Z5783,Z2151,Z2151⟩,⟨Z3390,Z7259,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z370 71),(R Z5000 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1395 28),Z5470,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6722,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3721,(R Z7499 u116 116),Z3721,Z3721⟩⟩,⟨⟨(R u94 Z692 94),Z5100,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1715,(R Z5604 u96 96),Z1715,Z1715⟩,⟨(R Z2638 u59 59),Z6850,(R Z2638 u59 59),(R Z2638 u59 59)⟩,⟨Z4132,Z7788,Z4132,Z4132⟩⟩,⟨⟨Z945,(R Z5246 u96 96),Z945,Z945⟩,⟨Z1905,(R Z5678 u100 100),Z1905,Z1905⟩,⟨Z2872,Z6978,Z2872,Z2872⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4478 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,Z5312,Z982,Z982⟩,⟨(R (R Z1974 u110 110) u118 118),Z5710,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),(R Z7051 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z271,Z4944,Z271,Z271⟩,⟨(R u71 Z1167 71),Z5410,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u123 Z2235 123),Z5816,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3524,Z7298,Z3524,Z3524⟩⟩,⟨⟨(R Z492 u76 76),Z5021,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1447,Z5506,Z1447,Z1447⟩,⟨Z2430,Z6759,Z2430,Z2430⟩,⟨Z3800,Z7598,Z3800,Z3800⟩⟩,⟨⟨Z799,(R Z5132 u100 100),Z799,Z799⟩,⟨Z1773,(R Z5628 u96 96),Z1773,Z1773⟩,⟨Z2683,(R Z6876 u116 116),Z2683,Z2683⟩,⟨Z4260,Z7824,Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5333,Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z5737,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z7144,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4961,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,(R Z5435 u96 96),Z1212,Z1212⟩,⟨(R u12 Z2258 12),Z5844,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3610,Z7414,Z3610,Z3610⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5042,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1553,Z5541,Z1553,Z1553⟩,⟨Z2498,Z6795,Z2498,Z2498⟩,⟨Z3837,Z7652,Z3837,Z3837⟩⟩,⟨⟨Z877,Z5178,Z877,Z877⟩,⟨Z1823,(R Z5646 u96 96),Z1823,Z1823⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),Z6895,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,⟨Z4306,(R Z7852 u116 116),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4700,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1075,(R Z5356 u100 100),Z1075,Z1075⟩,⟨Z2070,Z5768,Z2070,Z2070⟩,⟨Z3326,Z7199,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),(R Z4985 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1331 94),(R Z5453 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u46 Z2299 46),Z5863,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3666,Z7469,Z3666,Z3666⟩⟩,⟨⟨Z654,Z5078,Z654,Z654⟩,⟨(R u28 Z1612 28),(R (R Z5591 u96 96) u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),Z6822,(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122)⟩,⟨Z3885,(R Z7728 u116 116),Z3885,Z3885⟩⟩,⟨⟨Z911,Z5212,Z911,Z911⟩,⟨Z1839,(R Z5664 u100 100),Z1839,Z1839⟩,⟨Z2853,Z6934,Z2853,Z2853⟩,Z4360⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4914,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1125 u118 118),Z5383,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z5787,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,⟨Z3441,(R Z7263 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z418 65),Z5005,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1399 28),Z5480,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6726,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3756,Z7513,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z713 7),Z5108,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R Z5609 u96 96),Z1729,Z1729⟩,⟨(R (R Z2662 u113 113) u116 116),Z6855,(R (R Z2662 u113 113) u116 116),(R (R Z2662 u113 113) u116 116)⟩,⟨(R Z4142 u100 100),(R Z7792 u116 116),(R Z4142 u100 100),(R Z4142 u100 100)⟩⟩,⟨⟨Z952,Z5258,Z952,Z952⟩,⟨Z1914,(R Z5693 u100 100),Z1914,Z1914⟩,⟨Z2876,(R Z6990 u116 116),Z2876,Z2876⟩,(R Z4430 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4504 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z988 28),Z5317,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1981 7),Z5715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u123 (R u121 Z3046 121) 123),Z7061,(R u123 (R u121 Z3046 121) 123),(R u123 (R u121 Z3046 121) 123)⟩⟩,⟨⟨Z293,Z4948,Z293,Z293⟩,⟨(R u71 Z1174 71),(R Z5419 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,Z5821,Z2244,Z2244⟩,⟨Z3546,Z7325,Z3546,Z3546⟩⟩,⟨⟨Z535,Z5029,Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5510 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2441,Z6764,Z2441,Z2441⟩,⟨Z3806,(R Z7603 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5138,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1790,(R Z5634 u96 96),Z1790,Z1790⟩,⟨Z2687,(R Z6881 u116 116),Z2687,Z2687⟩,⟨(R Z4268 u100 100),Z7829,(R Z4268 u100 100),(R Z4268 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4640,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,(R Z5342 u96 96),Z1032,Z1032⟩,⟨(R u71 Z2021 71),Z5750,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7165 u116 116),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4966 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1227,(R Z5439 u96 96),Z1227,Z1227⟩,⟨(R u12 Z2262 12),Z5848,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3633,Z7427,Z3633,Z3633⟩⟩,⟨⟨Z609,Z5049,Z609,Z609⟩,⟨Z1563,Z5550,Z1563,Z1563⟩,⟨(R Z2505 u128 128),Z6806,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3859,Z7659,Z3859,Z3859⟩⟩,⟨⟨Z887,Z5185,Z887,Z887⟩,⟨Z1827,(R Z5650 u96 96),Z1827,Z1827⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z6899 u116 116),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4712,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z5366,Z1082,Z1082⟩,⟨(R Z2077 u100 100),Z5772,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3357,Z7220,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z362 71),(R Z4989 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1347 28),Z5458,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z5869,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3690,Z7473,Z3690,Z3690⟩⟩,⟨⟨(R u46 Z670 46),Z5088,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1663 1),(R (R Z5596 u96 96) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6827 u116 116),Z2613,Z2613⟩,⟨(R Z4076 u100 100),Z7772,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨Z917,Z5233,Z917,Z917⟩,⟨Z1893,(R Z5668 u100 100),Z1893,Z1893⟩,⟨Z2857,Z6950,Z2857,Z2857⟩,Z4368⟩⟩,⟨⟨⟨Z194,Z4921,Z194,Z194⟩,⟨(R u7 Z1137 7),Z5395,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,Z5793,Z2198,Z2198⟩,⟨Z3452,Z7267,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z452 12),Z5009,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u28 Z1403 28),Z5490,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,⟨Z3776,Z7531,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z720 7),(R Z5116 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R Z5613 u96 96),Z1746,Z1746⟩,⟨Z2670,Z6859,Z2670,Z2670⟩,⟨Z4184,(R Z7796 u116 116),Z4184,Z4184⟩⟩,⟨⟨Z967,Z5269,Z967,Z967⟩,⟨Z1922,(R Z5698 u100 100),Z1922,Z1922⟩,⟨Z2885,Z7008,Z2885,Z2885⟩,(R Z4442 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4518,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,Z5321,Z999,Z999⟩,⟨(R u7 Z1990 7),Z5725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u123 (R u121 Z3056 121) 123),Z7073,(R u123 (R u121 Z3056 121) 123),(R u123 (R u121 Z3056 121) 123)⟩⟩,⟨⟨Z297,(R Z4953 u96 96),Z297,Z297⟩,⟨Z1195,Z5425,Z1195,Z1195⟩,⟨Z2250,Z5830,Z2250,Z2250⟩,⟨Z3551,Z7352,Z3551,Z3551⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5034,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5515 u96 96),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2452 u79 79),Z6784,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3823,Z7627,Z3823,Z3823⟩⟩,⟨⟨(R u1 Z817 1),Z5152,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),(R Z5638 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2691,Z6886,Z2691,Z2691⟩,⟨Z4280,Z7837,Z4280,Z4280⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4666,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z5346 u96 96),Z1046,Z1046⟩,⟨Z2041,Z5755,Z2041,Z2041⟩,⟨(R u123 Z3254 123),Z7173,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨(R u71 Z332 71),Z4977,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1233 u96 96),(R Z5443 u100 100),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2289 u100 100),Z5852,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3645,Z7443,Z3645,Z3645⟩⟩,⟨⟨Z635,Z5056,Z635,Z635⟩,⟨Z1579,Z5576,Z1579,Z1579⟩,⟨(R u57 Z2518 57),Z6812,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3866,Z7682,Z3866,Z3866⟩⟩,⟨⟨Z899,(R Z5195 u96 96),Z899,Z899⟩,⟨Z1831,(R Z5655 u100 100),Z1831,Z1831⟩,⟨Z2830,Z6912,Z2830,Z2830⟩,Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4730,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5375,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2082 u100 100),Z5779,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3384,Z7234,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z366 71),(R Z4993 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u123 Z1385 123),Z5466,(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨(R (R Z2347 u105 105) u125 125),Z6715,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3708,Z7483,Z3708,Z3708⟩⟩,⟨⟨(R u94 Z684 94),Z5095,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u65 Z1692 65),(R Z5600 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z6837 u116 116),Z2632,Z2632⟩,⟨Z4112,Z7778,Z4112,Z4112⟩⟩,⟨⟨Z941,(R Z5237 u96 96),Z941,Z941⟩,⟨Z1899,(R Z5672 u100 100),Z1899,Z1899⟩,⟨Z2862,(R Z6969 u116 116),Z2862,Z2862⟩,Z4400⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4931,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5399,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2214 u59 59),Z5799,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3495,Z7277,Z3495,Z3495⟩⟩,⟨⟨Z476,Z5013,Z476,Z476⟩,⟨(R u28 Z1407 28),Z5496,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2411,Z6744,Z2411,Z2411⟩,⟨Z3783,(R Z7562 u116 116),Z3783,Z3783⟩⟩,⟨⟨Z758,(R Z5120 u96 96),Z758,Z758⟩,⟨Z1758,(R Z5617 u96 96),Z1758,Z1758⟩,⟨Z2674,Z6865,Z2674,Z2674⟩,⟨(R Z4204 u96 96),Z7808,(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩,⟨⟨Z971,Z5275,Z971,Z971⟩,⟨Z1928,(R Z5702 u100 100),Z1928,Z1928⟩,⟨(R (R Z2900 u54 54) u64 64),Z7026,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4454 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4466 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z978 28),Z5301,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1963,(R Z5707 u100 100),Z1963,Z1963⟩,⟨(R (R Z2927 u116 116) u118 118),Z7046,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z247,(R Z4940 u100 100),Z247,Z247⟩,⟨(R u71 Z1161 71),Z5405,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u123 Z2232 123),Z5810,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3505,(R Z7292 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z488 u76 76),Z5018,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1412 28),Z5501,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2427,Z6756,Z2427,Z2427⟩,⟨Z3793,Z7584,Z3793,Z3793⟩⟩,⟨⟨Z774,(R Z5125 u96 96),Z774,Z774⟩,⟨Z1763,(R Z5625 u96 96),Z1763,Z1763⟩,⟨Z2680,(R Z6872 u116 116),Z2680,Z2680⟩,⟨Z4252,(R Z7821 u116 116),Z4252,Z4252⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4598,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5326,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2007 71),Z5730,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u123 Z3069 123),Z7141,(R u123 Z3069 123),(R u123 Z3069 123)⟩⟩,⟨⟨(R u7 Z314 7),Z4958,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1204,(R Z5432 u96 96),Z1204,Z1204⟩,⟨(R u12 Z2255 12),Z5838,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3594,Z7387,Z3594,Z3594⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z5039,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5531 u100 100),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2485,Z6790,Z2485,Z2485⟩,⟨Z3828,Z7639,Z3828,Z3828⟩⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5170,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1820,(R Z5643 u96 96),Z1820,Z1820⟩,⟨(R (R Z2741 u54 54) u61 61),Z6892,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4296,(R Z7849 u116 116),Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4688,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,(R Z5351 u96 96),Z1072,Z1072⟩,⟨Z2058,Z5760,Z2058,Z2058⟩,⟨Z3319,Z7193,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R Z4982 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1288,(R Z5449 u100 100),Z1288,Z1288⟩,⟨(R (R Z2294 u76 76) u100 100),Z5859,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3661,Z7458,Z3661,Z3661⟩⟩,⟨⟨(R Z651 u79 79),Z5073,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5587 u96 96) u100 100),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6818,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3882,Z7701,Z3882,Z3882⟩⟩,⟨⟨Z906,Z5208,Z906,Z906⟩,⟨Z1836,(R Z5661 u100 100),Z1836,Z1836⟩,⟨Z2850,Z6928,Z2850,Z2850⟩,Z4350⟩⟩,⟨⟨⟨Z141,(R Z4908 u96 96),Z141,Z141⟩,⟨Z1114,Z5380,Z1114,Z1114⟩,⟨(R Z2160 u58 58),Z5784,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3425,Z7260,Z3425,Z3425⟩⟩,⟨⟨Z387,(R Z5001 u100 100),Z387,Z387⟩,⟨(R u28 Z1396 28),Z5471,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6723,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3722,Z7503,Z3722,Z3722⟩⟩,⟨⟨(R Z700 u110 110),Z5101,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1723,(R Z5606 u96 96),Z1723,Z1723⟩,⟨(R u123 Z2656 123),Z6851,(R u123 Z2656 123),(R u123 Z2656 123)⟩,⟨Z4136,(R Z7789 u116 116),Z4136,Z4136⟩⟩,⟨⟨Z947,(R Z5248 u100 100),Z947,Z947⟩,⟨Z1908,(R Z5682 u100 100),Z1908,Z1908⟩,⟨Z2873,(R Z6980 u116 116),Z2873,Z2873⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4484 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z984 28),(R Z5314 u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5711,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2946 57),Z7055,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z288,Z4945,Z288,Z288⟩,⟨(R u71 Z1169 71),Z5413,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2237 u105 105),Z5817,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3527,Z7300,Z3527,Z3527⟩⟩,⟨⟨Z493,Z5023,Z493,Z493⟩,⟨Z1461,Z5507,Z1461,Z1461⟩,⟨Z2432,Z6760,Z2432,Z2432⟩,⟨Z3801,Z7599,Z3801,Z3801⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z5133 u100 100),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1787,(R Z5630 u96 96),Z1787,Z1787⟩,⟨Z2684,Z6878,Z2684,Z2684⟩,⟨(R Z4262 u96 96),(R Z7825 u116 116),(R Z4262 u96 96),(R Z4262 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,Z5338,Z1025,Z1025⟩,⟨(R u71 Z2016 71),Z5738,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R Z7150 u116 116),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4962,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1215,(R Z5436 u96 96),Z1215,Z1215⟩,⟨Z2259,Z5845,Z2259,Z2259⟩,⟨Z3611,Z7416,Z3611,Z3611⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5045,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1554,Z5542,Z1554,Z1554⟩,⟨(R (R Z2501 u110 110) u128 128),Z6797,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3840,Z7653,Z3840,Z3840⟩⟩,⟨⟨Z879,Z5180,Z879,Z879⟩,⟨Z1824,(R Z5647 u96 96),Z1824,Z1824⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z6896,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4702,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5361 u100 100),Z1076,Z1076⟩,⟨Z2071,Z5769,Z2071,Z2071⟩,⟨Z3335,(R Z7200 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z343 7),(R Z4986 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z5454,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨(R u46 Z2304 46),Z5864,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3668,Z7470,Z3668,Z3668⟩⟩,⟨⟨Z657,Z5082,Z657,Z657⟩,⟨Z1614,(R (R Z5592 u96 96) u100 100),Z1614,Z1614⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),Z6823,(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩,⟨Z3886,(R Z7732 u116 116),Z3886,Z3886⟩⟩,⟨⟨Z913,Z5215,Z913,Z913⟩,⟨Z1842,(R Z5665 u100 100),Z1842,Z1842⟩,⟨Z2854,Z6937,Z2854,Z2854⟩,Z4362⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4915,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1129,Z5388,Z1129,Z1129⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z5788,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3443,Z7264,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z424 65),Z5006,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5481,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6729 u116 116),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3757,Z7518,Z3757,Z3757⟩⟩,⟨⟨(R u7 Z714 7),Z5113,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1735,(R Z5610 u96 96),Z1735,Z1735⟩,⟨Z2667,Z6856,Z2667,Z2667⟩,⟨Z4156,Z7793,Z4156,Z4156⟩⟩,⟨⟨Z954,Z5260,Z954,Z954⟩,⟨Z1919,(R Z5695 u100 100),Z1919,Z1919⟩,⟨Z2877,Z6991,Z2877,Z2877⟩,(R Z4434 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4506 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z5318,Z989,Z989⟩,⟨(R u7 Z1984 7),Z5716,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u123 (R u121 Z3047 121) 123),Z7064,(R u123 (R u121 Z3047 121) 123),(R u123 (R u121 Z3047 121) 123)⟩⟩,⟨⟨Z294,Z4950,Z294,Z294⟩,⟨(R u71 Z1175 71),Z5421,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,Z5822,Z2245,Z2245⟩,⟨Z3547,Z7334,Z3547,Z3547⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5030,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u94 Z1475 94),(R Z5511 u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2449 u79 79),Z6767,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3809,Z7612,Z3809,Z3809⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z5146,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1791,(R Z5635 u96 96),Z1791,Z1791⟩,⟨Z2688,(R Z6883 u116 116),Z2688,Z2688⟩,⟨Z4272,(R Z7830 u116 116),Z4272,Z4272⟩⟩⟩,⟨⟨⟨Z35,Z4642,Z35,Z35⟩,⟨Z1038,(R Z5343 u96 96),Z1038,Z1038⟩,⟨(R u71 Z2022 71),Z5752,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7167,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4968,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u96 96),(R Z5440 u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2269,Z5849,Z2269,Z2269⟩,⟨Z3635,Z7439,Z3635,Z3635⟩⟩,⟨⟨Z621,Z5050,Z621,Z621⟩,⟨Z1566,Z5558,Z1566,Z1566⟩,⟨(R (R Z2506 u110 110) u128 128),Z6807,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3860,Z7667,Z3860,Z3860⟩⟩,⟨⟨Z888,Z5188,Z888,Z888⟩,⟨Z1828,(R Z5652 u96 96),Z1828,Z1828⟩,⟨Z2825,Z6900,Z2825,Z2825⟩,(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4716,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z5371,Z1088,Z1088⟩,⟨(R Z2078 u100 100),Z5773,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3359,Z7221,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z363 71),(R Z4990 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1349 28),Z5463,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z5871,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3691,Z7479,Z3691,Z3691⟩⟩,⟨⟨(R Z673 u30 30),(R Z5089 u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1666 1),(R (R Z5597 u96 96) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z6828,Z2619,Z2619⟩,⟨Z4080,(R Z7774 u116 116),Z4080,Z4080⟩⟩,⟨⟨Z926,Z5234,Z926,Z926⟩,⟨Z1894,(R Z5669 u100 100),Z1894,Z1894⟩,⟨Z2858,Z6955,Z2858,Z2858⟩,(R Z4372 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4926,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5396,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z5794,Z2207,Z2207⟩,⟨Z3470,(R Z7270 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u12 Z453 12),Z5010,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5491,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2402,Z6739,Z2402,Z2402⟩,⟨Z3778,Z7532,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z722 7),(R Z5117 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R Z5614 u96 96),Z1755,Z1755⟩,⟨Z2671,(R Z6861 u116 116),Z2671,Z2671⟩,⟨Z4188,Z7798,Z4188,Z4188⟩⟩,⟨⟨Z968,Z5270,Z968,Z968⟩,⟨Z1923,(R Z5699 u100 100),Z1923,Z1923⟩,⟨Z2888,Z7010,Z2888,Z2888⟩,(R Z4446 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,Z5322,Z1002,Z1002⟩,⟨(R u7 Z1993 7),Z5726,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u123 (R u121 Z3057 121) 123),Z7075,(R u123 (R u121 Z3057 121) 123),(R u123 (R u121 Z3057 121) 123)⟩⟩,⟨⟨Z298,(R Z4954 u100 100),Z298,Z298⟩,⟨Z1197,Z5426,Z1197,Z1197⟩,⟨(R u12 Z2251 12),Z5831,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3564,Z7362,Z3564,Z3564⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z5035,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5516 u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2453 u79 79),Z6785,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3824,(R Z7628 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z823 1),Z5155,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u100 100),(R Z5639 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2692,Z6887,Z2692,Z2692⟩,⟨Z4282,(R Z7842 u116 116),Z4282,Z4282⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4668,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R Z5347 u96 96),Z1049,Z1049⟩,⟨Z2042,Z5756,Z2042,Z2042⟩,⟨(R u123 Z3255 123),Z7177,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4978,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1234 u96 96),(R Z5444 u100 100),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5854,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3647,Z7453,Z3647,Z3647⟩⟩,⟨⟨Z644,Z5058,Z644,Z644⟩,⟨Z1592,Z5578,Z1592,Z1592⟩,⟨Z2560,Z6814,Z2560,Z2560⟩,⟨Z3868,Z7684,Z3868,Z3868⟩⟩,⟨⟨Z901,(R Z5196 u100 100),Z901,Z901⟩,⟨Z1832,(R Z5656 u100 100),Z1832,Z1832⟩,⟨Z2836,Z6919,Z2836,Z2836⟩,Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4732,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z5376,Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z5780,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,Z7239,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z367 71),(R Z4994 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u123 Z1386 123),Z5467,(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6716,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3716,(R Z7484 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u94 Z686 94),Z5096,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u65 Z1698 65),(R Z5601 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u59 59),Z6838,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z4116,Z7779,Z4116,Z4116⟩⟩,⟨⟨Z942,(R Z5240 u96 96),Z942,Z942⟩,⟨Z1900,(R Z5673 u100 100),Z1900,Z1900⟩,⟨Z2864,Z6973,Z2864,Z2864⟩,Z4404⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4932,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5400,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2220,Z5800,Z2220,Z2220⟩,⟨Z3498,Z7278,Z3498,Z3498⟩⟩,⟨⟨Z484,Z5014,Z484,Z484⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5497,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2413,Z6749,Z2413,Z2413⟩,⟨Z3784,(R Z7566 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R u12 Z769 12),(R Z5121 u96 96),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R Z1759 u100 100),(R Z5618 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2675,Z6866,Z2675,Z2675⟩,⟨Z4224,(R Z7810 u116 116),Z4224,Z4224⟩⟩,⟨⟨(R u28 Z972 28),Z5276,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1931,(R Z5703 u100 100),Z1931,Z1931⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7032 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4456 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4468 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z979 28),Z5304,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5708,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7048,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z265,Z4941,Z265,Z265⟩,⟨(R u71 Z1163 71),Z5406,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2233,Z5812,Z2233,Z2233⟩,⟨Z3506,Z7294,Z3506,Z3506⟩⟩,⟨⟨(R Z489 u76 76),Z5019,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5502,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2428,Z6757,Z2428,Z2428⟩,⟨Z3795,(R Z7586 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R u12 Z777 12),(R Z5126 u96 96),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1764 u100 100),(R Z5626 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2681,Z6874,Z2681,Z2681⟩,⟨Z4254,Z7822,Z4254,Z4254⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4602,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5327 u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2010 71),Z5731,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,Z7142,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z315 7),Z4959,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1205,(R Z5433 u96 96),Z1205,Z1205⟩,⟨Z2256,Z5842,Z2256,Z2256⟩,⟨Z3596,(R Z7397 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5040,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5534,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2487,(R Z6791 u116 116),Z2487,Z2487⟩,⟨Z3829,(R Z7641 u116 116),Z3829,Z3829⟩⟩,⟨⟨Z864,Z5176,Z864,Z864⟩,⟨Z1821,(R Z5644 u96 96),Z1821,Z1821⟩,⟨(R (R Z2744 u54 54) u61 61),Z6893,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4300,Z7850,Z4300,Z4300⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4692,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1073,(R Z5352 u100 100),Z1073,Z1073⟩,⟨Z2059,Z5761,Z2059,Z2059⟩,⟨Z3322,Z7194,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z340 7),(R Z4983 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1302 28),(R Z5451 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2295,Z5860,Z2295,Z2295⟩,⟨Z3663,(R Z7459 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z652,(R Z5075 u96 96),Z652,Z652⟩,⟨(R Z1605 u79 79),(R (R Z5588 u96 96) u100 100),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6820,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3883,(R Z7703 u116 116),Z3883,Z3883⟩⟩,⟨⟨Z908,(R Z5209 u96 96),Z908,Z908⟩,⟨Z1837,(R Z5662 u100 100),Z1837,Z1837⟩,⟨Z2851,Z6931,Z2851,Z2851⟩,Z4352⟩⟩,⟨⟨⟨Z164,Z4910,Z164,Z164⟩,⟨(R u94 Z1116 94),Z5381,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2177,Z5785,Z2177,Z2177⟩,⟨Z3427,Z7261,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z398 1),Z5002,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5472,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6724,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3742,Z7508,Z3742,Z3742⟩⟩,⟨⟨(R u7 Z707 7),(R Z5102 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R Z5607 u96 96),Z1724,Z1724⟩,⟨(R u123 Z2657 123),Z6852,(R u123 Z2657 123),(R u123 Z2657 123)⟩,⟨(R Z4138 u96 96),Z7790,(R Z4138 u96 96),(R Z4138 u96 96)⟩⟩,⟨⟨Z948,(R Z5249 u100 100),Z948,Z948⟩,⟨Z1909,(R Z5686 u100 100),Z1909,Z1909⟩,⟨Z2874,Z6983,Z2874,Z2874⟩,(R (R Z4422 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4490 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z985 28),(R Z5315 u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5712,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z7056,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨Z289,Z4946,Z289,Z289⟩,⟨(R u71 Z1171 71),Z5415,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z5818,Z2242,Z2242⟩,⟨Z3534,Z7303,Z3534,Z3534⟩⟩,⟨⟨(R u12 Z503 12),Z5024,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5508,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2438,Z6761,Z2438,Z2438⟩,⟨Z3803,Z7601,Z3803,Z3803⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5135 u100 100),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1788,(R Z5632 u96 96),Z1788,Z1788⟩,⟨Z2685,(R Z6879 u116 116),Z2685,Z2685⟩,⟨(R Z4264 u96 96),Z7827,(R Z4264 u96 96),(R Z4264 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4624,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,(R (R Z5340 u96 96) u100 100),Z1027,Z1027⟩,⟨(R u71 Z2018 71),Z5741,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3211,(R Z7156 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z321 71),Z4964,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1221,(R Z5437 u96 96),Z1221,Z1221⟩,⟨(R u12 Z2260 12),Z5846,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3613,(R Z7421 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5046,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1557,Z5548,Z1557,Z1557⟩,⟨(R (R Z2503 u110 110) u128 128),Z6798,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3854,Z7654,Z3854,Z3854⟩⟩,⟨⟨Z882,Z5181,Z882,Z882⟩,⟨Z1825,(R Z5648 u96 96),Z1825,Z1825⟩,⟨(R (R Z2769 u118 118) u125 125),Z6897,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4310⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4704,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5363,Z1077,Z1077⟩,⟨Z2072,Z5770,Z2072,Z2072⟩,⟨Z3351,Z7206,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z344 7),(R Z4987 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,Z5456,Z1341,Z1341⟩,⟨Z2310,Z5866,Z2310,Z2310⟩,⟨Z3670,Z7471,Z3670,Z3670⟩⟩,⟨⟨(R u46 Z661 46),Z5083,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u28 Z1623 28),(R (R Z5593 u96 96) u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z6825,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,⟨Z3966,Z7769,Z3966,Z3966⟩⟩,⟨⟨Z914,Z5221,Z914,Z914⟩,⟨Z1871,(R Z5666 u100 100),Z1871,Z1871⟩,⟨Z2855,Z6939,Z2855,Z2855⟩,Z4364⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4919,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u7 Z1132 7),Z5389,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,Z5790,Z2189,Z2189⟩,⟨Z3446,Z7265,Z3446,Z3446⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z5007,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u28 Z1401 28),Z5488,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6731,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3763,(R Z7520 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z716 7),Z5114,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z5611 u96 96),Z1743,Z1743⟩,⟨Z2668,Z6857,Z2668,Z2668⟩,⟨Z4160,(R Z7794 u116 116),Z4160,Z4160⟩⟩,⟨⟨Z964,Z5266,Z964,Z964⟩,⟨Z1920,(R Z5696 u100 100),Z1920,Z1920⟩,⟨Z2878,Z7001,Z2878,Z2878⟩,(R Z4436 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4508 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z990 28),Z5319,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1986 7),Z5717,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u123 (R u121 Z3048 121) 123),Z7069,(R u123 (R u121 Z3048 121) 123),(R u123 (R u121 Z3048 121) 123)⟩⟩,⟨⟨Z295,Z4951,Z295,Z295⟩,⟨Z1182,Z5422,Z1182,Z1182⟩,⟨(R u12 Z2246 12),Z5826,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3548,Z7342,Z3548,Z3548⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5031,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u94 Z1476 94),(R Z5512 u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2450 u79 79),Z6770,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3818,(R Z7621 u116 116),Z3818,Z3818⟩⟩,⟨⟨Z811,Z5149,Z811,Z811⟩,⟨Z1802,(R Z5636 u96 96),Z1802,Z1802⟩,⟨Z2689,Z6884,Z2689,Z2689⟩,⟨Z4274,Z7831,Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1041,(R Z5344 u96 96),Z1041,Z1041⟩,⟨(R u71 Z2023 71),Z5753,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z7168 u116 116),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4971,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1230 u96 96),(R Z5441 u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2271,Z5850,Z2271,Z2271⟩,⟨Z3642,Z7440,Z3642,Z3642⟩⟩,⟨⟨Z625,Z5052,Z625,Z625⟩,⟨Z1574,Z5559,Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z6809,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3861,Z7672,Z3861,Z3861⟩⟩,⟨⟨Z892,Z5190,Z892,Z892⟩,⟨Z1829,(R Z5653 u100 100),Z1829,Z1829⟩,⟨Z2826,Z6909,Z2826,Z2826⟩,(R Z4320 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4720,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5373,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2079 u100 100),Z5774,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3373,Z7223,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z364 71),(R Z4991 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,Z5464,Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u125 125),Z5872,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3694,(R Z7481 u116 116),Z3694,Z3694⟩⟩,⟨⟨Z679,(R Z5090 u100 100),Z679,Z679⟩,⟨(R u1 Z1672 1),(R Z5598 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z6830,Z2620,Z2620⟩,⟨Z4092,Z7775,Z4092,Z4092⟩⟩,⟨⟨Z938,(R (R Z5235 u96 96) u100 100),Z938,Z938⟩,⟨Z1897,(R Z5670 u100 100),Z1897,Z1897⟩,⟨Z2859,(R Z6957 u116 116),Z2859,Z2859⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4927,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5397,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2210 u59 59),Z5796,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3489,Z7273,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z456 12),Z5011,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u28 Z1405 28),Z5492,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2404,Z6741,Z2404,Z2404⟩,⟨Z3780,Z7536,Z3780,Z3780⟩⟩,⟨⟨(R u7 Z723 7),(R Z5118 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,(R Z5615 u96 96),Z1756,Z1756⟩,⟨Z2672,Z6863,Z2672,Z2672⟩,⟨Z4192,Z7799,Z4192,Z4192⟩⟩,⟨⟨Z969,Z5273,Z969,Z969⟩,⟨Z1924,(R Z5700 u100 100),Z1924,Z1924⟩,⟨Z2897,Z7015,Z2897,Z2897⟩,(R Z4450 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4541,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1008,Z5323,Z1008,Z1008⟩,⟨(R u7 Z1995 7),Z5727,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u123 (R u121 Z3058 121) 123),Z7078,(R u123 (R u121 Z3058 121) 123),(R u123 (R u121 Z3058 121) 123)⟩⟩,⟨⟨(R u7 Z304 7),Z4955,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1198,Z5427,Z1198,Z1198⟩,⟨(R u12 Z2252 12),Z5835,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3566,Z7363,Z3566,Z3566⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5036,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5517 u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2454,Z6786,Z2454,Z2454⟩,⟨Z3825,(R Z7630 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z840 65),Z5156,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u100 100),(R Z5640 u96 96),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2719,Z6888,Z2719,Z2719⟩,⟨Z4284,(R Z7844 u116 116),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1062,(R Z5348 u96 96),Z1062,Z1062⟩,⟨Z2047,Z5757,Z2047,Z2047⟩,⟨Z3257,Z7179,Z3257,Z3257⟩⟩,⟨⟨Z334,(R (R Z4979 u96 96) u100 100),Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5446 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2291 u76 76),Z5855,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3649,Z7454,Z3649,Z3649⟩⟩,⟨⟨(R Z646 u79 79),(R Z5060 u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5580,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2576,Z6815,Z2576,Z2576⟩,⟨Z3875,(R Z7687 u116 116),Z3875,Z3875⟩⟩,⟨⟨Z903,Z5198,Z903,Z903⟩,⟨Z1833,(R Z5658 u100 100),Z1833,Z1833⟩,⟨Z2839,Z6920,Z2839,Z2839⟩,Z4340⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4904,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 Z1104 94),Z5377,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u57 Z2095 57),Z5781,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,Z7257,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z368 71),(R Z4995 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u123 Z1387 123),Z5468,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6718,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3718,(R Z7488 u116 116),Z3718,Z3718⟩⟩,⟨⟨Z689,Z5097,Z689,Z689⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z5602 u96 96),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R Z2635 u59 59),Z6848,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z4124,(R Z7780 u116 116),Z4124,Z4124⟩⟩,⟨⟨Z943,(R Z5241 u96 96),Z943,Z943⟩,⟨Z1902,(R Z5674 u100 100),Z1902,Z1902⟩,⟨Z2865,Z6974,Z2865,Z2865⟩,Z4408⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4935,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z5401,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2222,Z5805,Z2222,Z2222⟩,⟨Z3500,(R Z7285 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z485,Z5015,Z485,Z485⟩,⟨(R u28 Z1409 28),Z5498,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2418,Z6751,Z2418,Z2418⟩,⟨Z3786,Z7571,Z3786,Z3786⟩⟩,⟨⟨(R u12 Z770 12),(R Z5122 u96 96),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1760 u100 100),(R Z5621 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2676,(R Z6867 u116 116),Z2676,Z2676⟩,⟨Z4236,Z7812,Z4236,Z4236⟩⟩,⟨⟨(R u28 Z975 28),Z5283,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1937,(R Z5704 u100 100),Z1937,Z1937⟩,⟨Z2914,(R Z7036 u116 116),Z2914,Z2914⟩,(R Z4458 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4476 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,Z5310,Z980,Z980⟩,⟨(R Z1973 u118 118),Z5709,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7049,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z267,Z4942,Z267,Z267⟩,⟨(R u71 Z1165 71),Z5409,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u123 Z2234 123),Z5815,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3519,Z7295,Z3519,Z3519⟩⟩,⟨⟨(R Z490 u76 76),Z5020,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5505,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2429,Z6758,Z2429,Z2429⟩,⟨Z3799,Z7587,Z3799,Z3799⟩⟩,⟨⟨Z782,(R Z5128 u100 100),Z782,Z782⟩,⟨Z1765,(R Z5627 u96 96),Z1765,Z1765⟩,⟨Z2682,Z6875,Z2682,Z2682⟩,⟨Z4256,Z7823,Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5330,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2012 71),Z5736,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u28 Z3091 28),(R Z7143 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z317 7),Z4960,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1207,(R Z5434 u96 96),Z1207,Z1207⟩,⟨(R u12 Z2257 12),Z5843,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3609,(R Z7409 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5041,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5540,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2489,Z6793,Z2489,Z2489⟩,⟨Z3830,Z7642,Z3830,Z3830⟩⟩,⟨⟨Z875,Z5177,Z875,Z875⟩,⟨Z1822,(R Z5645 u96 96),Z1822,Z1822⟩,⟨Z2761,Z6894,Z2761,Z2761⟩,⟨Z4304,(R Z7851 u116 116),Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1074,(R Z5353 u100 100),Z1074,Z1074⟩,⟨Z2064,Z5766,Z2064,Z2064⟩,⟨Z3325,Z7198,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z341 7),(R Z4984 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5452 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u46 Z2297 46),Z5862,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3665,Z7460,Z3665,Z3665⟩⟩,⟨⟨Z653,(R Z5076 u100 100),Z653,Z653⟩,⟨(R u28 Z1611 28),(R (R Z5589 u96 96) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),Z6821,(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122)⟩,⟨Z3884,Z7717,Z3884,Z3884⟩⟩,⟨⟨Z910,(R Z5210 u100 100),Z910,Z910⟩,⟨Z1838,(R Z5663 u100 100),Z1838,Z1838⟩,⟨Z2852,Z6933,Z2852,Z2852⟩,Z4356⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4911,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u94 Z1119 94),Z5382,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z5786,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,⟨Z3430,Z7262,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z415 65),Z5003,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1398 28),Z5474,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6725,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3754,(R Z7510 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z710 7),Z5105,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,(R Z5608 u96 96),Z1726,Z1726⟩,⟨(R u123 Z2659 123),(R Z6854 u116 116),(R u123 Z2659 123),(R u123 Z2659 123)⟩,⟨(R Z4140 u96 96),Z7791,(R Z4140 u96 96),(R Z4140 u96 96)⟩⟩,⟨⟨Z950,(R Z5256 u100 100),Z950,Z950⟩,⟨Z1911,(R Z5691 u100 100),Z1911,Z1911⟩,⟨Z2875,Z6988,Z2875,Z2875⟩,(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4492 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z987 28),Z5316,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1977,Z5713,Z1977,Z1977⟩,⟨(R u123 (R u121 Z3045 121) 123),Z7059,(R u123 (R u121 Z3045 121) 123),(R u123 (R u121 Z3045 121) 123)⟩⟩,⟨⟨Z291,Z4947,Z291,Z291⟩,⟨(R u71 Z1172 71),Z5417,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,Z5820,Z2243,Z2243⟩,⟨Z3545,Z7323,Z3545,Z3545⟩⟩,⟨⟨Z519,Z5027,Z519,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5509 u96 96) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2439,(R Z6762 u116 116),Z2439,Z2439⟩,⟨Z3805,Z7602,Z3805,Z3805⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R Z5136 u100 100),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1789,(R Z5633 u96 96),Z1789,Z1789⟩,⟨Z2686,Z6880,Z2686,Z2686⟩,⟨(R Z4266 u100 100),(R Z7828 u116 116),(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4636,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1028,(R Z5341 u96 96),Z1028,Z1028⟩,⟨(R u71 Z2019 71),Z5745,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,Z7158,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z322 71),Z4965,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,(R Z5438 u96 96),Z1224,Z1224⟩,⟨(R u12 Z2261 12),Z5847,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3620,Z7425,Z3620,Z3620⟩⟩,⟨⟨Z599,Z5047,Z599,Z599⟩,⟨Z1560,Z5549,Z1560,Z1560⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6804 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3858,(R Z7658 u116 116),Z3858,Z3858⟩⟩,⟨⟨Z885,Z5184,Z885,Z885⟩,⟨Z1826,(R Z5649 u96 96),Z1826,Z1826⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z6898,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,Z4312⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5365,Z1079,Z1079⟩,⟨Z2076,Z5771,Z2076,Z2076⟩,⟨Z3353,(R Z7213 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z361 71),(R Z4988 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1346 28),Z5457,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2336,Z5868,Z2336,Z2336⟩,⟨Z3689,(R Z7472 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z663,Z5086,Z663,Z663⟩,⟨Z1659,(R (R Z5595 u96 96) u100 100),Z1659,Z1659⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6826,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z4052,Z7771,Z4052,Z4052⟩⟩,⟨⟨Z915,(R Z5222 u96 96),Z915,Z915⟩,⟨Z1879,(R Z5667 u100 100),Z1879,Z1879⟩,⟨Z2856,Z6942,Z2856,Z2856⟩,Z4366⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4920,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u7 Z1135 7),Z5390,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z5791,Z2194,Z2194⟩,⟨Z3447,Z7266,Z3447,Z3447⟩⟩,⟨⟨Z440,Z5008,Z440,Z440⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5489,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u46 Z2370 46),Z6732,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3775,Z7521,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5115 u96 96) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z5612 u96 96),Z1744,Z1744⟩,⟨Z2669,Z6858,Z2669,Z2669⟩,⟨Z4176,Z7795,Z4176,Z4176⟩⟩,⟨⟨Z966,Z5268,Z966,Z966⟩,⟨Z1921,(R Z5697 u100 100),Z1921,Z1921⟩,⟨Z2884,(R Z7007 u116 116),Z2884,Z2884⟩,(R Z4440 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4510 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,Z5320,Z997,Z997⟩,⟨(R u7 Z1987 7),Z5723,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u123 (R u121 Z3055 121) 123),Z7070,(R u123 (R u121 Z3055 121) 123),(R u123 (R u121 Z3055 121) 123)⟩⟩,⟨⟨Z296,Z4952,Z296,Z296⟩,⟨Z1193,Z5424,Z1193,Z1193⟩,⟨(R u12 Z2249 12),Z5827,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3550,Z7344,Z3550,Z3550⟩⟩,⟨⟨(R Z543 u76 76),Z5033,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1487,(R Z5514 u96 96),Z1487,Z1487⟩,⟨(R Z2451 u79 79),Z6772,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3822,Z7622,Z3822,Z3822⟩⟩,⟨⟨(R u1 Z814 1),Z5150,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u100 100),(R Z5637 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2690,Z6885,Z2690,Z2690⟩,⟨Z4278,(R Z7832 u116 116),Z4278,Z4278⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4646,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5345 u96 96),Z1044,Z1044⟩,⟨Z2030,Z5754,Z2030,Z2030⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7172 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4972,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1232 u96 96),(R Z5442 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2280,Z5851,Z2280,Z2280⟩,⟨Z3644,(R Z7442 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z632,Z5054,Z632,Z632⟩,⟨Z1578,Z5575,Z1578,Z1578⟩,⟨(R u57 Z2512 57),Z6811,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3862,Z7681,Z3862,Z3862⟩⟩,⟨⟨Z894,Z5192,Z894,Z894⟩,⟨Z1830,(R Z5654 u100 100),Z1830,Z1830⟩,⟨Z2827,Z6911,Z2827,Z2827⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4724,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5374,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2081 u100 100),Z5777,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3382,(R Z7225 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z365 71),(R Z4992 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1384,Z5465,Z1384,Z1384⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z6713,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3696,Z7482,Z3696,Z3696⟩⟩,⟨⟨(R u94 Z681 94),Z5092,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u65 Z1689 65),(R Z5599 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6835,Z2623,Z2623⟩,⟨Z4096,Z7777,Z4096,Z4096⟩⟩,⟨⟨Z940,(R Z5236 u96 96),Z940,Z940⟩,⟨Z1898,(R Z5671 u100 100),Z1898,Z1898⟩,⟨Z2860,Z6960,Z2860,Z2860⟩,Z4392⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4929,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5398,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2212 u59 59),Z5797,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3491,(R Z7276 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z473,Z5012,Z473,Z473⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5493,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2407,Z6743,Z2407,Z2407⟩,⟨Z3782,Z7538,Z3782,Z3782⟩⟩,⟨⟨(R u7 Z725 7),(R Z5119 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z5616 u96 96),Z1757,Z1757⟩,⟨Z2673,Z6864,Z2673,Z2673⟩,⟨Z4196,(R Z7801 u116 116),Z4196,Z4196⟩⟩,⟨⟨Z970,Z5274,Z970,Z970⟩,⟨Z1925,(R Z5701 u100 100),Z1925,Z1925⟩,⟨(R (R Z2899 u54 54) u64 64),Z7016,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4452 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4548,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1017 u92 92),Z5324,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1996 7),Z5728,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u123 (R u121 Z3059 121) 123),(R Z7080 u116 116),(R u123 (R u121 Z3059 121) 123),(R u123 (R u121 Z3059 121) 123)⟩⟩,⟨⟨(R u7 Z305 7),Z4956,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1200,Z5429,Z1200,Z1200⟩,⟨Z2253,Z5836,Z2253,Z2253⟩,⟨Z3589,Z7369,Z3589,Z3589⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5037,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5519 u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u46 Z2458 46),Z6788,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3826,(R Z7632 u116 116),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z843 65),Z5163,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,(R Z5641 u96 96),Z1817,Z1817⟩,⟨Z2735,Z6889,Z2735,Z2735⟩,⟨Z4288,(R Z7846 u116 116),Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,(R Z5349 u96 96),Z1067,Z1067⟩,⟨Z2053,Z5758,Z2053,Z2053⟩,⟨(R (R Z3261 u125 125) u128 128),Z7183,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4980 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R Z5447 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5856,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3651,Z7456,Z3651,Z3651⟩⟩,⟨⟨(R Z649 u79 79),Z5064,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5582,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6816 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3880,Z7698,Z3880,Z3880⟩⟩,⟨⟨Z904,Z5201,Z904,Z904⟩,⟨Z1834,(R Z5659 u100 100),Z1834,Z1834⟩,⟨Z2847,Z6923,Z2847,Z2847⟩,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4905,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u94 Z1107 94),Z5378,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2136,Z5782,Z2136,Z2136⟩,⟨Z3388,Z7258,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z369 71),(R Z4998 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5469,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6720,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3719,Z7490,Z3719,Z3719⟩⟩,⟨⟨(R u94 Z690 94),Z5099,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1712,(R Z5603 u96 96),Z1712,Z1712⟩,⟨(R Z2637 u59 59),Z6849,(R Z2637 u59 59),(R Z2637 u59 59)⟩,⟨Z4130,Z7781,Z4130,Z4130⟩⟩,⟨⟨Z944,(R Z5245 u96 96),Z944,Z944⟩,⟨Z1903,(R Z5676 u100 100),Z1903,Z1903⟩,⟨Z2866,Z6975,Z2866,Z2866⟩,Z4412⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4937,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5402,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2224,Z5806,Z2224,Z2224⟩,⟨Z3501,(R Z7288 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z486,Z5016,Z486,Z486⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5499,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2425,Z6752,Z2425,Z2425⟩,⟨Z3787,(R Z7576 u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u12 Z771 12),(R Z5123 u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1761 u100 100),(R Z5623 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2677,Z6868,Z2677,Z2677⟩,⟨Z4244,(R Z7813 u116 116),Z4244,Z4244⟩⟩,⟨⟨Z976,Z5285,Z976,Z976⟩,⟨Z1951,(R Z5705 u100 100),Z1951,Z1951⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7038,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,(R Z4462 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24467 ok24467)
