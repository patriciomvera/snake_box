import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s38850 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 132507192107217) (lf 7305676339897124077576) (lf 90117)) (node (lf 4228128799) (lf 3383707) (lf 7674737337554715590692) (lf 4228128799)) (node (lf 102816283967642) (lf 1053947873035026456) (lf 102816283967642) (lf 102816283967642)) (node (lf 118211661586583) (lf 963872580610621498) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 106507) (lf 1007675) (lf 7305604284502109274124) (lf 106507)) (node (lf 11611185285) (lf 819754097556504628) (lf 8560181070686570725444) (lf 11611185285)) (node (lf 11953832472922519257092) (lf 963856087936204828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14832853197) (lf 1035945568885194824) (lf 14832853197) (lf 14832853197))) (node (node (lf 11879456905) (lf 3522845) (lf 8191075026037589147668) (lf 11879456905)) (node (lf 90673421238059478307602444) (lf 1080969472745799744) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129207314768067) (lf 9150548925446248644652) (lf 129207314768067) (lf 129207314768067)) (node (lf 15504007331) (lf 666607519493423112) (lf 15504007331) (lf 15504007331))) (node (node (lf 18143619768329) (lf 3473749) (lf 8560262110191096102934) (lf 18143619768329)) (node (lf 12550824083) (lf 1117024658043895920) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595533) (lf 8486484157588052852788) (lf 132505178595533) (lf 132505178595533)) (node (lf 109412288176133265261609002) (lf 5682263782215928414216) (lf 109412288176133265261609002) (lf 109412288176133265261609002)))) (node (node (node (lf 1138823) (lf 958515) (lf 7674728314962298044424) (lf 1138823)) (node (lf 14966579351) (lf 9328721944) (lf 7674638259462424887334) (lf 14966579351)) (node (lf 11732417495893935505438) (lf 1080976068271767576) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332287348761) (lf 981890277923422272) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 7453232280287582666764) (lf 81000834017453136196747268)) (node (lf 319525) (lf 1053941275965161483) (lf 319525) (lf 319525)) (node (lf 98531217821735768159698950) (lf 7822230229749414133804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12913153249393756454942) (lf 1117021358502264904) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 12013723795) (lf 3326251) (lf 7674755343157132083220) (lf 12013723795)) (node (lf 7449485359) (lf 131950724382792) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 8043600170231632674868) (lf 114912724082885) (lf 114912724082885)) (node (lf 129757942939812) (lf 909811794976522266) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1269787) (lf 3342687) (lf 7674593216869081333786) (lf 1269787)) (node (lf 105015642841255) (lf 810742494416699416) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430150867) (lf 7527136373262611120182) (lf 14430150867) (lf 14430150867)) (node (lf 1941613) (lf 5903633718300100444168) (lf 1941613) (lf 1941613)))) (node (node (node (lf 2483134469) (lf 1859763) (lf 8191327221019652587528) (lf 2483134469)) (node (lf 123708011454623) (lf 810733704162213916) (lf 7969903258232626429990) (lf 123708011454623)) (node (lf 12819292319) (lf 1080987063388209176) (lf 12819292319) (lf 12819292319)) (node (lf 136904298930391) (lf 8855392024062220468288) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 385055) (lf 3326217) (lf 5682272796012252938260) (lf 385055)) (node (lf 860209) (lf 963870385144250422) (lf 860209) (lf 860209)) (node (lf 57730333745223) (lf 837764093523214380) (lf 57730333745223) (lf 57730333745223)) (node (lf 8265145767599913156766) (lf 9150621000632472748108) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 99516339626131) (lf 3162431) (lf 6272613643467817746454) (lf 99516339626131)) (node (lf 16040583343) (lf 1035944469373550603) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 8855301945472603127860) (lf 1695823) (lf 1695823)) (node (lf 131407143526599) (lf 909823889604427824) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 8043618172539944263818) (lf 3506539) (lf 7453250305681208459296) (lf 8043618172539944263818)) (node (lf 8120623157) (lf 954862082686615576) (lf 8120623157) (lf 8120623157)) (node (lf 119311307530437) (lf 7822338321638029361206) (lf 119311307530437) (lf 119311307530437)) (node (lf 15906480301) (lf 7674539163777948139528) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 581639) (lf 16712130743) (lf 7969660049559096819724) (lf 581639)) (node (lf 11476967587) (lf 819749699241558060) (lf 7674755355251759988778) (lf 11476967587)) (node (lf 4765294659) (lf 810733699665920028) (lf 4765294659) (lf 4765294659)) (node (lf 122610379350227) (lf 9150639008433912496192) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 1695919) (lf 3211543) (lf 7231817312605183361044) (lf 1695919)) (node (lf 129205167055019) (lf 918836587893719098) (lf 129205167055019) (lf 129205167055019)) (node (lf 99135754527527676485861384) (lf 1008900880974020652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 123709890961569) (lf 9150666041026793046100) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 47830836371475) (lf 3424585) (lf 7674611229068567592982) (lf 47830836371475)) (node (lf 1080969475564880016) (lf 1035951068658057312) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14966972619) (lf 8855355988668131672116) (lf 14966972619) (lf 14966972619)) (node (lf 66527500755017) (lf 1044957167595880542) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 88521223397525) (lf 3252619) (lf 6272640672762163413028) (lf 88521223397525)) (node (lf 991257) (lf 1035927976698888216) (lf 991257) (lf 991257)) (node (lf 52232641372183) (lf 8486484158687564480566) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194287) (lf 7453223270889304653832) (lf 16175194287) (lf 16175194287))))) (node (node (node (node (lf 155659) (lf 132507191877809) (lf 8560054936911655288840) (lf 155659)) (node (lf 6375596059) (lf 85770966892568) (lf 8191264186018032074788) (lf 6375596059)) (node (lf 4094124077) (lf 116553870278680) (lf 4094124077) (lf 4094124077)) (node (lf 8191327264458147414166) (lf 1053944574500208698) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 1155211) (lf 1711434936395595836) (lf 6125039685380314759180) (lf 1155211)) (node (lf 6912532515) (lf 98965106786356) (lf 8781695121958818873412) (lf 6912532515)) (node (lf 14295867589) (lf 1080949679992668188) (lf 14295867589) (lf 14295867589)) (node (lf 15101304989) (lf 1035947767908483144) (lf 15101304989) (lf 15101304989))) (node (node (lf 14027202705) (lf 3277089) (lf 7305676346494193844244) (lf 14027202705)) (node (lf 130303739125925) (lf 112159514787912) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058123378647646346) (lf 8634085127377715462188) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15638225093) (lf 909801899774525448) (lf 15638225093) (lf 15638225093))) (node (node (lf 48929945346057) (lf 3408215) (lf 7231844337501482516506) (lf 48929945346057)) (node (lf 93091568025196665124454420) (lf 819740897712504856) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132505178579089) (lf 8486511179185817124916) (lf 132505178579089) (lf 132505178579089)) (node (lf 131407546245323) (lf 6272559592575707807752) (lf 131407546245323) (lf 131407546245323)))) (node (node (node (lf 1204363) (lf 974899) (lf 7674737322161552801800) (lf 1204363)) (node (lf 35736342732825) (lf 117656804573208) (lf 7453340380972290916390) (lf 35736342732825)) (node (lf 106115691405487) (lf 1008922871206674456) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332287332425) (lf 1116998268757803072) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 95118293049477) (lf 3252619) (lf 7453250294686092181516) (lf 95118293049477)) (node (lf 3288653833) (lf 1116991672695062580) (lf 3288653833) (lf 3288653833)) (node (lf 963883583311200390) (lf 8633886968994110799916) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15101321435) (lf 8634031101774372962380) (lf 15101321435) (lf 15101321435))) (node (node (lf 7748434236364146507923) (lf 3522861) (lf 8191291198819703324692) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 963882479772155980) (lf 4228243495) (lf 4228243495)) (node (lf 121509793849485) (lf 8855256909476329340980) (lf 121509793849485) (lf 121509793849485)) (node (lf 61029808136231) (lf 891800695404544032) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 85232590831888008332066826) (lf 3473761) (lf 7453250302382673575962) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 94562832187416) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698602707) (lf 8265006136212335362102) (lf 14698602707) (lf 14698602707)) (node (lf 7584194637) (lf 6493929528659879837704) (lf 7584194637) (lf 7584194637)))) (node (node (node (lf 10000343173) (lf 958549) (lf 5534689831825006821388) (lf 10000343173)) (node (lf 123708011454609) (lf 85771235688476) (lf 7969930279830390702118) (lf 123708011454609)) (node (lf 4362592289) (lf 1080992560946429976) (lf 4362592289) (lf 4362592289)) (node (lf 1117015867454570708) (lf 8634040102376557953088) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 1187975) (lf 3260685) (lf 6493929535256949604372) (lf 1187975)) (node (lf 25841543503907) (lf 1035927976698888203) (lf 25841543503907) (lf 25841543503907)) (node (lf 57729796874309) (lf 7527136367765052981292) (lf 57729796874309) (lf 57729796874309)) (node (lf 53332287299617) (lf 8043744303011894837332) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 117108525670533) (lf 3350935) (lf 7453205264187376533526) (lf 117108525670533)) (node (lf 62126769446957) (lf 1117009265149542484) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449747535) (lf 963869282075738164) (lf 7449747535) (lf 7449747535)) (node (lf 131407143297191) (lf 936857581996605510) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 18143888236565) (lf 3309935) (lf 7305793446681575456800) (lf 18143888236565)) (node (lf 450585) (lf 1035926877187244056) (lf 450585) (lf 450585)) (node (lf 117112149942421) (lf 8633995060882726027318) (lf 117112149942421) (lf 117112149942421)) (node (lf 13503521126143666995278) (lf 6493974564656153624584) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 1630343) (lf 16577781975) (lf 5682272791614206427148) (lf 1630343)) (node (lf 12013854883) (lf 94567328710700) (lf 7305793455477668479024) (lf 12013854883)) (node (lf 13624713411) (lf 8855247889082935050268) (lf 13624713411) (lf 13624713411)) (node (lf 121510733373595) (lf 1035940071326974024) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 2214731789) (lf 3326231) (lf 7969687075554907602964) (lf 2214731789)) (node (lf 8633913990596238000266) (lf 1035930175722176523) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979623499) (lf 7822338316140471222316) (lf 58829979623499) (lf 58829979623499)) (node (lf 1013431976714764448) (lf 9150639020528540401750) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 84023517546408279848181766) (lf 3342667) (lf 7969849206241004863510) (lf 84023517546408279848181766)) (node (lf 3959857203) (lf 1117015861950873696) (lf 3959857203) (lf 3959857203)) (node (lf 16040845519) (lf 8265096207105371308084) (lf 16040845519) (lf 16040845519)) (node (lf 8121098345) (lf 5903588682303826657288) (lf 8121098345) (lf 8121098345))) (node (node (lf 88521223348365) (lf 3449251) (lf 7453232293481722200100) (lf 88521223348365)) (node (lf 94905178124558541550665770) (lf 864793387331960856) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511405016791359471638) (lf 8634085132875273601078) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16040911055) (lf 8781388844198808289288) (lf 16040911055) (lf 16040911055))))) (node (node (node (node (lf 548883) (lf 132506789224625) (lf 7674638242969750470664) (lf 548883)) (node (lf 10805829787) (lf 98965106622488) (lf 8781587017975575740452) (lf 10805829787)) (node (lf 4362575901) (lf 126450682888216) (lf 4362575901) (lf 4362575901)) (node (lf 9076798001593970114710) (lf 8855355991966666555450) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1155085) (lf 16577847487) (lf 7305631306099873546252) (lf 1155085)) (node (lf 100617059360931) (lf 963869285632622644) (lf 8560262136579375169606) (lf 100617059360931)) (node (lf 954875284410613892) (lf 8634031075386093895708) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8265136760400524181660) (lf 1035951066443415624) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1812127763) (lf 3227943) (lf 7969786154746709934100) (lf 1812127763)) (node (lf 1062946280693907620) (lf 117657073008712) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388921869) (lf 8855491092258906521644) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906709701) (lf 891794098334777364) (lf 15906709701) (lf 15906709701))) (node (node (lf 48930482233365) (lf 3391835) (lf 7969714100451206758426) (lf 48930482233365)) (node (lf 99517749035156) (lf 918820090991050776) (lf 99517749035156) (lf 99517749035156)) (node (lf 1080978823360118928) (lf 8634112153373526245428) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 131407411962027) (lf 7305577260705321746440) (lf 131407411962027) (lf 131407411962027)))) (node (node (node (lf 1597587) (lf 811091) (lf 7969903241739952013320) (lf 1597587)) (node (lf 53330676293657) (lf 123154631229464) (lf 7674728331454972461094) (lf 53330676293657)) (node (lf 12953575607) (lf 1117009263874179096) (lf 12953575607) (lf 12953575607)) (node (lf 48933972287513) (lf 8265060184905422045248) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 7526974222789667537028) (lf 3326211) (lf 7674638245168773726220) (lf 7526974222789667537028)) (node (lf 7046750217) (lf 864791193073483830) (lf 7046750217) (lf 7046750217)) (node (lf 8486466157489704943750) (lf 819749695013699628) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025162911) (lf 8486484170782192386124) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 46731190542357) (lf 3227961) (lf 8560289130689348747284) (lf 46731190542357)) (node (lf 11879702695) (lf 1035940071326973963) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323533) (lf 864790089333997620) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608643271) (lf 792724802137096230) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 120407194837147) (lf 3359079) (lf 7674755346455666966554) (lf 120407194837147)) (node (lf 1107989974220161190) (lf 1053936877918584856) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14698569875) (lf 918834384642572342) (lf 14698569875) (lf 14698569875)) (node (lf 1941739) (lf 7674521149379438624776) (lf 1941739) (lf 1941739)))) (node (node (node (lf 11074117765) (lf 8121147479) (lf 6124985642184786214924) (lf 11074117765)) (node (lf 8265006124671624773776) (lf 981870490002604060) (lf 8560262118987189125158) (lf 8265006124671624773776)) (node (lf 11806208975238779502624) (lf 6862963500321660567580) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1794139) (lf 8486484164185122619456) (lf 1794139) (lf 1794139))) (node (node (lf 1302667) (lf 3244303) (lf 7969669061156398088212) (lf 1302667)) (node (lf 90067113590792198824411146) (lf 1053942375476805643) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 8265006130714777223212) (lf 57729259970569) (lf 57729259970569)) (node (lf 1585320401054597152) (lf 9150548947436481200212) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 954848892909928580) (lf 3178821) (lf 8560009908611962896406) (lf 954848892909928580)) (node (lf 106114751766673) (lf 1035945568885194763) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989319) (lf 1080962874132201524) (lf 6375989319) (lf 6375989319)) (node (lf 8781695141208057757862) (lf 936859781019861066) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 33537051025429) (lf 3441009) (lf 7969885240535582031904) (lf 33537051025429)) (node (lf 4362510361) (lf 837769590141796376) (lf 4362510361) (lf 4362510361)) (node (lf 121510330671253) (lf 8486457137089800208438) (lf 121510330671253) (lf 121510330671253)) (node (lf 13503516619794991923246) (lf 7674566185375712411656) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 4899151881) (lf 13872496543863466164312) (lf 7453160222693544607756) (lf 4899151881)) (node (lf 8338730055520019054755) (lf 981879286095626284) (lf 7969885249331675054128) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 7084387479601361141788) (lf 14161600707) (lf 14161600707)) (node (lf 120410684874907) (lf 981901273039798344) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 5435957257) (lf 3244315) (lf 6272613642368306118676) (lf 5435957257)) (node (lf 26941055131661) (lf 1116994971229945914) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 8633995055385167888428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859683) (lf 9150639022727563657306) (lf 1859683) (lf 1859683))) (node (node (lf 819742003734659206) (lf 3490125) (lf 7969876227838769135638) (lf 819742003734659206)) (node (lf 12282405043) (lf 1080990361923141643) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 9150539922645040398388) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712016103) (lf 6493884492663606050824) (lf 16712016103) (lf 16712016103))) (node (node (lf 720662262378037388) (lf 3219847) (lf 7453250307880231714852) (lf 720662262378037388)) (node (lf 94905178124557991190806554) (lf 1116994970222805016) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441748119) (lf 9150620988537844842550) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856913489) (lf 7305658325498614562824) (lf 62129856913489) (lf 62129856913489))))) (node (node (node (node (lf 1138821) (lf 1085498367650955440) (lf 8781442887394336833544) (lf 1138821)) (node (lf 10671579287) (lf 102263909990424) (lf 8560054953404329705510) (lf 10671579287)) (node (lf 1564735) (lf 963882476215304216) (lf 1564735) (lf 1564735)) (node (lf 66526426882133) (lf 8634058113476532584506) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 42334217805837) (lf 16510730430) (lf 6125057699778824273932) (lf 42334217805837)) (node (lf 1035927981061849222) (lf 1035926877187244043) (lf 8560262142076933308496) (lf 1035927981061849222)) (node (lf 56630687883331) (lf 6862999537914772619308) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690001999) (lf 1053968763756265544) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 10403094675) (lf 3195179) (lf 7453376399873705295892) (lf 10403094675)) (node (lf 1433647) (lf 126452897726536) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531386436) (lf 819754093060210740) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 129757943185604) (lf 936831193717538838) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 48930482233353) (lf 3539291) (lf 7453223280784909303834) (lf 48930482233353)) (node (lf 4228309015) (lf 1035913683047514136) (lf 4228309015) (lf 4228309015)) (node (lf 1728595) (lf 837769591081353270) (lf 1728595) (lf 1728595)) (node (lf 1071986469458690218) (lf 8191020976244990836744) (lf 1071986469458690218) (lf 1071986469458690218)))) (node (node (node (lf 1409359877) (lf 2023651) (lf 7969930263337716285448) (lf 1409359877)) (node (lf 87046201075363972919787536) (lf 131950724382744) (lf 7674737338654227218470) (lf 87046201075363972919787536)) (node (lf 12819325111) (lf 1008926169741606936) (lf 12819325111) (lf 12819325111)) (node (lf 66526963769369) (lf 7896161332227578953792) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 253969) (lf 3178761) (lf 7674755338759085572108) (lf 253969)) (node (lf 303113) (lf 918834388870463542) (lf 303113) (lf 303113)) (node (lf 40136939708425) (lf 8264961094718503436332) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967070927) (lf 8634085144969901506636) (lf 14967070927) (lf 14967070927))) (node (node (lf 83417800140907063963435012) (lf 3440955) (lf 7453178242589612261398) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 963886877818667092) (lf 12819226795) (lf 12819226795)) (node (lf 8707800064226900869260) (lf 8043645206227906461748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407277777063) (lf 936839990213214246) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 120409073901723) (lf 3359083) (lf 7453223284083444187168) (lf 120409073901723)) (node (lf 9076653868811560468630) (lf 837768490630152216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308436063486623764) (lf 1008906378532159542) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16175177933) (lf 5903651732698609958920) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 13221798021) (lf 7986667575) (lf 7231790286609372577804) (lf 13221798021)) (node (lf 2617548835) (lf 1080949681804935196) (lf 7674728333653995716650) (lf 2617548835)) (node (lf 12953567392) (lf 8633850931400998748188) (lf 12953567392) (lf 12953567392)) (node (lf 12765696389844703002650) (lf 8634085138372831739968) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 1433735) (lf 3178773) (lf 6125012668180596998164) (lf 1433735)) (node (lf 102815948431523) (lf 1116992772206690358) (lf 102815948431523) (lf 102815948431523)) (node (lf 57730333745161) (lf 9150449846254446313516) (lf 57730333745161) (lf 57730333745161)) (node (lf 123710025179345) (lf 8855446078252865290324) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 954862087519248516) (lf 3260743) (lf 7453232285785140805654) (lf 954862087519248516)) (node (lf 864788446912544912) (lf 1053962168901124186) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448519) (lf 8043699249423435006004) (lf 14027448519) (lf 14027448519)) (node (lf 1908841) (lf 999913474740699216) (lf 1908841) (lf 1908841))) (node (node (lf 10478020867438799962132) (lf 3359091) (lf 8191264183819008819232) (lf 10478020867438799962132)) (node (lf 8120606745) (lf 954863182198259736) (lf 8120606745) (lf 8120606745)) (node (lf 990909030104334484) (lf 8265105215404137693238) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192090799) (lf 6272631650169745866760) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 79174032212100) (lf 136905708339416) (lf 6125012663782550487052) (lf 79174032212100)) (node (lf 11611185315) (lf 1080958477897957420) (lf 7674755366246876266558) (lf 11611185315)) (node (lf 8338874188302428700867) (lf 8633941003393546321948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 990912328639266970) (lf 1080980466318344264) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 10805715085) (lf 3375389) (lf 7305631310497920057364) (lf 10805715085)) (node (lf 26941055082509) (lf 981890281211904064) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 8265096202707324796972) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859779) (lf 9150639026026098540640) (lf 1859779) (lf 1859779))) (node (node (lf 7896026205551422750854) (lf 3342673) (lf 7674755344256643710998) (lf 7896026205551422750854)) (node (lf 12550856883) (lf 1117019160754192486) (lf 12550856883) (lf 12550856883)) (node (lf 101553310987325458780586000) (lf 8634040095779488186420) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1925227) (lf 7674476113383164837896) (lf 1925227) (lf 1925227))) (node (node (lf 990879889489035404) (lf 3441021) (lf 7453277329477995986980) (lf 990879889489035404)) (node (lf 102816351084699) (lf 963875879145439256) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311441649815) (lf 864793387868880954) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488510795824) (lf 8191102041038283653128) (lf 13577312605488510795824) (lf 13577312605488510795824)))))) (node (node (node (node (node (lf 155653) (lf 132507192107185) (lf 7453250292487068925960) (lf 155653)) (node (lf 6375612447) (lf 100064886702087) (lf 7969885242734605287460) (lf 6375612447)) (node (lf 855786745484361882) (lf 1080969471201902616) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135804653068487) (lf 981886979388538938) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 221195) (lf 1007725) (lf 7453178237092054122508) (lf 221195)) (node (lf 12148056197) (lf 837768496066019380) (lf 7969930296323065118788) (lf 12148056197)) (node (lf 117111747289283) (lf 981870486714122268) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832853149) (lf 1053959967663112264) (lf 14832853149) (lf 14832853149))) (node (node (lf 14026940553) (lf 3178785) (lf 7453223277486374420500) (lf 14026940553)) (node (lf 97318390292645) (lf 1116998269764829248) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 8486484153190006341676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772442819) (lf 666607519896076296) (lf 15772442819) (lf 15772442819))) (node (node (lf 2214797335) (lf 3490133) (lf 6125039693076896153626) (lf 2214797335)) (node (lf 6863008549520194945170) (lf 1117024658312331376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132506252353743) (lf 8634058110177997701172) (lf 132506252353743) (lf 132506252353743)) (node (lf 109412288176133265261412394) (lf 5903624711100845686792) (lf 109412288176133265261412394) (lf 109412288176133265261412394)))) (node (node (node (lf 1204359) (lf 1007735) (lf 7969876220142187741192) (lf 1204359)) (node (lf 14966841503) (lf 112159514787864) (lf 7969786164642314584102) (lf 14966841503)) (node (lf 11732417495893667069982) (lf 1117004865827602456) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426882121) (lf 1008911876090298432) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 95118293082253) (lf 3195139) (lf 7674593209172499939340) (lf 95118293082253)) (node (lf 2617548809) (lf 1053941278180196404) (lf 2617548809) (lf 2617548809)) (node (lf 127007486173379) (lf 7896017206044386557996) (lf 127007486173379) (lf 127007486173379)) (node (lf 12913153249393488019486) (lf 1117024657037197384) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 14161207443) (lf 3375405) (lf 7969903248337021779988) (lf 14161207443)) (node (lf 3154468903) (lf 136348502523976) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301387) (lf 8264961099116549947444) (lf 121510062301387) (lf 121510062301387)) (node (lf 1892455) (lf 909811795379175450) (lf 1892455) (lf 1892455))) (node (node (lf 32437539397651) (lf 3375457) (lf 7969741122048971030554) (lf 32437539397651)) (node (lf 105015642841239) (lf 819749693805658136) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698586323) (lf 7822284278442500816950) (lf 14698586323) (lf 14698586323)) (node (lf 7584194667) (lf 6051207670890045292552) (lf 7584194667) (lf 7584194667)))) (node (node (node (lf 4630618117) (lf 1728691) (lf 8560262102494514708488) (lf 4630618117)) (node (lf 106113677893777) (lf 819740903416971292) (lf 8191264187117543702566) (lf 106113677893777)) (node (lf 7084410014100092207262) (lf 1117015860944044056) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136904298930389) (lf 9150539929242110165056) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 647215) (lf 3178765) (lf 5903633724897170210836) (lf 647215)) (node (lf 7046832137) (lf 981884783653765174) (lf 7046832137) (lf 7046832137)) (node (lf 48933166964745) (lf 7527109346167288709164) (lf 48933166964745) (lf 48933166964745)) (node (lf 1843297) (lf 8855491109851092566092) (lf 1843297) (lf 1843297))) (node (node (lf 117108525670547) (lf 3211583) (lf 6493974572352735019030) (lf 117108525670547)) (node (lf 1450033) (lf 1053958870366240852) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 9150449850652492824628) (lf 5436465227) (lf 5436465227)) (node (lf 131407143526567) (lf 936845487368699952) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 8043618171440365453450) (lf 3539307) (lf 7453277327278972731424) (lf 8043618171440365453450)) (node (lf 532535) (lf 963869282075574296) (lf 532535) (lf 532535)) (node (lf 119311307530389) (lf 8043699250522946633782) (lf 119311307530389) (lf 119311307530389)) (node (lf 1957999) (lf 7969687068957837836296) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1122439) (lf 2023655) (lf 8191020978444014092300) (lf 1122439)) (node (lf 12013838499) (lf 819749699509993516) (lf 7969903260431649685546) (lf 12013838499)) (node (lf 5033730115) (lf 8043591149838238384156) (lf 5033730115) (lf 5033730115)) (node (lf 122610379350219) (lf 9150666030031676768320) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 7600842271574581133446) (lf 3227927) (lf 7305604288900155785236) (lf 7600842271574581133446)) (node (lf 6862972516324592599178) (lf 954865384912748602) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 1053936877918814252) (lf 1663051) (lf 1663051)) (node (lf 123709890896033) (lf 9150566962934502342742) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 84022336846697872777953286) (lf 3457353) (lf 7969759134248457289750) (lf 84022336846697872777953286)) (node (lf 1080969475564863632) (lf 1035951066443415563) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16040714443) (lf 9150503893848021368884) (lf 16040714443) (lf 16040714443)) (node (lf 8121032807) (lf 1071984262918291560) (lf 8121032807) (lf 8121032807))) (node (node (lf 121506840682651) (lf 3375481) (lf 6494001601647080685604) (lf 121506840682651)) (node (lf 11511308769138041061400) (lf 1053942375476805656) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 65427317907479) (lf 8634058111277509328950) (lf 65427317907479) (lf 65427317907479)) (node (lf 16040943847) (lf 7674584199774221926408) (lf 16040943847) (lf 16040943847))))) (node (node (node (node (lf 286731) (lf 132507057856721) (lf 7231916385199915925512) (lf 286731)) (node (lf 4228112407) (lf 85771235328024) (lf 8560199067492894195748) (lf 4228112407)) (node (lf 4094124061) (lf 117653516124184) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571222) (lf 1080966172667084858) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1269899) (lf 1941725) (lf 6272613637970259607564) (lf 1269899)) (node (lf 3691372583) (lf 98965375221812) (lf 8560199086184591867974) (lf 3691372583)) (node (lf 117111747289221) (lf 8855355975473992138780) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832804045) (lf 1053962166686400584) (lf 14832804045) (lf 14832804045))) (node (node (lf 1204243) (lf 3293473) (lf 7453250299084138692628) (lf 1204243)) (node (lf 97318390243469) (lf 116557292929096) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478159274122) (lf 8855446056262632734764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638225061) (lf 936823497538797576) (lf 15638225061) (lf 15638225061))) (node (node (lf 5972893719) (lf 3424599) (lf 7305631313796454940698) (lf 5972893719)) (node (lf 99517816152213) (lf 837755296490422296) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353681) (lf 8634085131775761973300) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407546245291) (lf 6493920521460625080328) (lf 131407546245291) (lf 131407546245291)))) (node (node (node (lf 1335435) (lf 1007715) (lf 7969885227341442498568) (lf 1335435)) (node (lf 53328528777241) (lf 117657073008664) (lf 7969849215037097885734) (lf 53328528777241)) (node (lf 106115691405471) (lf 1035944469373550616) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526963769429) (lf 7822338327135587500096) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 112711552835717) (lf 3260675) (lf 7674611223571009454092) (lf 112711552835717)) (node (lf 7046832167) (lf 1116991672963498036) (lf 7046832167) (lf 7046832167)) (node (lf 1035941177349128326) (lf 8855247897879028072492) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123710025195679) (lf 8855392030659290234956) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1220629) (lf 3424565) (lf 8560226080294565445652) (lf 1220629)) (node (lf 7449468967) (lf 981896878013235276) (lf 7449468967) (lf 7449468967)) (node (lf 121510062301381) (lf 9150404814656219037748) (lf 121510062301381) (lf 121510062301381)) (node (lf 108203214782563847118798918) (lf 936836691678330912) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 85232590957989897477251082) (lf 3490145) (lf 7453277323980437848090) (lf 85232590957989897477251082)) (node (lf 135802505322647) (lf 918828887084204056) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134467) (lf 8633941017687197483062) (lf 14430134467) (lf 14430134467)) (node (lf 7584194605) (lf 7231799291609604079624) (lf 7584194605) (lf 7584194605)))) (node (node (node (lf 11074084997) (lf 958517) (lf 5682263784414951669772) (lf 11074084997)) (node (lf 864779649745649808) (lf 918820095219302428) (lf 8191291208715307974694) (lf 864779649745649808)) (node (lf 35738356162593) (lf 1117021358502264856) (lf 35738356162593) (lf 35738356162593)) (node (lf 136354006221012) (lf 8855401031261475225664) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 1302673) (lf 3293453) (lf 7305586274501646270484) (lf 1302673)) (node (lf 32438747504683) (lf 1035927979182309430) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120437257) (lf 7822284272944942678060) (lf 44535120437257) (lf 44535120437257)) (node (lf 1585320401457315920) (lf 8265105231896812109908) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 117110136348821) (lf 3440961) (lf 7674566193072293806102) (lf 117110136348821)) (node (lf 7583834161) (lf 981902375839809622) (lf 7583834161) (lf 7583834161)) (node (lf 5302214727) (lf 981883680853655604) (lf 5302214727) (lf 5302214727)) (node (lf 135805189808295) (lf 936857582399258694) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 18143888236557) (lf 3342703) (lf 7453367399271520305184) (lf 18143888236557)) (node (lf 991287) (lf 1053941275965161496) (lf 991287) (lf 991287)) (node (lf 121510599237829) (lf 8855355989767643299894) (lf 121510599237829) (lf 121510599237829)) (node (lf 110620845065368920025317422) (lf 7231844327605877866504) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 1677795333) (lf 16577781943) (lf 5903633720499123699724) (lf 1677795333)) (node (lf 15235080355) (lf 918828891312324652) (lf 7674728336952530599984) (lf 15235080355)) (node (lf 14161584323) (lf 9150395794262824747036) (lf 14161584323) (lf 14161584323)) (node (lf 122610245066955) (lf 1053954470104891464) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 5435957261) (lf 3424537) (lf 8191048004439824875540) (lf 5435957261)) (node (lf 8633913991695749628042) (lf 1035930178205564986) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979639883) (lf 8043699245025388494892) (lf 58829979639883) (lf 58829979639883)) (node (lf 1013431976714698912) (lf 8634085152666482901082) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 84023517546408279781031942) (lf 3391821) (lf 7305793441184017317910) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 1117015862219309152) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 8486457135990288580660) (lf 1712209) (lf 1712209)) (node (lf 7584161865) (lf 6051162634893771505672) (lf 7584161865) (lf 7584161865))) (node (node (lf 121506840682645) (lf 3473785) (lf 7674593222366639472676) (lf 121506840682645)) (node (lf 94905178124558541550665754) (lf 102259413696536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215052822) (lf 8855446061760190873654) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16040911023) (lf 6272640657369000624136) (lf 16040911023) (lf 16040911023))))) (node (node (node (node (lf 548899) (lf 1085498367919587536) (lf 7969786148149640167432) (lf 548899)) (node (lf 10805829783) (lf 98965375057944) (lf 6494019617145101828134) (lf 10805829783)) (node (lf 4094074925) (lf 128649974579224) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 8265096210403906191418) (lf 1777753) (lf 1777753))) (node (node (lf 24740957921293) (lf 16577716415) (lf 7453205258689818394636) (lf 24740957921293)) (node (lf 127005875298467) (lf 981883684142137396) (lf 8560289158177139441734) (lf 127005875298467)) (node (lf 1630279) (lf 8855392004271011168284) (lf 1630279) (lf 1630279)) (node (lf 1826911) (lf 1053965465221333064) (lf 1826911) (lf 1826911))) (node (node (lf 3422773267) (lf 3260711) (lf 7453340371076686266388) (lf 3422773267)) (node (lf 1062946280693907596) (lf 119856096297032) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 42336231399437) (lf 9150638997438796218412) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906709669) (lf 936830094608564244) (lf 15906709669) (lf 15906709669))) (node (node (lf 1677893641) (lf 3440987) (lf 8191075029336124031002) (lf 1677893641)) (node (lf 12148048020) (lf 954848888546885656) (lf 12148048020) (lf 12148048020)) (node (lf 8855446076609906966672) (lf 8855491096656953032756) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 131407411765419) (lf 7453151213295266594824) (lf 131407411765419) (lf 131407411765419)))) (node (node (node (lf 1597603) (lf 811059) (lf 8191264170624869285896) (lf 1597603)) (node (lf 87045020344130017658339344) (lf 126452897726488) (lf 7969876236634862157862) (lf 87045020344130017658339344)) (node (lf 12953575599) (lf 1008923970718318616) (lf 12953575599) (lf 12953575599)) (node (lf 66526426865689) (lf 8633995066380284166208) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 7527046280383705464964) (lf 3350935) (lf 7969786150348663422988) (lf 7527046280383705464964)) (node (lf 401445) (lf 100064618414134) (lf 401445) (lf 401445)) (node (lf 44535120453701) (lf 7527091331768779194412) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101321423) (lf 8634058123372137234508) (lf 15101321423) (lf 15101321423))) (node (node (lf 46732801155093) (lf 3309881) (lf 5903651740395191353366) (lf 46732801155093)) (node (lf 12819243183) (lf 1053954472319729740) (lf 12819243183) (lf 12819243183)) (node (lf 121509793800333) (lf 7527136372163099492404) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108608643239) (lf 909818392046288934) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 102814874558611) (lf 3408231) (lf 7969903251635556663322) (lf 102814874558611)) (node (lf 1107989974220161174) (lf 1080958476085461016) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8043744303020015894674) (lf 954863182198407222) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 15906726093) (lf 7969669054559328321544) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 13221601413) (lf 8121147447) (lf 6272559594774731063308) (lf 13221601413)) (node (lf 1008911880453079184) (lf 1008892087766876188) (lf 8781695105466144456742) (lf 1008911880453079184)) (node (lf 106115691323553) (lf 7084324429206577840156) (lf 106115691323553) (lf 106115691323553)) (node (lf 52232909905947) (lf 8634058116775067467840) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 1433739) (lf 3260687) (lf 8191029990041315360788) (lf 1433739)) (node (lf 90068884478223274941366282) (lf 1053942377691824182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333810761) (lf 8486367059599694495788) (lf 57730333810761) (lf 57730333810761)) (node (lf 123710025212121) (lf 8634058127770183745620) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 954862087519248530) (lf 3162439) (lf 6125057705276382412822) (lf 954862087519248530)) (node (lf 132504104607917) (lf 1053959969877868630) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731143) (lf 1116991671688036404) (lf 7449731143) (lf 7449731143)) (node (lf 9076843046387410583718) (lf 972888578441543754) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 18143888187405) (lf 3457393) (lf 8560181050895361425440) (lf 18143888187405)) (node (lf 8120705077) (lf 864791188308672536) (lf 8120705077) (lf 8120705077)) (node (lf 990910679573217476) (lf 8634031089679745056822) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507192090855) (lf 7969714090555602108424) (lf 132507192090855) (lf 132507192090855)))) (node (node (node (lf 79791760533807327459983364) (lf 136905775456473) (lf 7674521151578461880332) (lf 79791760533807327459983364)) (node (lf 1351717) (lf 1008900883859898412) (lf 7674755358550294872112) (lf 1351717)) (node (lf 15235342531) (lf 8633913981795782049820) (lf 15235342531) (lf 15235342531)) (node (lf 999920078253867210) (lf 1008922871206674504) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 3288604689) (lf 3277083) (lf 6493974571253223391252) (lf 3288604689)) (node (lf 24741897609229) (lf 1116994971498381370) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 8855355984270085161004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181492323) (lf 9150666044325327929434) (lf 7181492323) (lf 7181492323))) (node (node (lf 963857191810515078) (lf 3178833) (lf 7674737329858134196246) (lf 963857191810515078)) (node (lf 12550840499) (lf 1080990363735162982) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418185) (lf 8043744285419708792884) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905372803303) (lf 7231754255613330292744) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 990879889489084564) (lf 3375485) (lf 7969759141945038684196) (lf 990879889489084564)) (node (lf 105015911276715) (lf 105557948629016) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610110881991) (lf 8855491097756464660534) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856716849) (lf 7453232278088559411208) (lf 62129856716849) (lf 62129856716849))))) (node (node (node (node (lf 1204357) (lf 1085497268139327664) (lf 7453340364479616499720) (lf 1204357)) (node (lf 12819095707) (lf 105562176487448) (lf 7231916401692590342182) (lf 12819095707)) (node (lf 35738356244535) (lf 1008918473160097816) (lf 35738356244535) (lf 35738356244535)) (node (lf 48934106603545) (lf 918839882200711232) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 80999653353768227677749252) (lf 16510599358) (lf 7453223273088327909388) (lf 80999653353768227677749252)) (node (lf 1035927981531652230) (lf 1035926879670681652) (lf 8781695128555888640080) (lf 1035927981531652230)) (node (lf 98530627489893313900199942) (lf 7084360466799689891884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690001951) (lf 1080990361923141704) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 12013707411) (lf 3244331) (lf 7969885233938512265236) (lf 12013707411)) (node (lf 3288719403) (lf 126450682888203) (lf 3288719403) (lf 3288719403)) (node (lf 12249124497688531386380) (lf 7527091336166825705524) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 129757943185572) (lf 936831194120192022) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 5972959257) (lf 3162463) (lf 6494001596149522546714) (lf 5972959257)) (node (lf 3691307031) (lf 1053928081825431576) (lf 3691307031) (lf 3691307031)) (node (lf 5839167571) (lf 7527109351664846848054) (lf 5839167571) (lf 5839167571)) (node (lf 1071986469458493610) (lf 8559955857719852957704) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 2483101701) (lf 2023635) (lf 8191291192222633558024) (lf 2483101701)) (node (lf 87046201075363972785569808) (lf 136348502523928) (lf 7969885243834116915238) (lf 87046201075363972785569808)) (node (lf 12819325103) (lf 1117012562409111576) (lf 12819325103) (lf 12819325103)) (node (lf 66526426767385) (lf 8043735284817523802176) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 385041) (lf 3211529) (lf 7969903243938975268876) (lf 385041)) (node (lf 860197) (lf 954863185621057590) (lf 860197) (lf 860197)) (node (lf 48933703852103) (lf 8633895976193365557292) (lf 48933703852103) (lf 48933703852103)) (node (lf 14967070879) (lf 9150593979034708475980) (lf 14967070879) (lf 14967070879))) (node (node (lf 83418980732527781374738436) (lf 3473723) (lf 7674539171474529533974) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 981901276328181844) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898132620) (lf 8265006135112823734324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 135805324288199) (lf 972868787232243750) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 120409073868947) (lf 3391851) (lf 6494001599448057430048) (lf 120409073868947)) (node (lf 4362526773) (lf 864790088797028376) (lf 4362526773) (lf 4362526773)) (node (lf 12544308434414017740820) (lf 1053942375476953142) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16175177901) (lf 6051225685288554807304) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 73735) (lf 2040055) (lf 7305577262904345001996) (lf 73735)) (node (lf 2885984291) (lf 1116978478555529244) (lf 7969876238833885413418) (lf 2885984291)) (node (lf 106115624206496) (lf 6715425576528734748700) (lf 106115624206496) (lf 106115624206496)) (node (lf 12765696389844702937114) (lf 8855446067257749012544) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 1695879) (lf 3195157) (lf 6272586620770541846548) (lf 1695879)) (node (lf 129204227498147) (lf 1116992772475125814) (lf 129204227498147) (lf 129204227498147)) (node (lf 99135754527527676485877828) (lf 918828887084433452) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 123710025179297) (lf 9150593983432754987092) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1237015) (lf 3293511) (lf 7674593214670058078230) (lf 1237015)) (node (lf 1080969475564880044) (lf 1080983766665396314) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14966989007) (lf 8265060178308352278580) (lf 14966989007) (lf 14966989007)) (node (lf 66528037642343) (lf 999917872787210328) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10478020867438799962124) (lf 3391859) (lf 7969930276531855818784) (lf 10478020867438799962124)) (node (lf 532505) (lf 963870381587218456) (lf 532505) (lf 532505)) (node (lf 990910679573102740) (lf 8634040096878999814198) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16175194343) (lf 6493992579054663139336) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 9195012228) (lf 16712007896) (lf 6272586616372495335436) (lf 9195012228)) (node (lf 12148056227) (lf 1116987274648551468) (lf 7969903271426765963326) (lf 12148056227)) (node (lf 1613893) (lf 9150449837458353291292) (lf 1613893) (lf 1613893)) (node (lf 999919527894007962) (lf 1117009263874179144) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 11879456909) (lf 3440925) (lf 7453205263087864905748) (lf 11879456909)) (node (lf 33538393350157) (lf 1008911878707740736) (lf 33538393350157) (lf 33538393350157)) (node (lf 129207314784459) (lf 8634031084182186917932) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859747) (lf 9150666047623862812768) (lf 1859747) (lf 1859747))) (node (node (lf 18143619768341) (lf 3375445) (lf 7969903249436533407766) (lf 18143619768341)) (node (lf 12282388643) (lf 1080992562758418538) (lf 12282388643) (lf 12282388643)) (node (lf 101553901283135817486237712) (lf 8855401024664405458996) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 61030076604459) (lf 7969624018563054534664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302559) (lf 3473789) (lf 7674638258362913259556) (lf 1302559)) (node (lf 104466155454634) (lf 981890277923356696) (lf 104466155454634) (lf 104466155454634)) (node (lf 135804250415255) (lf 8633941019886220738618) (lf 135804250415255) (lf 135804250415255)) (node (lf 13577312605488242360368) (lf 8560036922513145774088) (lf 13577312605488242360368) (lf 13577312605488242360368)))))) (node (node (node (node (node (lf 286725) (lf 132507192074449) (lf 7674611221371986198536) (lf 286725)) (node (lf 2080595991) (lf 119856096296967) (lf 8781541981979301953572) (lf 2080595991)) (node (lf 4362575931) (lf 1116998268757737496) (lf 4362575931) (lf 4362575931)) (node (lf 122609976533143) (lf 1008908577555415098) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 352267) (lf 1007677) (lf 7674539165976971395084) (lf 352267)) (node (lf 810742502000967812) (lf 864790093561856052) (lf 8560226106682844512324) (lf 810742502000967812)) (node (lf 13758931139) (lf 1008892084880998428) (lf 13758931139) (lf 13758931139)) (node (lf 15101305045) (lf 1117010363385823304) (lf 15101305045) (lf 15101305045))) (node (node (lf 11879587985) (lf 3211553) (lf 6494001592850987663380) (lf 11879587985)) (node (lf 130304007577771) (lf 1116998270033264704) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634004080183119200394) (lf 8634058105779951190060) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772442787) (lf 747672313188892680) (lf 15772442787) (lf 15772442787))) (node (node (lf 48930482233367) (lf 3539285) (lf 6272613645666841002010) (lf 48930482233367)) (node (lf 1482805) (lf 774704900767711256) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 8855419039062914973748) (lf 132506252353741) (lf 132506252353741)) (node (lf 109412288167125515646877738) (lf 6051198663690790535176) (lf 109412288167125515646877738) (lf 109412288167125515646877738)))) (node (node (node (lf 1335431) (lf 974947) (lf 8560172030501967134728) (lf 1335431)) (node (lf 1318945) (lf 116557292929048) (lf 8560081975002093977638) (lf 1318945)) (node (lf 11732412989545260630046) (lf 963886874261880856) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 48934106505241) (lf 1053947873035092032) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 112710479126669) (lf 3219847) (lf 7969741114352389636108) (lf 112710479126669)) (node (lf 7046750245) (lf 1080962875676033076) (lf 7046750245) (lf 7046750245)) (node (lf 127008023044291) (lf 8043591158634331406380) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025195735) (lf 8043735291414593568844) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 12013756563) (lf 3440941) (lf 8191264177221939052564) (lf 12013756563)) (node (lf 4228243499) (lf 136348770959432) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323595) (lf 8486322028001467220020) (lf 130306155323595) (lf 130306155323595)) (node (lf 61029942616135) (lf 999883787524096026) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 50031738724379) (lf 3408225) (lf 8191102050933888303130) (lf 50031738724379)) (node (lf 100617327796375) (lf 837764092583575576) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916739) (lf 7896071254737473241142) (lf 14295916739) (lf 14295916739)) (node (lf 7315742797) (lf 6124994647185017716744) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 4630683653) (lf 135255098540210) (lf 8781623031379431981064) (lf 4630683653)) (node (lf 123705863938193) (lf 837755301926486044) (lf 8560199068592405823526) (lf 123705863938193)) (node (lf 1581121) (lf 1053968763756265496) (lf 1581121) (lf 1581121)) (node (lf 1117015867454570708) (lf 8043744292016778559552) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 81605370723245044590002182) (lf 3195149) (lf 6124994653782087483412) (lf 81605370723245044590002182)) (node (lf 860169) (lf 1008906381149601846) (lf 860169) (lf 860169)) (node (lf 57729259986953) (lf 8633913990591875072044) (lf 57729259986953) (lf 57729259986953)) (node (lf 53332690018337) (lf 9150639015030982262860) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 117110136283283) (lf 3277119) (lf 7231844335302459260950) (lf 117110136283283)) (node (lf 4362477613) (lf 1080980467862077524) (lf 4362477613) (lf 4362477613)) (node (lf 5436465223) (lf 918833285130944564) (lf 5436465223) (lf 5436465223)) (node (lf 127008828350631) (lf 936845487771353136) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 8043618172539877081226) (lf 3244399) (lf 8560081971703559094304) (lf 8043618172539877081226)) (node (lf 4362526745) (lf 981883680853491736) (lf 4362526745) (lf 4362526745)) (node (lf 121510330785989) (lf 8265060179407863906358) (lf 121510330785989) (lf 121510330785989)) (node (lf 62129856929895) (lf 6051252706886319079432) (lf 62129856929895) (lf 62129856929895)))) (node (node (node (lf 1237127) (lf 2023639) (lf 8559955859918876213260) (lf 1237127)) (node (lf 15235063971) (lf 837764098019508268) (lf 8191327239711350259754) (lf 15235063971)) (node (lf 5033746499) (lf 8486313007608072929308) (lf 5033746499) (lf 5033746499)) (node (lf 122610379350171) (lf 954875276826345544) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1187857) (lf 3277079) (lf 7453178241490100633620) (lf 1187857)) (node (lf 8633859947400709554314) (lf 981886982677020730) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033081294923) (lf 1080958476085690412) (lf 50033081294923) (lf 50033081294923)) (node (lf 123709622460577) (lf 9150593984532266614870) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 84023517438318590189256710) (lf 3490121) (lf 7674638250666331865110) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 1035951068926492768) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 7896161325630509187124) (lf 14966972615) (lf 14966972615)) (node (lf 7047274569) (lf 5460866824533992112136) (lf 7047274569) (lf 7047274569))) (node (node (lf 86322065875085) (lf 3408249) (lf 7231871364596804927524) (lf 86322065875085)) (node (lf 1531963) (lf 1080963973643681816) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 8855419040162426601526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16040943823) (lf 7969732104954111623176) (lf 16040943823) (lf 16040943823))))) (node (node (node (node (lf 548875) (lf 132507057856689) (lf 7305703361494888349704) (lf 548875)) (node (lf 6375596055) (lf 94567060045848) (lf 8781559996377811468324) (lf 6375596055)) (node (lf 4362575925) (lf 119852807815192) (lf 4362575925) (lf 4362575925)) (node (lf 9076770979996205891734) (lf 1116994970222919738) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1400971) (lf 1933532) (lf 7010483400919983849484) (lf 1400971)) (node (lf 6912663591) (lf 918833289358835764) (lf 7969930297422576746566) (lf 6912663591)) (node (lf 13758931077) (lf 8043735265026314502172) (lf 13758931077) (lf 13758931077)) (node (lf 14832803997) (lf 1080983764853276744) (lf 14832803997) (lf 14832803997))) (node (node (lf 1543675923) (lf 3326241) (lf 7453277320681902964756) (lf 1543675923)) (node (lf 130304007577765) (lf 116557561364552) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 9150593961442522431532) (lf 1679437) (lf 1679437)) (node (lf 15906660549) (lf 765688910319009804) (lf 15906660549) (lf 15906660549))) (node (node (lf 18143619751945) (lf 3473751) (lf 7453205266386399789082) (lf 18143619751945)) (node (lf 12148162724) (lf 864776894657298456) (lf 12148162724) (lf 12148162724)) (node (lf 1080987069898670284) (lf 8855446060660679245876) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 130307900137643) (lf 7010429355525432049672) (lf 130307900137643) (lf 130307900137643)))) (node (node (node (lf 1597579) (lf 1007699) (lf 8560181037701221892104) (lf 1597579)) (node (lf 35736342732817) (lf 119856096296984) (lf 7305793449980110340134) (lf 35736342732817)) (node (lf 12953575611) (lf 1053958868151468056) (lf 12953575611) (lf 12953575611)) (node (lf 53332287332377) (lf 7896125303430559924288) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 112711552966797) (lf 3293443) (lf 7969759128750899150860) (lf 112711552966797)) (node (lf 319497) (lf 837769595309211702) (lf 319497) (lf 319497)) (node (lf 1035945575395639430) (lf 9150395803058917769260) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123710025162959) (lf 9150539935839179931724) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 46731190509587) (lf 3359031) (lf 8560262109091584475156) (lf 46731190509587)) (node (lf 7449600047) (lf 981896878281670732) (lf 7449600047) (lf 7449600047)) (node (lf 130306155323589) (lf 7084387492795500675124) (lf 130306155323589) (lf 130306155323589)) (node (lf 108203214782563847118798886) (lf 972865488697360416) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 85232590957989897410068490) (lf 3514795) (lf 7674728324857902694426) (lf 85232590957989897410068490)) (node (lf 135801968320663) (lf 954857684640038936) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 8855301946572114755638) (lf 14430134419) (lf 14430134419)) (node (lf 7315497005) (lf 7305586267904576503816) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 13221568645) (lf 2023543) (lf 5903624713299868942348) (lf 13221568645)) (node (lf 1008894837821505680) (lf 954848892238331932) (lf 8560226090190170095654) (lf 1008894837821505680)) (node (lf 35738221944865) (lf 1117024657037197336) (lf 35738221944865) (lf 35738221944865)) (node (lf 136354476007638) (lf 9150548936441364922432) (lf 136354476007638) (lf 136354476007638))) (node (node (lf 1433745) (lf 3162383) (lf 7453160227091591118868) (lf 1433745)) (node (lf 32438613270563) (lf 1053942375476805639) (lf 32438613270563) (lf 32438613270563)) (node (lf 57730333745221) (lf 7896071249239915102252) (lf 57730333745221) (lf 57730333745221)) (node (lf 1585320401457315872) (lf 8634040113371674230868) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 117110136283269) (lf 3522881) (lf 7969714098252183502870) (lf 117110136283269)) (node (lf 106114751783085) (lf 1008923973335646294) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 1008905279020531764) (lf 6375989323) (lf 6375989323)) (node (lf 9076870068535266394310) (lf 972886379418288198) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 33537319477275) (lf 3375473) (lf 7674728328156437577760) (lf 33537319477275)) (node (lf 8120623129) (lf 1080962874132037656) (lf 8120623129) (lf 8120623129)) (node (lf 121510599237781) (lf 9150503894947532996662) (lf 121510599237781) (lf 121510599237781)) (node (lf 13503521126143666798638) (lf 7305631303900850290696) (lf 13503521126143666798638) (lf 13503521126143666798638)))) (node (node (node (lf 1677860873) (lf 16577650871) (lf 6272568601973985820684) (lf 1677860873)) (node (lf 12013887651) (lf 954857688331354156) (lf 7969876242132420296752) (lf 12013887651)) (node (lf 15235326147) (lf 7822239228152575868956) (lf 15235326147) (lf 15235326147)) (node (lf 122610245066907) (lf 1117004865827602504) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 2214731785) (lf 3162395) (lf 8559982885914686996500) (lf 2214731785)) (node (lf 1417261) (lf 1053944576715079738) (lf 1417261) (lf 1417261)) (node (lf 58829979607107) (lf 8265060173910305767468) (lf 58829979607107) (lf 58829979607107)) (node (lf 1013431976446263456) (lf 9150593986731289870426) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 100615985488019) (lf 3440973) (lf 7453367393773962166294) (lf 100615985488019)) (node (lf 3959840803) (lf 1053968763756265483) (lf 3959840803) (lf 3959840803)) (node (lf 44535523156041) (lf 8634031088580233429044) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121032777) (lf 6124949611188743929864) (lf 8121032777) (lf 8121032777))) (node (node (lf 121506840682637) (lf 3506553) (lf 8560036937906308562980) (lf 121506840682637)) (node (lf 94905178124558541550600218) (lf 963872580610506776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110882003) (lf 9150593966940080570422) (lf 122610110882003) (lf 122610110882003)) (node (lf 8855513644349823500462) (lf 6494001586253917896712) (lf 8855513644349823500462) (lf 8855513644349823500462))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1085498367919587504) (lf 8191147077034557440008) (lf 77978150488493595035746308)) (node (lf 12819112095) (lf 100064618266648) (lf 7453250308979743342630) (lf 12819112095)) (node (lf 4094074909) (lf 131948912115736) (lf 4094074909) (lf 4094074909)) (node (lf 53332287348821) (lf 8634031091878768312378) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 24740957888517) (lf 16040845503) (lf 7674566187574735667212) (lf 24740957888517)) (node (lf 819750800901554310) (lf 1008905281637974068) (lf 7969930299621600002122) (lf 819750800901554310)) (node (lf 47834058006599) (lf 9150539909450900865052) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332690034775) (lf 1080987063388209224) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 5570256915) (lf 3309863) (lf 7969849205141493235732) (lf 5570256915)) (node (lf 1062944631225090188) (lf 123154362794056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710733) (lf 9150666019036560490540) (lf 59928551710733) (lf 59928551710733)) (node (lf 15637979301) (lf 972858891627593748) (lf 15637979301) (lf 15637979301))) (node (node (lf 5972893717) (lf 3473755) (lf 8781370839695903424538) (lf 5972893717)) (node (lf 1499191) (lf 963856087935844376) (lf 1499191) (lf 1499191)) (node (lf 1080987069898670224) (lf 9150639001836842729524) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 129207851638955) (lf 7674512142180183867400) (lf 129207851638955) (lf 129207851638955)))) (node (node (node (lf 7158066364012550996100) (lf 679987) (lf 8560199052099731406856) (lf 7158066364012550996100)) (node (lf 87046200935750735069642768) (lf 128652189450264) (lf 8191237165519779430438) (lf 87046200935750735069642768)) (node (lf 12953575583) (lf 1053959967663112216) (lf 12953575583) (lf 12953575583)) (node (lf 66526963769417) (lf 8855355995265201438784) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7453340366678639755276) (lf 7527046286980775231620)) (node (lf 3288637449) (lf 100064886849590) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964805) (lf 7822239236948668891180) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101321375) (lf 8855419052257054507084) (lf 15101321375) (lf 15101321375))) (node (node (lf 46731190509573) (lf 3359035) (lf 6272586621870053474326) (lf 46731190509573)) (node (lf 16040468655) (lf 1117004866834595916) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132676) (lf 7822284277342989189172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805726957799) (lf 909818392448942118) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 120407060603027) (lf 3424615) (lf 8560262112390119358490) (lf 120407060603027)) (node (lf 1107986125593821334) (lf 1116987273641295896) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1744981) (lf 963870381587365942) (lf 1744981) (lf 1744981)) (node (lf 15906726061) (lf 8191029983444245594120) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 11074183301) (lf 7986798679) (lf 6493920523659648335884) (lf 11074183301)) (node (lf 1008911880453062800) (lf 1035913683047514123) (lf 7453277332776530870314) (lf 1008911880453062800)) (node (lf 106115624206496) (lf 774704902646890524) (lf 106115624206496) (lf 106115624206496)) (node (lf 52232909840411) (lf 8855419045659984740416) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1695883) (lf 3293455) (lf 8559964871516177481748) (lf 1695883)) (node (lf 90068884532267570048622602) (lf 1080963975187660854) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933703852041) (lf 8633941012189639344172) (lf 48933703852041) (lf 48933703852041)) (node (lf 123710025212113) (lf 9150566961834990714964) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 954862087049461892) (lf 3211591) (lf 7453223278585886048278) (lf 954862087049461892)) (node (lf 132503030833297) (lf 1008926172627337306) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449862223) (lf 7822338320538517733428) (lf 7449862223) (lf 7449862223)) (node (lf 9076870068535266164902) (lf 972891876573773904) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 33537319477269) (lf 3482023) (lf 7674755349754201849888) (lf 33537319477269)) (node (lf 434201) (lf 100060390408216) (lf 434201) (lf 434201)) (node (lf 990910679573217428) (lf 8855392018564662329398) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16175194347) (lf 8560009900915381501960) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 79174032212100) (lf 16712122600) (lf 7969669056758351577100) (lf 79174032212100)) (node (lf 3557138469) (lf 1035922479140667403) (lf 7969930285327948841008) (lf 3557138469)) (node (lf 14161633475) (lf 864776895194464284) (lf 14161633475) (lf 14161633475)) (node (lf 999920078253867162) (lf 1035944469373550664) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 5436088337) (lf 3293467) (lf 7010483405318030360596) (lf 5436088337)) (node (lf 33538124898317) (lf 105562176553024) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813212455107) (lf 9150503889449974857772) (lf 113813212455107) (lf 113813212455107)) (node (lf 1892579) (lf 9150621011627589025888) (lf 1892579) (lf 1892579))) (node (node (lf 963870385950048390) (lf 3211601) (lf 7969885235038023893014) (lf 963870385950048390)) (node (lf 12148170915) (lf 1117019160485757030) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 8265105214304626065460) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712081641) (lf 7305541231908302716936) (lf 16712081641) (lf 16712081641))) (node (node (lf 990879889489084556) (lf 3391869) (lf 7231916400593078714404) (lf 990879889489084556)) (node (lf 105015911276699) (lf 918839882200645656) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110881943) (lf 9150639002936354357302) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510992464) (lf 7674593206973476683784) (lf 13577312605488510992464) (lf 13577312605488510992464))))) (node (node (node (node (lf 1335429) (lf 958563) (lf 7305793433487435923464) (lf 1335429)) (node (lf 14966579355) (lf 105562444922904) (lf 7305703377987562766374) (lf 14966579355)) (node (lf 34638576148527) (lf 1035940071326973976) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287348809) (lf 954868679756546112) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 81000833945388945089052676) (lf 15973728446) (lf 7969732107153134878732) (lf 81000833945388945089052676)) (node (lf 8486322024707295297670) (lf 1053941275965161479) (lf 8781695132953935151192) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 810742495758942252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 52232909938767) (lf 1117019159478976584) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 14161191059) (lf 3260715) (lf 8191246162823429537812) (lf 14161191059)) (node (lf 3288719399) (lf 126453166161992) (lf 3288719399) (lf 3288719399)) (node (lf 12249124496039062568972) (lf 7822239241346715402292) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 127558517031076) (lf 972859991139221526) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 5972893705) (lf 3277151) (lf 7231871359099246788634) (lf 5972893705)) (node (lf 34638307581975) (lf 1080949679992307736) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107603027) (lf 8633913996089433210934) (lf 6107603027) (lf 6107603027)) (node (lf 1062978719843958954) (lf 8781316786604770230280) (lf 1062978719843958954) (lf 1062978719843958954)))) (node (node (node (lf 4630585349) (lf 2023603) (lf 8560226073697495678984) (lf 4630585349)) (node (lf 106113677910173) (lf 136348770959384) (lf 8560181054193896308774) (lf 106113677910173)) (node (lf 12819325087) (lf 1035951066443415576) (lf 12819325087) (lf 12819325087)) (node (lf 123709622509781) (lf 8265096213702441074752) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 385035) (lf 3227913) (lf 8781559983183671934988) (lf 385035)) (node (lf 7046733833) (lf 954863185889493046) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874311) (lf 9150404810258172526636) (lf 57729796874311) (lf 57729796874311)) (node (lf 14967038159) (lf 8634112166567665778764) (lf 14967038159) (lf 14967038159))) (node (node (lf 83418980840614172431630340) (lf 3506491) (lf 7969687076654419230742) (lf 83418980840614172431630340)) (node (lf 12819226791) (lf 1008922873824018516) (lf 12819226791) (lf 12819226791)) (node (lf 8707854107422429315212) (lf 8486367063997741006900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805324288167) (lf 1071947978631921702) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 6862900449933387776138) (lf 3441003) (lf 7453232291282698944544) (lf 6862900449933387776138)) (node (lf 450613) (lf 98960878764056) (lf 450613) (lf 450613)) (node (lf 12544308436063486509076) (lf 1080963973643829302) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1941709) (lf 6125012661583527231496) (lf 1941709) (lf 1941709)))) (node (node (node (lf 188423) (lf 16712130791) (lf 7453151215494289850380) (lf 188423)) (node (lf 2886000675) (lf 1116978478823964700) (lf 7674737340853250474026) (lf 2886000675)) (node (lf 12953452704) (lf 6862999529118679597084) (lf 12953452704) (lf 12953452704)) (node (lf 12765696388194831515674) (lf 9150593972437638709312) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 1433759) (lf 3227925) (lf 6493947549655459119124) (lf 1433759)) (node (lf 129205167038635) (lf 864793392365174842) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527523827993837576) (lf 954857684640268332) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 123710025113761) (lf 8855491114249139077204) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 47830836387863) (lf 3342663) (lf 7969741119849947774998) (lf 47830836387863)) (node (lf 1080961229026328720) (lf 1117012563415990362) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16040730831) (lf 8486421107193269551156) (lf 16040730831) (lf 16040730831)) (node (lf 62129454243913) (lf 1044953869060997208) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10478020865789331144716) (lf 3473779) (lf 8191291205416773091360) (lf 10478020865789331144716)) (node (lf 991297) (lf 981884780365135896) (lf 991297) (lf 991297)) (node (lf 1761367) (lf 9150548930943806783542) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 7231862342004387381256) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 9664798854) (lf 1007723) (lf 7010456379322219577356) (lf 9664798854)) (node (lf 99517413499013) (lf 1116987274916986924) (lf 7674737355146901635140) (lf 99517413499013)) (node (lf 46734412128323) (lf 918820090991411228) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101305051) (lf 981902372551442504) (lf 15101305051) (lf 15101305051))) (node (node (lf 14026940557) (lf 3473693) (lf 7674566191972782178324) (lf 14026940557)) (node (lf 90673421238059478307651620) (lf 1035933474257109003) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 120410416439491) (lf 8855392013067104190508) (lf 120410416439491) (lf 120410416439491)) (node (lf 15772475619) (lf 9150666050922397696102) (lf 15772475619) (lf 15772475619))) (node (node (lf 13745439023113) (lf 3391829) (lf 8191264178321450680342) (lf 13745439023113)) (node (lf 12282388627) (lf 1117021359509012586) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298454544) (lf 9150548929844295155764) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 58830516477995) (lf 8559919828922833928200) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214846491) (lf 3506557) (lf 7969786163542802956324) (lf 2214846491)) (node (lf 104466155454618) (lf 1008911876090232856) (lf 104466155454618) (lf 104466155454618)) (node (lf 122609976631495) (lf 918836583665827898) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577312604388730732592) (lf 8781397851398063046664) (lf 13577312604388730732592) (lf 13577312604388730732592)))))) (node (node (node (node (node (lf 548869) (lf 132507192074417) (lf 7969759126551875895304) (lf 548869)) (node (lf 4228112411) (lf 126452897726475) (lf 7674755351953225105444) (lf 4228112411)) (node (lf 4094124085) (lf 112155286896664) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571270) (lf 1035930175722291258) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 614411) (lf 892989) (lf 7969687071156861091852) (lf 614411)) (node (lf 1368103) (lf 864790093830291508) (lf 8560262135479863541828) (lf 1368103)) (node (lf 14295802051) (lf 1053928081825792028) (lf 14295802051) (lf 14295802051)) (node (lf 15101305037) (lf 1008926169741606984) (lf 15101305037) (lf 15101305037))) (node (node (lf 14027071633) (lf 3244321) (lf 7453232284685629177876) (lf 14027071633)) (node (lf 95119232770189) (lf 112155286896647) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478226456714) (lf 9150566939844758159404) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906709731) (lf 909801899371872264) (lf 15906709731) (lf 15906709731))) (node (node (lf 1677910025) (lf 3359063) (lf 7010483408616565243930) (lf 1677910025)) (node (lf 3557072917) (lf 810733698323546136) (lf 3557072917) (lf 3557072917)) (node (lf 123709085556881) (lf 9150566944242804670516) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407546245347) (lf 6124985639985762959368) (lf 131407546245347) (lf 131407546245347)))) (node (node (node (lf 1597575) (lf 974931) (lf 7453376393276635529224) (lf 1597575)) (node (lf 18144022470681) (lf 116557561364504) (lf 8781442903887011250214) (lf 18144022470681)) (node (lf 106115691405495) (lf 981901273039798296) (lf 106115691405495) (lf 106115691405495)) (node (lf 66526426882073) (lf 1080969471201968192) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 112711552868493) (lf 3227907) (lf 7231889365801174908940) (lf 112711552868493)) (node (lf 401447) (lf 1080962875944468532) (lf 401447) (lf 401447)) (node (lf 127008023109831) (lf 8264952087519248678956) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025195727) (lf 8265096220299510841420) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 14161240211) (lf 3457325) (lf 8560199058696801173524) (lf 14161240211)) (node (lf 7449468971) (lf 954875280517398604) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849541) (lf 8633895980591412068404) (lf 121509793849541) (lf 121509793849541)) (node (lf 57731273252903) (lf 747685507328426016) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 85231410240267290920763402) (lf 3440993) (lf 8781397861293667696666) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 864785690750451736) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916691) (lf 8043645207327418089526) (lf 14295916691) (lf 14295916691)) (node (lf 7315742765) (lf 6272568599774962565128) (lf 7315742765) (lf 7315742765)))) (node (node (node (lf 9463472261) (lf 991349) (lf 8781695088973470040072) (lf 9463472261)) (node (lf 123708011454621) (lf 864776899690758172) (lf 8781559997477323096102) (lf 123708011454621)) (node (lf 4362592305) (lf 1117019159478976536) (lf 4362592305) (lf 4362592305)) (node (lf 123159866687700) (lf 8265105220901695832128) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 1187979) (lf 3244301) (lf 6272568606372032331796) (lf 1187979)) (node (lf 1400875) (lf 1008906381418037302) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 864785691287486508) (lf 48933703852101) (lf 48933703852101)) (node (lf 53332689952801) (lf 9150666036628746534988) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 99516339626117) (lf 3309887) (lf 7305631311597431685142) (lf 99516339626117)) (node (lf 7583703085) (lf 1117009264881107028) (lf 7583703085) (lf 7583703085)) (node (lf 6376005711) (lf 954862082686779444) (lf 6376005711) (lf 6376005711)) (node (lf 135805726941351) (lf 972881981371777086) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1286173) (lf 3285391) (lf 7453340377673756033056) (lf 1286173)) (node (lf 8120705079) (lf 1008905279020367896) (lf 8120705079) (lf 8120705079)) (node (lf 121510330785941) (lf 8486421108292781178934) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856929839) (lf 6125039683181291503624) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 1368199) (lf 2023607) (lf 8781316788803793485836) (lf 1368199)) (node (lf 11476983971) (lf 864785695783780396) (lf 8560262121186212380714) (lf 11476983971)) (node (lf 13356277955) (lf 8633886960198017777692) (lf 13356277955) (lf 13356277955)) (node (lf 121510733439131) (lf 981896874993221704) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 1140957193) (lf 3293463) (lf 7674539170375017906196) (lf 1140957193)) (node (lf 8633913991695816810634) (lf 1008908580441292858) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 50032947060803) (lf 1116987273641525292) (lf 50032947060803) (lf 50032947060803)) (node (lf 1013431976714764496) (lf 9150621006130030886998) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 84023517546404981246148614) (lf 3195211) (lf 7453340372176197894166) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 1053965467436007520) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 8043735278220454035508) (lf 16040714439) (lf 16040714439)) (node (lf 66528037642313) (lf 5682227753418909384712) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 121506572230805) (lf 3424633) (lf 7305658340891777351716) (lf 121506572230805)) (node (lf 34638576050203) (lf 1116992771199516696) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151126) (lf 9150566945342316298294) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040943791) (lf 8560027915313891016712) (lf 16040943791) (lf 16040943791))))) (node (node (node (node (lf 286739) (lf 132507057660081) (lf 7453277314084833198088) (lf 286739)) (node (lf 6375858207) (lf 94567328481304) (lf 7969930278730879074340) (lf 6375858207)) (node (lf 4362575917) (lf 123151745351704) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061472918) (lf 8633995063081749282874) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1663115) (lf 16577847519) (lf 7231844329804901122060) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 954862086377865268) (lf 8560226107782356140102) (lf 88859811120685952352403462)) (node (lf 14295801989) (lf 8486457122796149047324) (lf 14295801989) (lf 14295801989)) (node (lf 14832738461) (lf 1117012562409111624) (lf 14832738461) (lf 14832738461))) (node (node (lf 1812111379) (lf 3211559) (lf 7674638249566820237332) (lf 1812111379)) (node (lf 130304007577741) (lf 117656804573256) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921925) (lf 9150620983040286703660) (lf 44535388921925) (lf 44535388921925)) (node (lf 15235326117) (lf 972854493581082636) (lf 15235326117) (lf 15235326117))) (node (node (lf 2214797333) (lf 3359067) (lf 7674566195271317061658) (lf 2214797333)) (node (lf 12148162708) (lf 85766739034136) (lf 12148162708) (lf 12148162708)) (node (lf 1008921229322190992) (lf 9150593965840568942644) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 131407411962059) (lf 7231790284410349322248) (lf 131407411962059) (lf 131407411962059)))) (node (node (node (lf 1335443) (lf 1007667) (lf 7674755336560062316552) (lf 1335443)) (node (lf 53330676293661) (lf 123154362794008) (lf 7453367402570055188518) (lf 53330676293661)) (node (lf 106115691372703) (lf 1080980466318344216) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526426865737) (lf 8043699256020504772672) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 7453277316283856453644) (lf 6346382602072256233604)) (node (lf 860199) (lf 837769595577647158) (lf 860199) (lf 860199)) (node (lf 1035945575865442438) (lf 7084369473998944649260) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15101321431) (lf 8855401037858544992332) (lf 15101321431) (lf 15101321431))) (node (node (lf 29139004497941) (lf 3178809) (lf 8781623037976501747732) (lf 29139004497941)) (node (lf 11879702699) (lf 1008918476045942860) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301325) (lf 8633913994989921583156) (lf 121510062301325) (lf 121510062301325)) (node (lf 108203214782563847118569510) (lf 1071944680499691552) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 102815008792731) (lf 3539297) (lf 8560181047596826542106) (lf 102815008792731)) (node (lf 855784546461073558) (lf 963864884028997656) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14698569923) (lf 9150449851752004452406) (lf 14698569923) (lf 14698569923)) (node (lf 16175177963) (lf 7453160220494521352200) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 10000375941) (lf 8121147495) (lf 6051198665889813790732) (lf 10000375941)) (node (lf 1008911880453079196) (lf 963856091493089308) (lf 8781587019075087368230) (lf 1008911880453079196)) (node (lf 4362477601) (lf 6641602571436743295004) (lf 4362477601) (lf 4362477601)) (node (lf 136354476007636) (lf 8265123235300205346880) (lf 136354476007636) (lf 136354476007636))) (node (node (lf 1695889) (lf 3211535) (lf 7674521155976508391444) (lf 1695889)) (node (lf 58827831877675) (lf 1053942377423388726) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166948361) (lf 8043645201829859950636) (lf 48933166948361) (lf 48933166948361)) (node (lf 1585320401457250336) (lf 8855401042256591503444) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 810733704834072708) (lf 3547567) (lf 8191075027137100775446) (lf 810733704834072708)) (node (lf 132504104607919) (lf 1008923973604081750) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449731147) (lf 1053941275965325364) (lf 7449731147) (lf 7449731147)) (node (lf 9076870068535266394278) (lf 1044943973456347206) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 15944730714125) (lf 3408241) (lf 7674737335355692335136) (lf 15944730714125)) (node (lf 532533) (lf 1116991671687872536) (lf 532533) (lf 532533)) (node (lf 119311307415701) (lf 8265096208204882935862) (lf 119311307415701) (lf 119311307415701)) (node (lf 13503521126143398363182) (lf 7453205256490795139080) (lf 13503521126143398363182) (lf 13503521126143398363182)))) (node (node (node (lf 4899086345) (lf 2039929) (lf 7231799293808627335180) (lf 4899086345)) (node (lf 15235113123) (lf 963864887586111532) (lf 7674737344151785357360) (lf 15235113123)) (node (lf 13624729795) (lf 8633895967397272535068) (lf 13624729795) (lf 13624729795)) (node (lf 122610245001371) (lf 963886874261880904) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 3288473609) (lf 3195163) (lf 6125039689778361270292) (lf 3288473609)) (node (lf 26941055131685) (lf 1080966174479351866) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 8486421102795223040044) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1013430876934635680) (lf 8855491117547673960538) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 118209782145171) (lf 3457357) (lf 7674728322658879438870) (lf 118209782145171)) (node (lf 3959840787) (lf 1080990363466727526) (lf 3959840787) (lf 3959840787)) (node (lf 53331750412365) (lf 8855392017465150701620) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175145191) (lf 6272523563778688778248) (lf 16175145191) (lf 16175145191))) (node (node (lf 121506572181645) (lf 3187075) (lf 8781397866791225835556) (lf 121506572181645)) (node (lf 94905178115550791936065562) (lf 1053944574500093976) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441748167) (lf 8634112154473037873206) (lf 119311441748167) (lf 119311441748167)) (node (lf 1974385) (lf 7231871349203642138632) (lf 1974385) (lf 1974385))))) (node (node (node (node (lf 1106053) (lf 1085498367919390896) (lf 8560081958509419560968) (lf 1106053)) (node (lf 14966595743) (lf 100064886702104) (lf 7674611237864660615206) (lf 14966595743)) (node (lf 4094009373) (lf 136347495497752) (lf 4094009373) (lf 4094009373)) (node (lf 48934106603593) (lf 9150539925943575281722) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 42333143932933) (lf 16510730462) (lf 7969714092754625363980) (lf 42333143932933)) (node (lf 1035923583015338118) (lf 1008905281906409524) (lf 8560262138778398425162) (lf 1035923583015338118)) (node (lf 56630687899719) (lf 6715425585324827770924) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690034767) (lf 1117015860944044104) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 10134659219) (lf 3162411) (lf 7674728321559367811092) (lf 10134659219)) (node (lf 1062946280693858444) (lf 123154631229512) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388872717) (lf 7084369478396991160372) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906414757) (lf 720658412006014998) (lf 15906414757) (lf 15906414757))) (node (node (lf 2214797321) (lf 3490139) (lf 6125057707475405668378) (lf 2214797321)) (node (lf 4228309031) (lf 981870486713761816) (lf 4228309031) (lf 4228309031)) (node (lf 1080987069898653840) (lf 9150666023434607001652) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1071986469458690250) (lf 7969660047360073564168) (lf 1071986469458690250) (lf 1071986469458690250)))) (node (node (node (lf 872488965) (lf 111830139851395718072385586) (lf 8781559980984648679432) (lf 872488965)) (node (lf 87046201075363972919820304) (lf 131950455947288) (lf 7453376409769309945894) (lf 87046201075363972919820304)) (node (lf 105015911309471) (lf 1117010363385823256) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287234073) (lf 9150503900445091135552) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 139275) (lf 3514795) (lf 7674728317161321299980) (lf 139275)) (node (lf 7046832165) (lf 918834388602028086) (lf 7046832165) (lf 7046832165)) (node (lf 57729259987013) (lf 8043600165833586163756) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070935) (lf 9150566957436944203852) (lf 14967070935) (lf 14967070935))) (node (node (lf 46732801187861) (lf 3391803) (lf 7305604289999667413014) (lf 46732801187861)) (node (lf 11745452199) (lf 1117004867103031372) (lf 11745452199) (lf 11745452199)) (node (lf 8117504253868195217548) (lf 7896071253637961613364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407277777095) (lf 936839989810561062) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 120409073885339) (lf 3457383) (lf 6125057710773940551712) (lf 120409073885339)) (node (lf 1107989974220062870) (lf 819754091852234776) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12544308436063486623812) (lf 981884780365283382) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1974509) (lf 8559964864919107715080) (lf 1974509) (lf 1974509)))) (node (node (node (lf 13221666949) (lf 7986798647) (lf 7010429357724455305228) (lf 13221666949)) (node (lf 1335331) (lf 1053928084040663068) (lf 7969786166841337839658) (lf 1335331)) (node (lf 12953567408) (lf 7527046286976412385308) (lf 12953567408) (lf 12953567408)) (node (lf 12765696389844703002698) (lf 9150566950839874437184) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 1302663) (lf 3326223) (lf 5903651739295679725588) (lf 1302663)) (node (lf 90068884532267569981440010) (lf 1080963975456096310) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874249) (lf 8855301941074556616748) (lf 57729796874249) (lf 57729796874249)) (node (lf 123710025212065) (lf 8634085149367948017748) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 7822230220957683957892) (lf 3227975) (lf 7231871356900223533078) (lf 7822230220957683957892)) (node (lf 132504104607889) (lf 1035947767908483083) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027448523) (lf 7896125296833490157620) (lf 14027448523) (lf 14027448523)) (node (lf 9076870067985174806694) (lf 972891876976427088) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 33537319477261) (lf 3506545) (lf 7969903254934091546656) (lf 33537319477261)) (node (lf 991285) (lf 918834384642424856) (lf 991285) (lf 991285)) (node (lf 972894631594852500) (lf 9150539923744552026166) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192090831) (lf 6125057697579801018376) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 79174032212100) (lf 16712122584) (lf 5903651734897633214476) (lf 79174032212100)) (node (lf 99517413499043) (lf 1053936880133685292) (lf 8560262124484747264048) (lf 99517413499043)) (node (lf 15235375299) (lf 7527136358968959959068) (lf 15235375299) (lf 15235375299)) (node (lf 999920078253801626) (lf 1053958868151468104) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 9731940489) (lf 3326235) (lf 7231844334202947633172) (lf 9731940489)) (node (lf 59926403964941) (lf 954868683447631936) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410416455883) (lf 8043735273822407524396) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925347) (lf 8855491120846208843872) (lf 1925347) (lf 1925347))) (node (node (lf 963870386419851398) (lf 3244369) (lf 8560181045397803286550) (lf 963870386419851398)) (node (lf 12148170899) (lf 1117019159478976523) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 8486466143189543338036) (lf 62128917192777) (lf 62128917192777)) (node (lf 136355549880550) (lf 7453115184498247565320) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 990878240020267148) (lf 3416479) (lf 7305703376888051138596) (lf 990878240020267148)) (node (lf 105015911211163) (lf 954868679756480536) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804250415303) (lf 9150666024534118629430) (lf 135804250415303) (lf 135804250415303)) (node (lf 13577312605488510992432) (lf 7969741112153366380552) (lf 13577312605488510992432) (lf 13577312605488510992432))))) (node (node (node (node (lf 1597573) (lf 958547) (lf 7453367386077380771848) (lf 1597573)) (node (lf 12819095703) (lf 9060286488) (lf 7453277330577507614758) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 1053954470104891416) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769431) (lf 963875879145504832) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 81000834017446539126980612) (lf 135255903944894) (lf 7231871351402665394188) (lf 81000834017446539126980612)) (node (lf 3288653861) (lf 1053941277911760948) (lf 3288653861) (lf 3288653861)) (node (lf 98531217821735768226848774) (lf 7527082324569524437036) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 105784551419033653416149022) (lf 1080992560946430024) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 10403111059) (lf 3309867) (lf 8560181044298291658772) (lf 10403111059)) (node (lf 4228259887) (lf 128652189450312) (lf 4228259887) (lf 4228259887)) (node (lf 12249124497688531337228) (lf 7896026217641687826484) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 129757540286628) (lf 765696606900404250) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 84628054144109948558278664) (lf 3318163) (lf 7453232287984164061210) (lf 84628054144109948558278664)) (node (lf 93696104730988573316399126) (lf 1116978477548142616) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107619411) (lf 864791188845625398) (lf 6107619411) (lf 6107619411)) (node (lf 1071985919098699946) (lf 5682272789415183171592) (lf 1071985919098699946) (lf 1071985919098699946)))) (node (node (node (lf 1409392645) (lf 1859795) (lf 8781587002582412951560) (lf 1409392645)) (node (lf 123705863954589) (lf 774704907143184412) (lf 7674755353052736733222) (lf 123705863954589)) (node (lf 12819292335) (lf 1053965465221333016) (lf 12819292335) (lf 12819292335)) (node (lf 136903762043093) (lf 8634031095177303195712) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 385031) (lf 3260681) (lf 8560262104693537964044) (lf 385031)) (node (lf 401417) (lf 963870384875814966) (lf 401417) (lf 401417)) (node (lf 44535120453641) (lf 7084387488397454164012) (lf 44535120453641) (lf 44535120453641)) (node (lf 14967038111) (lf 8855473095452583051340) (lf 14967038111) (lf 14967038111))) (node (node (lf 83418980840616371656237060) (lf 3522875) (lf 8191048005539336503318) (lf 83418980840616371656237060)) (node (lf 16040452263) (lf 1008922874092453972) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898083468) (lf 8633941016587685855284) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108608413863) (lf 909820591069544490) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 8043492070650799079562) (lf 3457387) (lf 8560036935707285307424) (lf 8043492070650799079562)) (node (lf 3691421721) (lf 918833285130780696) (lf 3691421721) (lf 3691421721)) (node (lf 121510599237843) (lf 1116992771199664182) (lf 121510599237843) (lf 121510599237843)) (node (lf 1941677) (lf 7453178234893030866952) (lf 1941677) (lf 1941677)))) (node (node (node (lf 319495) (lf 16712130775) (lf 7674512144379207122956) (lf 319495)) (node (lf 11208532131) (lf 810742500255236140) (lf 7969885246033140170794) (lf 11208532131)) (node (lf 1597507) (lf 7084360458003596869660) (lf 1597507) (lf 1597507)) (node (lf 104576584825607806998102042) (lf 8855491103254022799424) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1695903) (lf 3162391) (lf 7010456383720266088468) (lf 1695903)) (node (lf 129204361715875) (lf 102263910105146) (lf 129204361715875) (lf 129204361715875)) (node (lf 99135754527527676485877768) (lf 981879282807144492) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 123709890961617) (lf 9150639019429028773972) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 47832447000599) (lf 3408201) (lf 7453250300183650320406) (lf 47832447000599)) (node (lf 8855301943827497320592) (lf 1117012563684425818) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13893198023) (lf 8633995059783214399540) (lf 13893198023) (lf 13893198023)) (node (lf 7584161895) (lf 1071975466825269336) (lf 7584161895) (lf 7584161895))) (node (node (lf 10478020867438799912972) (lf 3506547) (lf 8560262115688654241824) (lf 10478020867438799912972)) (node (lf 8120705049) (lf 1008906378532012056) (lf 8120705049) (lf 8120705049)) (node (lf 48934106488855) (lf 8265123229802647207990) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194319) (lf 7305649318299359805448) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1138699) (lf 1007707) (lf 7231817308207136849932) (lf 1138699)) (node (lf 12148121765) (lf 819754097288069172) (lf 7969885260326791331908) (lf 12148121765)) (node (lf 46734412161093) (lf 954848888547246108) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853205) (lf 1008923970718318664) (lf 14832853205) (lf 14832853205))) (node (node (lf 10805715081) (lf 3490077) (lf 7969714097152671875092) (lf 10805715081)) (node (lf 90673421238059478307651596) (lf 1053947875249963072) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129207314800843) (lf 9150539918246993887276) (lf 129207314800843) (lf 129207314800843)) (node (lf 15504007363) (lf 9150666053121420951658) (lf 15504007363) (lf 15504007363))) (node (node (lf 1677910037) (lf 3424597) (lf 7969930271034297679894) (lf 1677910037)) (node (lf 12550824099) (lf 1117021359777448042) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573325) (lf 8265123228703135580212) (lf 123709085573325) (lf 123709085573325)) (node (lf 109412288176133265261609034) (lf 5534689829625983565832) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 2214846487) (lf 3539325) (lf 7453340379872779288612) (lf 2214846487)) (node (lf 104466155389082) (lf 1035933474257109016) (lf 104466155389082) (lf 104466155389082)) (node (lf 122609976631447) (lf 954865381221662778) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192107241) (lf 6494019600652427411464) (lf 132507192107241) (lf 132507192107241)))))))
set_option maxRecDepth 524288 in
private def p38850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23444f088e312a6058aa0cc6db0c19254e1ca8294890312044a95417810a4ec2a0ad389117122ce02d808711664ffaa09d38b12a950460e3824aa79b019c9e653fb88ca4feaa07c109281550364aa896793e2259aa05c08d065e038a283c08f0a0d5026082824ca72b06945054957818a4e540b248cd818a233446889ef13c222e44ab8073000e126a285c08f0a15501e033833101c5500e1038083280550162228422a80704441ce93b092a30b5c00781a6890327bc4a88480813f00dc04f53ff8a86016c23293fea803016c9ffc4bf0939235e46b80c4a7fb016c0c08164a7f71dec27953f9889210829fbc8cd01894fc69f880c493b727dc4ed8836a7eb20441b053f3888a0d829f8c8d3128b271c4a253ef86164fb6408835ca7d711149f4c2ed06b14f9e0888205010a0f9c1ce81a727b24f969cb88f0a70f0054062938711454f8e4cf891ea7c3019411085f502e525764a4895c919f233c06253dd80b6039c9ee53df81960d629eec09b00e64f6e45e88c6a7b304440b142d187ce0b429ebc59f0d2a19629bbc06726ed24de4fb8936a7ab271c48e53d38ee221d29e8c91f133e232a9e7c0fb06160d629e6c73f095d4ebe04480fb06164eba4a5c9e712954f2e6488bcb1ada04c46334c91a79604bc0998c90a79730b409b8b9aa793089422c53c786620a529e2c88913ca27dc4fa48b7916e260a9bbc33126ed26464fb8990a7874e5c48d49e793d2279a46ac8d5018925f64fb897ca783091c22d53bfa6f6117207bc04701ee4b7a9bdc0f926f527ce4f98888a77b157407153bb809201ea9d3c0f7274d4ee61698919818a4e1c48c491793de245a9dbc04b00f54ed612e8729051d24464f08910917b278445e53b3830208ca9d8c05d018a4e540b54935940224d2462c9f111894af641b8889257a27624fcc9f911114ebe02880aea75b27c448c53ab848e11729d4c1fd0396031404e88cd13de230a9d3c089008e02ba459c95d018a22cc46b53a591a203129d1c9e112ad4e8623285e109414e7e02492eaa73b012c968539b80964b7a9ccc38f050901d60248074a7274e4c062539793c2238a9cac8e313c223429c9c8d32616058a9bdc08903d24dea46fc9ef11bd228602e88a0a723271c479538f888a08ca9c6c20502c54e2e4f888eea71327bc4a9538793e2233a9c2c90304694df62a088a984662296062937d1205070604581c09143044406288cd119e234445088a51152240c47788e3046a06a434a81649227045c0b848e591ca271c489538391be27bc45c5381846604e4981c90511b727c446d42e7811a0b9a03bc04700ed24560479302915f22bc48a49bb93ee26ea9bfc915018a22bc46a42e786720b9a9bec9ef11994dee02780aea6f3019c19e937784be0a529bac067067a097c14b49d38fee22d645a89d2a6e7007c0198284a6e30134968536f8ad614d20e2c08b03894db63ed8898a64f18d42bb8767264d4dae34585d2a6d318fc43b426b84d209ac42253318d1e4cc245bc8b713d94d9e11586cca6cb213c3b08870a6c706940ec53618f4222329afc855092e17929aec371071d4d6e4308876a6b3098c01a53578d9a21242cd89a712fe16e2496ca0112594d561b9838ea6a71b2c9a8c97d13ee26929a7c68111194d362c4881691f723ec4bfc9e912fd4d2e42d8898a69301c43128fb2a68f1dcc9a2c85d10e94d0e4cb89ad12794d064bd898f9402263a99fc2470ddd4cf62f2933b92f6261e5008986a6730ff41ff837f05c924ae4f4892aa66f0d5c1a780e2a66b1a3c052824503e94cce137833b05c94cc612180a503e94cbe42c862102be179a996c33905c54cae19b82e4a6531a2c3de84890a694c9e43886cb0b2f279c4f489a68b1b16340678596a64b1c64991c88b0ba54c8642486170b3616da98fc01b0062124298ec3fd08020234130833905c94c6e21683fc80f7018c03d53198d0e093c126821508ad183e237860ea62f023c2af846f0a154c5698a9039097a40aa98ad30f207a130481453138aca088430286c0928327bc4a05311819e037c126530f89a612ec816530d92b24c2e4e388e48e6312ac398873b10894c261b9838ca60f2194978426581aa036c01a426384c60994422530580d2157c25453038ac2142a980c063020e01da97fc0ff25fb084c12552fb9026206c19a92f98ad2038a97bc11d0b654bd6343853aa5e720e441f860aa5e3085c36052ef90ba21e2976c0ff04260932975c0ff25bd266e4f7899aa5d3045c0a842558d0e14fa127c2550196093a973c7c111194b9642d8876a5c7156c2ca52e180c6040403c52df80c601e2307c08f0abe140a304c60f1076182296ec6e311194b6e36a888ca5b3085c12692d78dae2232967c08f08d24b3a96ac55925a701a423384aaa5a3018c0818076a59f14842ab8502a59b156425452cb8b5616b4421838d25930a0c13d8034a58f1f04962c68f11194b0e43f84e90f4a4b0632b92bf9112263c95eca0113e54aee19d82e6a57321fc3d284e90f054ade3e092b58d0e2232959c87f09d21972958c11d024e07ca957c127037d33f6720840f19f94ab62d285a700694aae3d583490ff94aa6133833705394a9e43f86950b3e195a952c7a90a31391e723861f0c46388a723ce1f0c6a391a951ce4d1cba18747144871908e21c2950c5730aee3aea94fc49709b5) (ReplayFast.packedGroup 6 0x510e0fe9442870f00fc1798386a94f50848f454a58bba05caa16c0b306be07b4a15c7b9111949560809452a3f304e41858385050942bea16921f215e50aa8d5c11702f144364a487d0a15f50b48fc91c324aa443407280e928a642ba886d21f23560c8c07b90af221a01eaa51c235013a52864628904a3f350b490f80ff05424e6c8fc510d8092012c88691f9293f073ca1f549d80364b7aa4dd48b07d152669ce91f0a86f0e14a1b52f986824be2a4bc565292d0e1e1c3809b0272237446354978c0a12baa4ac5650951524e9cb949187364e32a1fc2f3287d520ea418138a7a300dc07393d0a91f145c04e52f58f7a4bd2455d30b11554c6607c9318a91b03f40f7852f0161522e49a89f2a913119c2f984a8a90f119c24854858f7a14d2a41c8df11b152062f0816aa7cb1a6434b816527ca06a2a3fc547206e22548195477a8ee110aa16c2a7285951f69ce909aa8c3094ca30824a91e7069c47982d6a8f7159c96954798d122232a3bc341112d51d63618252a8e7118424e5471a73a46e23e6c7cd206d14c629880b2a8df219444b546d808e51ae07292dea8d3087c489545f9eee512ca2f8f92a8cf00fc0e7809aa8cb0854a31c25328c31a240fb545f807e026aa16d42d056651769db91e8a8b704440fe88c7118623249cb88ed1212058c0d38233072a0f942228442a8b3263c34b8656a837135ca0d543f8082096c9e8c09b27a20b4aa12c107049911b6236846b1089506e38a9244a80721943578896a803073c1db53fd93ea26ac36553fb820e163a9fbc71311194f764b889f4a76b16749d4c47f0b6d4e860c0938ca6331654a1f8590a62b0b5c9d68942876f043c4a843af875e20f41db530f923a251420f48d180ce234234ec20f0d39228610488a0923f0c9448f52a581d24ea2398c0690e614a8e02492de9167152c4594951864a2542168c08505a1280604393fa93ff0ca4a0149fd80c24ed24fdc54d274127de04093dc93e31d6498a49ef8d1e4c624f4ce47254527860ff942480f301a403c49df80d2506a4eac1ff27f9272e2a29400813f020404f49c989aa4c3a039c05b00e51e0e43e87828f0b21f43c2478190fa1e023bfc87d0efd197e43f865e8cb721fc32d465790fe195a0d3c083034d028604080a085a7021416941a9810606a20d6c08303591276030849c8137020404d44f1810e13c224dc0610935128603084a0893f018424f41ab810606aa147c05f051d05ae02e816a82cb01740b2416780ba059a0b4c05d02d1058e02e816289df021c277409d810202724e3c57525490e2642583888b7b21242de45bb909216ea2dcc8490b710b5e04282d689e7021c27943e991020fa232ec87f0cb9196643f865887e322041f843ef91020fba1f6c88107d90fae44083ea8b6f21242db42d5810a0b5203ac06500e926d64f489b4931727a44c5496193d22582475c9e911d526b64fb89de92d727dc4b548a793c2229a498c9e1126123764f088dc929f27bc9fb494d929e253249fc94f127d24a64a789289203253c48049ab935a26aa4cbc9ad132d260e4d6898292e326b44b84965935a259247fc9ad11fd26fe4ea89be936f27544db496f93aa25ba4b1c9d512c522c650088b0937328044dc49b1940226c24a4c949139526864a489a092f325244bc499f933e2722499c99f126526764e3899c9213271c48448a393e2228a444c9ff111127d64fe888893bf27d444449dd93f6222241bc9df106d27664ee88369163276441b401591620052456c8ad002922ae4558014914f229c00a48a391460052a2bc3e7040e0c9420f545586721f5421682eaa71b044402e938ca8a7011c96f53cd8ab24f329e3c067278d4f5e43f93d6a6d3217c9b45333811a4cca995c08d26554cb6046932ca8a3016496f52cd80d24b32281c08f0a0502d604480b481670224059429580ce0a52282c08f0a0914260478508853b019c14e429980ce0a6214bc067052d0a6e033829a85d7023417542e3811a0b8a172c08d05c90ba604682e8895701a4255417180ca05c20bbc06502ed05e6032817880fb018c03e40b1811202c2057c089015d05d6032817482e701940b952af81164aba0dfc08b037d06f604581bc8387022c0e144ad80d212b2257c069095d12a603484a8a60b11bc982544f809a4baa954c067255151363de888c80ef03e40328076a8973e4c0e78f76a893084c489c0651225511e3818034a88b1ecc446492793aa249aa21c8ef0465510637b879ca87f14c496e543d80ca084c0b8542fa85e072c0e4905ca85f424c0e790fa923f02141f382d7123e267c46589510006026a4a8c085040e0f9ca1781a691df02144848905138e27c448e88ef12a150ee02592eaa8731f0429a543785da0a129ecc20700be0e749ec5431804600c425553f1810650c234ec69d02d6239c4a384248d3b1a749f88424a86b085c36d824ca8671b6c12744b180d212c2a18c1ad285f23cc16b53d58faa2272479d3d511e550b615f8ff2928f267c4a3542b854e0ab48075429872e0e648ac4969929225a2a13c8c311db27bc4765425821a05ec0b15423811608744a9542180964b82a0fc21301c54aee4088101066211641b0491992320b5a469c08d2575031646980c4a7cf017c9f3541d8202009400e8078a83704242ac80e292a70424471c55b01c5234602d80c500b6)) (q (ReplayFast.packedGroup 6 0x974042805f215e04e445d82d5217a406c7bb8fcf07ce4f9c04488ef05ae3ebc11a891d275a01943619391119e06ac2a086510d2e40cc110931301c6409c19a8553206d42f6a2990b5286e424a45dc139013e0c8c12e88bb20363ddc1f3895127ce0b5c0878faf123a3e4c109894503d252ea45dc139013e0974a2990b512a24f9c087907100ea417209cc09f0646097409c82d51176406c7e783e705ae24744a293f89e670e5c20f41398272027c191825d010a017c799901b1eee0f9c103808905ae246c9d69397119e4f642a08faf1e6b0194a0f4f33813e0c8c12e808500be018c07b90b507ce081c16b891b275a4e5c46793d90a8241c410980e307fe286248bd49122cd04e60e3809f215e04e445d8f77275e15b245dd453070f4a8ca1742d5840e07f48e34251838e4e9c0578fcf009e07247c94139a15e0c8c12e805f117604e4857833501ba094436e889c827342bc19a808502720e1ca29901b05aa40da09cd0af24f240bc85c813907ce4bfc18783af28520ffca5a48bb86460974222834d117642d4476c3e7040e0e5c46cd30f05ad22ee9d793a70adb0a847f04387810a42d485e82d587ce081c2a48918827340bc9d390b8813f42bc799919f1e6a48541c38ff323f2428401b80e7013e0ccc09c88d9237a07f42b682d5064e491c45d80cf021248fc48b807313ee22e445f82f505ee0b2c4768909034e06ac11a81150d8e4b0248bc4d7099612fc922922f246e119c39b84aa91770c9c92381fd01ce00dc79a8f33122e22e445d88bf11da2314484809b046a0bb417a82f705960d7c0d381ab13e6202408a898f247e1b1c32b42d5a15e467c90a83871fe647e4850809f11b246f40fe813901ce00dc02d8083287e47a49838109247e0b5403988b9117622fc4a788c5121202742b78234a60f4854857919f070e3fcc8fc90a1013e04e407388d9237a07f401b805b01064c1c45c88bb117e253c46289090a82027411a850d0d8615bc2c7923ea60f15b40fe81390666039c01b805b0106245c923835905da4f4404d800f11862324476894f121206a42aa8553046a194492192370d86088c989945b22b115b60fe81390666039c01b805b010611141198907120a242416282b9117a231492291e900e6026c04e82ed0ada03141939247100e0d7416a8109247d15b628685410ada48fc08488110b212366857919f242a0e1c7f991f92142027c09c833301ce00dc0828453042a23640618327248e245c45d88c1118a25e404d82ed05e60d7c8f487ef101248fc16a94750af923668579215070e47e485088d9013d383e407888c92870d64186888c922f01cc1b088071012491426b923e91b3467c7f98453020a04e419980e7006e245c09c80e7287e47a410a8453020a0ccc01b88d904a5245e45d88c527d2026a46cc10500e60d6418692dd111a48fc37084d5248104e60e381cb237a0414a46409f870e3fcc8fc90a101ce00dc90a919f215e48a419283e7040e027ca1f94b311de47a446188b90136027403982ed0a1a0b5491f8139021246f4a218235088a1b0c1ac80e10b1d04e61c38ff3242a48a419291f92142039c04f943f23d200dc8cf94b3117201cc461809d01360bb409c910705aa48fc286820700b6020c857810511b203842a08359018a2514a5648d9820a163c2c8880f25b90b56265941b245d04e6a5988d9021e500409c813b04ae0e1423f828500b248ba04fd19f2452081c90a83e7064a0e1c7f991f92142039c01b805b010642bc0e381cb039e46f48838105122e01cc15c91e9260e250c1ac82ed061a0b549d693e3119e232c2a0809f0a1a15b491f92dd0b1d250e8cf90a1039e441c85781cb237a041490a922907ce0c94a5683ff12860b149d6924505aa0bb404c835d0f6e1c5440888070f3614e47075307820a48a402d80dd260e52eea56824aa60f48a410383e7064a020c4a1894527164eb406282d7260e003c32881ac922f072c8de8105039e441c914820707ce0c94073805b010622e447689171282253c16b82d5001e0bb40d68651260e0d64a56c44528ae0e54a249428a60f150419a92470a92155491f92430dba4c1c44c51f9870e3fcc85780fb23f20ccc15c91e9275e0144a5651f9a33e48548fc91bd245252ec1c38ff301da50da8fcd4bb215e03ec1c38ff3242a467ca5e81e903da441c01c91f924520ccc22993f3a7e60d628fcc10f23f152ee85783871fe6071ca5d54bd870e3fcc85794bba75e0ae48f454b98446110aa5bc68b111952ce1f3832511da245ca53800f05ad50b6229833301f64ebc028830b285947e64a894a704ae096c47891e911ba01448fc54a787ce081c0d3548d88a60854125545da20e4dec027948d27e70c3c4464387a15e485408094b32142467c1c391bd03fa072c074943724520ccc9f994a6918f231c46488dd121204e41e78232a7e703a402082f3057650fc04d9245064e23249238909100e4fcc1195437864a0f9c2249442870f42840809215273e441c08781cf286e48a4199845306c2517415d8387248a03ac408923ea86f073c01f810f064a0f9c1039401034e095c12d88f111ea47a446e93e3009604e4a1b82d4a96b1e6c6ce442b8856038aa59d255215d52c6199822312a552be023833302024ebca56c30b06ba02cca55c7b925894be611192f8a95305440ac811b0719) (q (ReplayFast.packedGroup 6 0x1d6857809f022a039403a8251200603b407880e72382498485482a303da47c2128c09f022a01d407b90a901d64984150949883db4ebc02881ed05ed08b6236849080eb242403a40a18ab212aa03ac115013e01d47df80f7210603ac8d882a1273a466203ac115013e42bc03a8333014208b423e82508a63055434681f488fb0124a35422d81420ccc072869704590bde446830f0a610286199856d014209467bb80eb01d240bc7e78453055e47e481a40a1814202dc12880e9054251f2128c2a128e102de05b80e901ea42e205bd09301d64752050c0e508a60854050946325fd0286229833304ba02dc05d80e500be0d6417682d312364f8c46e93971196094408788bb01d6073c01f82f70276229c050917908fa4dc48b648bba92241c22b6c33301ca51b4116c8c31f9e03d4817807785420abc7f093ef206901d608a809f122e01dc116856d1e1201d47bb80e91f9d15b61168917013e097408a80bb0d2e406c7e783e705ae471c48e407584ba02ec07283e727ce0b5c48e894500ea4524a14844928ad08b648b809f04ba045405d939f20364a941f38397022e084ca2482d702e621b41d8891d06e20de44a28bb9079e515a03bc9170256027c12e8115017603948578077222615b484990b5045a23b22b6d0af013e045448b81c7275e15b434bc0e5009e4b7a03bc1c711761a5c7bb80772549471e4a28449072e515a784d0b501d2471a48bc09f04ba42bc08a80e50176245c1db942124f2043c4a882a123fd0ede80d83b71f25245e0e38917285e4ebc93c81c91e1149e61509102922f071c12e88bb122e01dc7bb90b500f60a8402588c680ef4ebc03b856c922f0974952927904ba4ebc9d382ed05a6246c9cb891727b215ba93cd0b524f241c2952c25d20363ebc93cc3e727b24f0c16b52478fbe225a08ac909022948362b384aaa4170dc41c652098d1e513208ad0af022a400c04f82a1284247c28fcc10927e945f62a3894ea2ab00a40b8509b90ca1abc44d491f806e132c28b807327b6027208ac11512130ab404f48c7a136500488148a1844205c23e6c7b30f3908d63d992c4822b027c8578115046a0bd21c3c7e5112d0b5600c807a846b0ccc191825d010a017c11a810101f604140848f771f9e40bc0e581fd070e0abc81a82d5119e23549d6899f05a60bb41ad87ef100e1f321c3c101021240bc0828fcf0646021402f84450466240c4a782d58a9251fa11ac33306460974042805f046a0e1c7d78065043e22847e781fd05420abc7f09035118e3ddc0e582d5046611141ac836105da201c40882d3206e40bc9d68549119d0b56042890512064eb416a894e918f02249e793af01c611140e3937c914308d412e8323070e3ebc10f833308a622844618f77287e3f841ac82ed061a0b4c44693e31196517c0f5824a918750b42b648a188a6087ca08438786660c8c12e808500be0814a4882af11c24c2c81a93ad018a0b5616982ed06ba201c40890370a9240ba11ac333064608d416a8387114250fc03a88c303fa50848dc48c3864650fca108323010a017c8dc9103055e043c01f920b118e026c176835d06b2201c4088445241a481c1198549114922860488908870f0b54191808500be247c1c3943f1186088c450914922aa45f4a28939d22da45e402185170a8e4a92450d42102220c8c04291b92412524445093e51e0f237c9c248c385aa0e1c03188c3123e0ccc191825d010a017c0718541129e233c48193ad05a60bb47838359271e45228b3c6f70e310e1e048838685ab0244229821505aa4bfc1298689273e07da461c01925bd0b562298333064609749cf835905da0b4c48d93e3272e232ca338251a922433211ac8c3046a0b541284f338faa1e6a484c075285d0b5610f806306660c8c12e808500be022407185411e6607f416a88d5018a071c9f1890904664fac1694235846a09461509421213508d648f8251046a52bc2b742359e660224031833306460214783822322ce228408893e5046a524c4835167854252bc9044f33a95e3c2615091b89e0f0c8c042805f01c61504a4993a484a30c8c12e81c704a24ebc17682d312364e5ca48856e923f07f410291489187230ca10807711df0a8484d48c3a91a071c17b9071285a15be150915485ef0854229833306460974102811111e60f942218395271a23841ac93ad05da0b4a16ac063010a02249d380e305da15049dc4115813e0c8c12e808500be42bc08a810101f604140848fbf20363f3c7bb82d5205e0f9c0e588ef11e60b5ca59823500064eb446188cf0ade027208ac09f215e045417acfbf284204e61509198822b027c191825d010a017c85781391e660b5488991671e0e3c2480d8fcf07ce254448f88ef05ae045417a82f7046a24749d69391119e27cca2c81aaa2cf0c8ca1f9167284247fa8b3c323287e5084a1b91b8a2270244191825d039650bc7e791c707ce0b5c48d939727b201d48a44f338646097445d8f3320360f9c103940127ce0b5c7c98faf123a51244a2839508493cce191943f1e664e6c8ff50bd866a201c1ae4f3384ba5004a10939f220522ee048832304ba071c0e786972036512c1f382d7123624749cb894527b252b497e8fae8d2f1a5c9cf91128d2f0c8c12e83e7040e0b5c48d891d272e25149ec869725fe11147994697a73e433209cc09f0646) (ReplayFast.packedGroup 6 0x1ef481b50af885a226c44c83fb067615a43f650a193ce26f281bcb31206715d428d50278686089422d501b90b62ddc43383c71591400e44983fc9f9f020c0408411045e076a7dfc9e712fe21c42db875908f61c627d7d3c903b53c2642d8b7710ce0f2c564465f8106021c042889711321a4c35486af083210c42168b5716a22b24574859f06d60fc49a1865e93b3167432e499d811203e4071495180360a124a1c68f2662038c04481f4923b1a0433c491b8e5a26dc4ec491980a602c248bc3e708492426283850b08d20952479c8c512a923be10b810711c523b602e85e113f64c340b548d98dfa1e5a465c31f089623544a3841e918f1a240fc48c3807a12e424e88bba82a01ca401c80324e2133c93448038972130c9364787866a20242ae87ec8adf086408f81bc88fb1f0429e43b78cda4aba17ac6c104b7219444c4251820207b602692de822b1be401a40b7823208440f081bc813f0e6c8bc40778f625102036c1bd0382049c3394047a15e011c036921480eb0d74070859080db017c156900280bf040403e404780ea017c036805f01ca011c03b8fbf231a03a4a29908280ef011c02f80e5013e01d485780b7022a07b47e788cb01d20ccc03b8f7683db11f402f4115876e039403e40b7808e017c03a90af016e04547e780f5205d02de05b80e528a60eda023c04703da4e7c7df41ed808e017c072809f00ea42bc128833308a6085412581eb03da2234407836083db017c07290af00ea027c0238251042a114c12581e9273e3ddc075902e808f027c85782f500be039404f8075215e011c12d81ed042615bc229824b04a61a240fb80f711b23e4a2b7c25b1196508407b8787117649e212dc6e504b6114c10a825284b701f4465404780be039404f90af008e096c10980eb0ade0ccc229824b04a61a2440193f31eed200e10980e508a6092c129868901ee07da2b7c05f215e01d404f825b01d6232ca1088ef00ea027c07b88ca808f017c03a804701ea060c8bc404780be0394023856f25463f3a2b7c047118e017c05c80e5013e0c8c12e8075215e09441998453042a092c12981c703d207ac36d88c3022223cc1f2844310ce225c446880306c1011e4638075008e45240bf90fa808f017c05c80e5013e0c8c12e8075215e096c075856f0666114c4768215008d23b67d780f720e1011e12986db0496071c08888f307ca110c43383b5112e210c420837b06fa05fc7c9905d00c6513c044804701c600d42b384788adf232ca10856f01ee05fc82e48c780be027c03a90af03da231c8a4818b23ad231e072825108a6085412581e91186062c94a80eb2175230e8bc80eb20e109469cf88ca83db07b4891817f22f507b60ca818b219904e6382944680bf027c156809f0646097402f808500ea42bc09c82511f7e3f3c0fe83b703da0424465819b03060ccc8188faf022e087c9f0817102e640cc1ca85f9204e154446788d5275a22bc16989fd05da40dc404835c8d3b1a3444641ed83fa0c8c12e805f010a40bc0f6901b0336060c8188faf022e087c9f08173206617742a386c7119e253c06293ad1206267416b869f07b6069411b41ed83fa097402f81ed0a8e151481990270d3a3ebc08b82210c0a05ca34ec25d06460f9c16b891d128a04441ce89510452515a1dbcfcf031e3e4a128d0af0202027c03a92a304a246340c790e484a35084080832328a650bc128943f2206063c8dc4251a0ba063c8494139813e0c8c12e8075215e041409c8251273e3efc46183b70496094c0e381e91eee4b74a1f880f1fc20c34465833306bd0ede191825d00be02140fd82150426085c80d8faf20660f9c088839d0d3a4fc2128c10504ba09447df8f93118e071c1db8453042a094c37288d9832a40c2463c105291a232a128c323284209448729199118e071ca1f9083008e4c02463c17f032a44e48d986e525d90946a108105118e0944229821504a61b8ca2981f69177065493d425181ee22ea09cd0af020a027c191825d00be01d409c939f1f7e40bc12888c30496071c0f481eb1eee50fc7f088cb0666250a465c32304ba406c1f38207072e0f6c46c48c388a6406c1f3931529591a5e35786e6827342bc082809f04ba017c03a825b02723efc7c98251032a40c434b81c7076e114c46194628d2f09440829435049640cc22982090a8e07b480d4139a15e027ca108139215e508404f8105118e1a5c45d845328c91a5e34b90ae918f50840828697291a22ee19192790f0e42d4a4f91fe8f0f097415088c68d2f0414a29425183f6085410b901b04a240ca12dd02f28420a84903409f80ea027c7f9825b032e46f22b6c47308e2211212dc09f1fe601d4857825b01e2039c91f90a10326517212dd0af020a027c7f980750326441c0ce81872482456408b821302e617e491b825b097e12e4262923f245e49143728811049a16340f582f78a5a223212dc075013e3fcc0ce9241030e45648578193220e045c9f09243042605cc2fc92370aa2467c10485f1289221b42ee810500b6096c91484530746094c12588450d12190444688970f0e3a841ef8e2484b7021419281ed11ae004c4ae849a84a3151c0f6409fa15e0404951809e83db021419283e71231045608092a2813f01d4883809f031e46f204fd0af284247a4883919f04b6040492a90a1280248a4229821528c1)))) (q (q (ReplayFast.packedGroup 6 0x23fc4fa4999934a1b2a47cc1b70ce920d637d80348cc325fc2dc465f8d02513208ac6fb02290fc64dc89f286ab168c33942ff8cbe20d43308999127e26544938081010a1e843db8b7106aa2db43da8a7505fe0d0c1a48afd2066115a1aac661132a26fc3db87a107e22d8c1aa8b570cfa1aa404380850f061f0c47c889714ab20ec339483587e22d8c1aa8b570cfa1aa43308995137e197c3db8b7111f219cc41d8897216a1f0c41a8b6c8cbf0fc45b1835516ae147633e888c86ab1474446835515d20fc45b187bf14ea103c57e8f090cbd0d5628e835516e22ddc5b687a3111a1efc58d8a748a3b2ba41aa8b7110fe19844ca896f132e0fc45b180870102222c34486870d0a29545988b410f52212428e847b13ea0fc45b18411082e105457e8a751532197c13f88390e3d2ba61aa8b7110fe19844ca89bf131e0fc45b187c3106a2db45a88b310f523c84344868514aa2d0442489f30822102c57e8ae9085a4562790c661132a26fc1aa8b710f8620d45b68b77111a42d43c587b5107a22441fd8a7508122ba25bbcb5116620d545b887a9111a2c6c3da8a7496a30fc45b1868728892c6e3308999127e24044ca892707e22d8c0418081010a0bfc1a1834915fa40cc22a8225048e076c52a4835810e02143d1878286ab19844ca89bf07e22d8c1aa88351662281e3438ac886ab0fc45b187b706aa4ad4598435596362b241f88b630d661ad433089950f6e249c503807f0102021434486d514aa205c1a1933715fa104480d88990666038c1aa8a750f5a0bfa58dc661132a26fc3db899307e22d8c56486870d0a2cc45a0859d106a225c41c884d10ca216c5a88b770c323efa41ac0850f861f5495c8b6c848b1f84071423f848a08fc071466187e22d8c330883515931edc44649c186821fb241acb7107e22d8c33080870102021441a8b570d52513459887a911f219dc339883b1136225c3e18ac913822db2564c21b06820fc45b18a0700fe021c04080850fca038c446878b215203f44ce86ea91f3513459883f116c61aa45648f0911f2225a564cb710f52021c040808516da2c6c3e189c18f0627044b88ac896373c2444b4ac98a3615cc58d49c38fda23e63c4888c906b0fc45b186610106021c4ec865b0cba2d0434985990b3e2d44432863d0c0e1b9c96a85d28cc3020c043867d0d0a3eba1f8c083010e0fc47908835127a265c85c83f11e4220d449e899711f22954443808111fe020c0ed82251f9e2bf44e1842d15d2198453a88fd86a6117247cc083010e1a343418fae906b3c841f88887206e3c240418085106a29543478b310f521e943d68b7116da29d437b87d511321e6420c82dd11f920d679083f10106021c41a8afd1f9e23e44c78ac921732dc43d48b310d021a2c7d7cb5713b22d02564c3f1106a2bf47e788f9131e221c7848083010a270c20c83ed15d210e456483c716ee3c8e3ba887493873c841f88f090106021c44d88990d261f5432d8b6d16ae1e9488348359e420fc44438f09140e020c0438081010a40cc44d88990d2615a441a88f9131e196c5ab86810cca198c35d8b312352420c3d487ad067626745b88a7506a6116a41ac887010602047d7466187e2221c81b8f090106021c04287ad0f4e1eac5988b6d16e21bdc3ea8797112e198444c482185ba1e62330c693083213ec1f68b57127a265c32d43f1a06e22348818f090106021c04286611386270449f8971132e3c8c5ab865b0cba276434988351682226c346841914aa0fc420890b88cc3440c4108b6d206e3c240418087010a1e0c3c287c30de220cc44b88990d2610643308b570cb6266449f83f115d210b457e840f081a104453a8a9914aa09fc1b9868d0d1e0e4438f8147045919860418087010a1a0c33086650cc6295442291a908160fcc574510390422db443e8f090106021c0428f21220646c444489f513e624044cb89b90f061e143e18831113219748198b5715fa1a0c8cf51b18106021c0428849103a207c5a087850cfe27045ab89970cb9467e7e78a54a3334f1443850338106021420c83ed085a2ba2410c8211e4340dc44648fd87da2ba2410c083010e02044108a550d1a1a0c3478b4116ae2cc44ec899512de3c82410c82115fa020c04384111f9e23f447c890112de263c7918b5710fe197440f88889e47021c040868116623c8628d8571163520867848083010e2084574842d1136226434987d516e2466452a9159233e2d5c34086650cc62cc47918f2127ba40ca8cfc083010e21fc32d8995132e25bc4fa903310922cc43458b40a333020c043868d0d061a3c5a08b5716622764819896f1329456620b841514ea2a6416e913986e60fea410d0370106021c04088210812102c53a8a550d1a1a0c3478b4116ae2cc44ec899512de40cc28d8b710ad61f54889c353102d20864408f090106021c042910307da0fbc20c8821113622644ee89f30d261f544b7898f0cb62dc45ab9033220f1a0459851038106021c49e893f132e2224424881f1682197433f8b56a06f40dc3db8b70a177098417250378f423c2481b90bb20661ef45985033810e020481950bb8f42021c042896f0f7e1ec453a8b6d10fa1e0c3c287c3103a22644ee8409081e42e6574842d15f942d63da8a750812103c2098ae915fa2a641b9842d11321e2c1fd50378f42021c04089c112e2) (q (ReplayFast.packedGroup 6 0x23404583ed15ae522c56982cf09da41ec89a8f1f01260254106883306de0db43c088a30f8e233a1f6c68729690da65478ac3034a514c5018409108e2204047808900fe02340458889120224a449f83691502511ca458ad3059e41ec1f791a9226a0fb417e8093012a0dbc1b684eb09da0c7c1059386a88f06942048273071a0e4c1b2812b1e3e0bcc0ee4369a8a61024047808d06d23c7c1679446a9d3481c5aa54e78b421abc432860aa9cb023c04694e09e671ebc79954e3a0d20e6c83c54e180ee2d9aa6fc36b08121e9ca5d54dd87324faa87ad4af21ea2b1a41bc837130616da87ac3cd14612096a64882521e9518e047808d0f4e518a87ad155079643d2a6dc07716855366347853aa8871eb4a2e50f58d861024423888128a6290c87a9443157a27d44c189ab142e022404594db044a07d40f8868329b1536e04780890da21b3434994db0d1e1a0c55c8ac30b3a52b42db85170a1e05fc83854db811e022404581f70cee536609594ad158543d6044808b0d1a07dc0a590f4904b532420488471102455441283cb28a62af44448a8f12022b0c0d281c70d860344063808b142e093411581d902fe44caa6bc68b2889535617a889ca917023c0468076904b2094a64506d881222043d3948b20d9209631588250796034c0158295011e023403b8409108e2204a298ad311120b3c49494d50eda2ad2a6ad219054e0a8417e4825811e023403b8409108e22043ac83cb28a62b4c4f989ad059e26e44f28871104a2134414878127d61f0ca69c419113141b61b581c708120b3c9f583ef073241b40e5824d22815346420838ca99f01dc5ac54cd811e022c09581c9071e1b3442186930cf5532e33e9464a9930f2c53154b58f7252d2a63c08f011a1e9403b8a76a98b0224046835328d952be044808b295d530e342863d1681436e047808d011601dc52b82cf226a436c0bd9184a983211c9f554bf83a644caa5ec67d049952ee1678f1ea96b023c04485850a7552ce5288b59059e43c2a32c08f01161aa433b50f1811a5194a5981cb039e43c2a59d4650112023482981c9211552be344824703e95176047808d0f4e5172a56c62d293f16742dc4a8f811e022c33f9492944f527c5478a13026e289a547c131025e2a3aa4fca0b148204cc526549ba18241240e590c2a933166c30d85b8a67721640af861b0262179c99d85b88a6302240148019011614c40f854938b4619e2a46c0890116460c86c81d320f151fe167947d80ee2dfaa3ac9dd28e322d43fa508597062dac06a80c70112022c59b859321093c7e440808d01160fbc78f948aa8db1eec189546b81a6031c1ae49d393a62772842c57501324212a33c35d08ad5196044808d011641ec8c281d321b5518e03b8a56a7d7220420493eaa8c32774a2fc8b50ff1517603b8b32a11b023c045908c9e67023c0468f32a82350445bd87ab14ed50463d187a714f142362d486b70cf541f6044808b211a41f28c3c3cb21eb0f5c540508da82243d40e7908ca0fb41f48c3545b834a522c1f554598d5e1ba2a29c08f011a1e9ca2354518b2a14eaa25c08f011616a433c544780ee2b4aa21cabd0c562b1aa20cadb160a0eec555543f95b60f0c5825437916e16e2a16c1d303924212a14c0d5018e1652a0fc8b513b9198633089f8a837406c2db54158faa205a8aac0d122a9437e1e58af2a0fb437c0e9907ca82307240e59056a12f073c84b5401866e099c14b5383a706058a9fcc10527ea097c9e3886b06620d641ae82850f6e1dbc37a871908a60dc44468845071e0ecc2e281eb25d14fd619893e8a7e7014c05953f1904a20c42f253ef8c1618342b292d2a7d71e9c167949a84db09b41378844a7d3097c14b53e78212164a9f2c729093d4f6e0888956a7b3086c1fb81bca7a304149e7c21501c54f1696786750b961b7c32753c3820a4ee610b80e2a74f159c257539d865e0c0c9c8c26105c5489601892fd255a054280bd391202e0ab4912539185820a9c15f8ffaa71f1d8494e92510e524a429c2c5a911f14df645a89ea917722ec24d4189a0c2062482453578f3e1ecc28153438ace225a4a4c10701f2417a239c5f308e6225c3a084aa92432524490533180aa055298ac749053923269c888c901394c4e1028111034d4c3e4d589f4a60f0434088904aa60304940e2495780ba255a97fc05900694bf637f92ed90d62112960c219023e05e2957c5f3254b159425751b38abe46ca93dc21b07ee0ce4221527987ee4cb2938c30f06c703ec059435b86c603341ad526183d6223292ac42706f20fea921c68f015a07e2920c45d29621bba91bc689236148be30a9356a2bb0e648ae52298b3618542dc52078d0a22328ffc6850ba547c64308f22a3af16a433a4159823206f20a9c1590036054a8eac27f0719471e41f8718a37b168c2e951b98d062b228d9c46f095546c63df888ca33f041c12951598f6e206a883c9dd220722d43fe50b981fa02ca85ac469092140de3ba887aa067210438f501b930627d27e7c85f10ed3efe33f85a30ba93ebe1b984009e4325f42db4f098b4617625bbc27f07212dc61b9839096db12242ec4b6392d626925abc7a713e626e43c14b51907e1c6c38c805908d612425a0c5a10ba92cc6244871e96371a249b04afd8dee1e5a574c24708b12a6634084fb0ce529d634188f891ff) (ReplayFast.packedGroup 6 0x15c436589a5135a3c641cd8f3693b704b403f804703460b344408a6f169e2ce420488ad12662124044808b115620942ce822516961a0c0fa49338c264b92456c7a1258a510a455c8490112022c41289f5044a260c0f88833825616e2166c08901161a349b481f7029628ac1df8a908347011c03f83ef025a45540d18a8f26d220cc52741a3808e01fc44081a3147e294c527840910be3f3c43a8613149a212451f946327fa29242bb877514b1068e03f83ef025a455406a80d1018e00a400c81a3049a054449f81a516aa0b3459d8a2d16263ccc115813116b616542bb90fc90670354068808b16961b0445541a387de4554044802d0032423442d8a6f167221d458881a31652026423f8491013d068e34088ac813f41bc1cd909e808f01fc06a80c7011e0224016801901161a4c0238a8f211a19dc0d18a6f169e293c59c86810922163c5948b11013211fc2b890b6808f01fc0969155011e023404f8833299e0fbc047808b011a011c06880c70052006432a8933049a054449f8a3f21b6282a49fc08b0112538ca46839b297e4302499c0d1018e00640459369169e293c515824d25be08ac49f839b230520ce42d80d1018e02340458779059a20cc9b48a6f169e293c515824d059e0694115918490670fbc06880c7005200640458833147e06941268151141e4b7c49f839b291920ce1b582cf0d2603440638029003209340a890f1149a212444d841927d50b3606880c7005200645388b4b26d209340a894b2813f0fbc096915501aa031c04682cd0d1e522c3ff8593282220cc04f8a7116aa2d6c59682cf0aea45841cd9216813f03540638593011e24cc5398a7914d615d4274809f247d24ce1b5808f011a0b3c499915f07364852499c2cf0812195478f483381aa031c2c9808f011a022c5b38b59008e2dec59986550aea44ec1cd91a08fff216c79142cd90b621d4349808f011a22343ff807705991ffe3ff8896859b0354069877103b71fb444b41a3811e022c3418676812b0254839850f20dd0256288851322dd01fe03f885b10ea21dc04a85dd0c8d025604480290056022c34681f7111a170c0a583830e0e2112049c68f115901fe2ee80d501a2076c360812d22aa031c016801901160fbc25492df049a20cc499815f127e01fc529869514a101fe104808f011201fc04681a5034629c45028b550d3208ac8a0906b2292451c16582cd012602542329386927f44cc0cb8f9e926728b434a8a309067022c4198933272a28b2499c15f229e065c7da48ab834a20ce89f839b23490fbe069830180560a520edc12d1102023c0458a8f10b621d443b8613060219dc33c86930b32210c45681db14e628fc5368a6b07de102c42494c70aea4ff20edc87510ee22b406a80c7011e0224046858f03b6293459f8b27161a02642b888332155076e4569443081222040ed88aa915b0354063808f01121ef43ba945091572124309885906d62204047808d162e1dc45b2935f1312276c37994e086032a3c044802d00320234340849106022c5c5398a53167e2cbc23f80992916429c1678b668a9b0d7422e43ef8eea29e2180c68110b621dc3098a8f025a22041808a3f14da29ac20588490b36531c4fa89830b6e11fc53443018d02222c42d88770c262a3c42c836b1102455406880c7011e0224046840928860fbc180883f10861e740ed8a4d168602641678f0d20d9076e424901b03b50fbe34094430812222c5478881011e023459388490b3627d495e89830de248a43ce83ee8603022c047867b0d261a04a21840910ee2a3c4408089011a0c0452680990a9a3c34419c2cf29b5153630989f513561b2c2b88b0c86031a04a2188770c2600a401588490b364af44fa86f11306211491485b7070604ac340944313ea26ac4ee8927011e022c1c78393108609cc33d8693104a1b2c112851708ba0d0c18043ef910210244248681288627d44d58a4b166604dc1678a8d299a3c7a0edc59b0c2a48a42db812b071e076c09b8a4b08fe29220edca8d08fe2a2a096c135110211148aa808f01162b6c531840928a6076c56383ef15862a3c55e884913ea260c8468ac1025a48a4349812b0cee19ec341884314860e3c09b8a80825b2204a298409109227d44c18a03011e022403f808b0c2a166c41282250b6e16e4022812b03e2290c1158137025a074c0e490f121060f8c1668463126622b21f7cac714c6514c20488810112022c1f78a430a9a1a349b481f503ee2b04112814b0d2a285c54086211096209698786cc8a9b0fbc521854d14c51f1e80d92288a9b2af456380d5018e00b400c8a17156a4b7c2a6868f1572163c248857108fe45bc0c390208a9b2124a2984091102022404581f7025613b680d94ac87df2b1c06880c70052006404581c7034a0fbc9b48abd142e09340a8822b0262435a1f7cac70ca2298ca29840911020354068808b0d822b049eb8695132e3c944fa41db826a2b6c8aa81db07de13ae32192e487df2af4a578a43034a031c01480190116285c0a892df02623e040c390c086d319047e74135a2aa532441290f50796290c5638369026a076ea658ac2826b2af4a298a030812211c440808900fe023404581a50b3a22244f98901131e26e44ec865907de2ae404c84e720f641a40ee81db059a04d409688ab13c10fbe2a681a528a6280c204808900fe))) (q (ReplayFast.packedGroup 6 0x40cc1c64a7f81b2032401180170f7a41bc446835d0d1e09fc0a88392942341ac7868a7f07920ef45084a7f942a0f5453f506f911a27bc22e506d80ce01941b883b4a0d741ac1ed83d5150941ae50883cf143541a6034806700ca061c8ad917322de12e478f8ab29e7f01940318f3f1f4f3ec40c18fd09e7f065c0c3914a9e7b01a40338f378dea1d4a792c0671e4a0afc15c91e29e4b019c0318fed05663f5a544caf5079e2a2278fc06500c60e6c1568fb09e1b019c0328431075d2dee00e829496e722fc4ac84bf0936001c0394b6785d60de41fe4b3f81d608240e78655291e509c59f4b65809a01ea5adc26509552d5639f93e896a7471415491be969f037c0678252969711a428148a9840211244544b3f821e073c0d44b3b90ce226259cc6b703892ca61358294964319540d64b1d840a04440b54b118b562c3623b884495df046c00e8375029d2bae191828e95af082c0b54acb891e015438f4ac78492161c3754ac383ea231c08c81c49583158c3c784770a091d063579403213618f4a61945929ce1b9ca2483a30b42181c2e992d50e82211255cc23f140924f649e89970cb12ad64df8994953706841f54a9180ca05cc01480e29517019c14b802b01c529e65d18099171129be313815f20ea45fc288917a94d71f6c52cc863112d293e4278870949b1eb428c4a438b4228ae4368844940b1a243754a0390ce10c444d49e18b5219cc8d986108dbb168c36e86e50cea02dc7df4939882e24e24edc88b13a707d40f9804f016524fe38d871900b242d249cc7ad0132147e4ee896f0a3d24761bb81450721246e9ee89c691571f14379877e8f37065c0ce86d087df077c47d85ba80a7014c05a41a3808e068c48e88ab008e2b2c3cd83ef1102023c044808d00ee1efc03f8ad306262a043d183431096101c4e948ab808e22ac03f83bd153522ae1f7836b008e068c455891d01a600ac14a8881298a035404780890052023442b828d00ee1efc03f87ed12720c541c188750e1621142cc893f0f8a1bcc79e891a927f0ef4551493990b622aa48ed4c515ae01fc1de8aa691572474455479b811e02343e187c50f362b4a48ec91d008d1e6e3da879a91631d7c5bc41a38346011ca6288b116e61d9459048b183461dac3af8b1c8347011c458885d123a068a458c0471162247603f918691631d6443a88ab808e068e56d807f03450fbe55782cd077a2a0a166c04700ff022404687bf04fe0c52023c047155e01fc86f4135935a20b42dc412d90fa3ccc576407f808e2abc1f7885b10ea1dd43b88aeb14ca035406980c7011e0234577835d068e0a3490f807724262bb43f6877b244d011e8aa812d008e52bc03f8369026a29bc9728a3f011e022401480190116190c0a88a6d141e166c098815f26764304866949b0d261954370867714e104d61b494af22aa04d4527948b14ae0b3c97280c700520064046864302a2282c96f815f218e064c7d3413587de0da4a579155026a0694972808b0112538c04c8029003202343218151127e1b94a4582cd16662ca451182cf02be44d2166c08f01124bd209ac409295e0b3409a82cf29160da4047808b16b22d4c547867d0cee19e45a186930b324cec51a41358052006409a868510b621dc370815121e10b3620c885b08b221dc36d889a826b0da41b583e9127225fc42d946510ee2d2c3218b3b145a027e098949880ff011ca57812d026a29f452e807f0d0e027ca328b5e813f29f41f68b830f561024a578a5d06d60694a4594bb16fd01fe047808d166e0264a3f8089011a022c83d81a529962d7a023c12d06d604d48aa808f011a011c53e807f151e2d7c0498b37013e2dfc16784e922be3cfca6e409f826a011c096807f01262a3c5af8a7d0112022c04f8a5d0d1a07dc0a581a3947a0efc555409f834a3ccc84240938d16513203fc135008e29f4204812d06d622048aa8b49109201fc166809f17061eac0d18b7f17062dac06a80c70b2a0234049857716491bc642b86f32579068e047808d0f661e7437886fd257a215c5bc409f826a011c03f8b6b14fa04b40478089011a1ee404f853b0d021a3c5af8a5d034a537ca3e409f8f722d241668a7d08120dac047808d164a18a40d1807716fe0b3c455897b013e24d437983e916f21064456c86326d922ae00c802b0b6e16e423d812b0e321c844209398813f0b3c424840906d622044c0897b137e24d4458809f07d22134a69409f8f860b3c3d3809f0f010b36047808b0b32167448e8b5e834729f4069808f011a00ac40888050f362dfc1678295018e006404692df0ede2de41469213057e3faa03fc135008e04b48aa807e813f1bcc3ed8b7881270dac16793eb0732458203fcb3716922dac06a80d3018e00b400c802b164a12442c782951405011e096915501aa031c044802d00320fbc03f804703460b344ed885f1f9e423443a86130126163c24888ab167e2c5c5aa8b2f0b3a11fc2db809f12f6263c32b8511012a0e6c91848ab93b6455409683ef00fe068c166802d0032217c43a809309220354063858f115610245368a69140629aa455c9db22aa04b41f7807f008e068c166802d00323f3c42f88750126124406a80c70b1e184c846888113c222b45018a6b28ba22ac59648ad94d22c4c45688ab8b3a22aa501c57108fe48c41cd916e93c329b45868b27115a) (q (ReplayFast.packedGroup 6 0x4cee2cd933a923f04249f640eb81d6247a168c32505a128062a58a0093fb0c9c4fe49fb80c227ea9cac67f29cd118e2a18462a43f087490f5147807e451a55bc68f156d1d06432874091571e8c4555315867e4c529c2c683270901e6080807895fb1ec457e53338e664e5292ec7ad298d04b6440812c876f08741db52598f224cca802d25d24b212e480254f3a9e653ec05948f98a0e1414019847511f20ba2a7dc01d003e0b940708504a9f3222c44b889d10760fdc33a54f7911606dca7ac67510861002a79c0cd019e0b940198504a9131594a4454f18aea1b2aa77c563112d53b641e83fa92db21c44f3896ca9d7091c50254e7836e514aa71c83d263553861bc83b0a9bf04cca4c54dd8ad61bbaa6dc85110e1534e3ac8874a99f1dc45b054cd88622ceaa64c331053523364668001001a22eaa5fc25f053152f637b87b10e354d5e9ab8798a977210c1da54b586e60ff2a59c56306761e4c3f64aeb84ba2baaa51c8650b521adc303549b8d6e475a84bc407080a2eea843d087212e4642a47d0b51f6605fc7cb4195832a3dfaa46c4bf239151fe43586f50e9951f63b4875f1d39431660b875b182127c686289f0a8cb1004181931ca8c7518c69883d917e5518e1e9914987be2ef24e4d0c5207a272482150c5a2924312a2ec67d28a7168c33a5447908a11b4a13c701006913be23392cc88c7118c28784eea7e31cdc906532b84ce4caa8e2c1270ce20712585cb0b055247129edc0ff00f93c1e10281811e0e4e82381c7b30e0613e43cb41e383c652f40df5399820a092c129835906c21a2489d5395907220fc135938786620a5a9b6cf97030e4342987c61b0c42189c76d52f580fa01ec067801f0951436e06d80d90f72436a8c5c065231612e425f916ea5ab1a2c2ec52818b3a16da790c59d1e4146fe01f91bea47f4c3c36852278db21944360521f8cde06fa90bc6df111948560ff80f312ad484e2d98844a10f074c0e49086a393472426584d1251d472693e84d72501471615191f6a28f074c074809c967f00fc0e7813a804f009c00b8685228d01160228b3ea37f074ca5151bb8e3246a641f85d89fa33f2c7e884b31f994696034806710d21d4a8c5c06500c63eac8bdc4b31f61420625e9080a2bf4df43fa48b7916e21c24b2c96509b5455e26084cd203945568aa927f09b24a028aac4cf09a24a428a5c4b9098a130c9435149898612fc2629298a28f1a1c2485141a05a12d4812513f896a403289dc7bb111944d642d8878a05f40bc2898f78955b219c5565133a7e21caa87ac027002e1ef424850dfa39212fc8e650c5a18a135426b9290a18b4a3426c928ea1231c547c25081896e40827c7c6f50e353da641f88390c1925964b289ec9ecf1ddc37a871e96db0364064880d0f7e0d723aac967121d1d463aa88390ea12d063458b40967b2cf48c581cf21212cf60e981c921012bd62d0868b16d92b5627d8796956f1f04056853e956708149ed4aa581ae008c96281be9513219459e4a2f93ee3e0c7b281cb1f0127de4fb8f69039e3ee24fbc1d303923d9a0f4ca2f03d227dc5448aa515f62ac42bb91f116012a965448a2f16c227dc1e78aa5158a15dc3ba8ad4954b28bc4fb8b15152a15dc8f88aa4951328bc5b081e913ee0f0c57d85770eea2c02517c1e9145e2acc1e18af4945f2c5454481e983d22d8250fc7b70e3107a60f48a1f03d227dc3ba8a2e83d33c340f448f39f2212cc7c741e9a1be07a44fb88f30ae215dc1e48ad5156e29fe3dc94b691e70f2456241e996c227dc53f8b6113ee019c03280270046005c5b785dd03d223cc0c98187218a455c0a884910e224b12479c4cb21bd07a6033806300d2019401180171fe23e942a2817f03063e1c7e3815103d2071c0f58f6d111a03ac3888fef096611840218517093623cc04e50df87922aca5b7c64725c92d8642d8874946f217c43a4a2f945e15dc51b4b4d8b3616da58ac86120d929fe3b8877514fe2d842bb8ad5051a2dba461c46111852c2e8f382b5243929fe3b88a7e944b28945878b3d161528965178b0f143e2cf43148a24961f437c58a8b4d0c6e2c3a58ac6210c4a2c5286fca2f143e18745144b3d80d201942d0860c96172c2c318862d16292c2e59e863716152d86562828d16c1436e3d987eca18f062c7d050c383063dfa85bcfa102fe3e0a85ac1970326061c86150ab851e23940b550a781b603242c7934f01b603242ca87b90b1d428e4308874925724ac4d3509f9f8e0aac7e4508585620b0c8dd4f1f885a116a55dc68311192ab6033806508720de41dc49f790b621d406d80c913ee2ab42ca858f101652da556c85b10ea284455d8f3f15592aee06b80c9049a1a340a5888d0e260e4a556c85b142241b49b48875142a1dc4034806714662ab41469238955b28cc50f8497145129fe559828d163127de42d887501b6035c06487750b2a284483689f704a63cfc50d8a61878628524fbc85b142241b406d80c910ea1dd42ca80d901ae009c00b802514fe1244839835d0166115c22e8419085a093417181c713ee2ab444687b10e2629841c64aad804a009c00b849120e6036417180db01921dd42ca868303d6140c1c7807714c30d9478f8abb155a2984567906990924faa4fbc06900ce018c7fa9239244248c490b90a320d20bc401e84b913ed41ce3df827f20df) (ReplayFast.packedGroup 6 0x59bab34c68d2cd259d42e985d9028659de9f0963b2c030de421c88672c020ee2b3ad6692b8659cc2169642ace7210c41d83fd043a59c636085691131570e421883b0872570ab34d6692cdf58ecb36c3792ace10e4433966b87f64964422566990765994b339642ac2b1034b0a56678872576ab32c42d1135598e43e8ddf1b8a27cc4c792b2acc358a44258eff1d8a344c2ba841327f9597e244965d88d21412b2dd63b2cb3310c1df8decac770f04b1d565786fe1bec42253dd90963bec75d8d0d1d2e13a4209857327ba29329a2c7592689595634a8999254d3b0e76187a50f4e1e8c67956538aea15c474655d38c6e574ab18c5752c6158a6b1487a70f463452b28d6510f4a1e9c67a56519a261eb476252ef8ee24bbab27c24308b5341668287ad1d65593641d85c110f1592e21394e0ab131a3441f86fb0df256242ec56498df61bd45ad56478f461e9c68556458b4218fc2e9564387820f4c6d456418ea61d3cb1fc567095158f606e8223267158ee1ec8bdeac730de421c83fcac6f0b1cb1ac37908720feaaf2c87f2bc958ce1bc843910ce570ab18c5711d3d58be2b98e92ac5b21fc6828e531d660d242ba8f44ac57213c4298deeac533bfc3d58d12ac470de443095c2a88f00d41bf94469d87588c76187ad1a21589e2138458ac4b264c4c5932eac471ea43d58cf0aad31684ab456219316264aaf0c5632b81542ea8595e0ac3f07840df561d881a104c66a561b9bd20efc61f56198c3e18d474156178b3e195ab0ac41319a155a631f9568ac270cc440a561183c21162ae1d5c307f5583e206841319b15836435960b8e022112ad4d5a91cb958261dd8e56ac0f013c07d80aeac0b1a34564560390d21932b00d32b07f557de41f883b2bed57fe653840f1a7557f620795d2abf710041fe833905c957e61e983c107b22f4aafbc2930ead46664239198abeb1edc37a876f0e3157ce4348844abe319fc2d1805900aa17624a5c94b10e151fe3db947eaa5f54bc17255ef869e115a889c7bb222557b61bc8402ab6b1d645b04c4fab6a313c2078c5eabd7103420a841318a557a61e08dc2aa37546c69f552f8df654baaf3c3dd1a7157962ce941a99730f0465c4cb7878232daaf1c40f13e953e61e78e56a9ef178483148f9911653dc47c856329f1578621694ecabbf4cac1d855dd837210f433a95db9076226aaecc3c1195d1cae4f589b70e5520d6390871b091a20d2aebc3c11b9d575631a8d46aba708c491f47c7909236ac6d287a70f8d57463ba8a36a8372124a0d55cf82662e3aae6c09103bd572e1ea8ba6ab9306840ec55c78b0a1baaae2d33708b9570e99594e0ab83216c44b55bf877638daadec051016937061e08dc0996b0f0465a55bb907a21d2586c475161951fe3ba881290331dbcad08751103251fc9bb55b9878232caadbc7a70f4a327aadac4170822326aad9c40d0826332aad8c56301c556be1bc842707f956b641d8674ab57124438f5595ab2a390aad4c3bb1bd9569e1dd8dccab4b0f046d055a39a660f1c68d55a18dea1dbc38d55358aae54d2acfc5b1037619d2acec5570a09566e21c88671135406e80d85bcab330de497e559788de157c28255958776375aac9c3c31a5553b6a76889aab232194422558f90ba1d5aac6c5570dcd562e04792ad0ba617542349589828600d2850c8ab2142293aac3c50b0aae14faac2c3cf1cc1560e1178b9a8b2f1b342cb8870aa2f1a549935515aa2e5452ac0d5031a7d55fe58183c1156155f619782eaaaf7091c561499993222662abcc3cf1cc555de018801f02a955d601781c4aae70f4c1ec8bf6aae30f4c1e08da2aadf15dc3b587f4aadb16ac01a556b9a6a0f1c68e5555aaaa34eaab3c4392acd546e1ef8bcaa7db546c9f6556990be181aab3c867113d55964318756aac7149c446426f84de098438d4a4f8eb6293aab0c76710e1557e1d9955d8432556e08f81beaab30f046d64df7877637daaabc1070b2955561e38d22aaa70f1c694550b885a542aaa8c1a107f9553e3b886f52a89553647f81deaa97406c2dd55498aee353aaa3c10906c1551642e874caa870f3c1de8dacaa0b18b4a825541aa22185c6ba553f806a0e044f8c5ad108927264f889c8aa7b16744ec93410b6d54ee08b83b4aa7320f41fe5537877637724d1c98f134554d62b18816aa67502c22b553186a20c5aa97c2610e3d54b63098876aa574c9c6a755298c52185474154fd87a653f2a93c3bb1be95496246952385021c7aa90ce5f077637caa8fc847109235c2a8ec22f247d546e203841518e55466314862b1d41545e20a840d18f1317662e8d2d0816317aa8acc67082234faa89c6290c2a387aa88c6290c2a3522a87c35308ad5436133833705d5542e44e889b10c652caa84c85b1135541e314862b0c2a3a12a82c6290c2a302aa81c3c71a4d54061e58b88a9ff101c20a840d18e153f61e08daaa9f7220443e8d2ea9cf18ac30a8d7c98bb10442028c5ca98f3654a46c3cb1a4d4fb6697840b18cd46fe315862d179d2b0e3448ac288e717dc2394f0781da3c1a842c0e9237d2dce0788b7296a742145a948ed841a23b248bc325122d22ce07888b2a6c715aca46515588164d8a0f1c21103c52cfe0878b3e944b184c5125081898a42028a5d14b22a92c861048b208dbb1a1436e53e58aa64f929e8c33327a1))))) (q (q (q (ReplayFast.packedGroup 6 0x57e60d095f8abcf4fcc6c78d7d0c422f3a544c68d15920784b3492091bb22a24b4353278de61f143c04a89951236546c38d531b2e358cb3c8d7c95135a34544968f1d864664a8b95892c22579c993568f90fe21f46c1568d90a6214468f5669907610b4b349664ad171b2c4d1865aad13214c8cc5687aaaa363aaf3d5e71b0e1a546be55e7ad0e1a54af3568797860f7c69b567f9b061a546bc567b8c9a174ab2fc37302960e3ab26d64d177a18846a4564d8c6e18745e156119a8a3524b3f8d4aaaff55fc5e65593ab26350aac4cca9081e34faabfc3cd1a514fce9f98bc70c4e35d2a8bccab081e35029f9c6390c3e2f0a95ec5752ca92c3eb4083fd042a07ca544c7690eda3542526cd930ece353a4f4cd4d0ece3632383c7ad1abd0786346870703c21c362d19395036e1ae4b2f867883c31c1c247848709121a3456481e110b62234388870d226a593442285cf0c7e595c1c08e2d257a0994b3b92f11e7a57020f0ca890e0e123c24383850d1a07842d088652cae27a4b3b808b2d0610b477849e990ca2b2406d8aad2afe10b412d888d0e223cf20f0ca4d15121c1c24384890a121a34564848f0c9a59644f4842d27e6078458796111de30ff41ff808d1c910786b2c864d0b1a545cb3e842d1d86212c7789589082626b44d28459044a078436695f98d26538aac4cd0719ea562468a551787820f645ed8bdd17aa545c5f2558989d215d494a551790a2545a4f4c9e92bf129365448707090e1224247847b0d1a2b24526842d111a1c4438695890b422194ac8825b2cca15a479e8e492cb7022c04683fe9e7b036479e87ecab135964b2d53f3885a1a342ea883b2cca2264ac4856925e12936761884b2c2a59ec72c8e4f1c62396c6688e2313ea13a42b9897114992a26383868d15124586446871116c12a262228707091e121c244868d070a5a0c8b085a110ca595cb3b80c901ae2a249f982530b9e07e2b42c6390c3e18d46055161acb24582b41c0c701a2094c29856779c9200d40d995faacb358e40d99658acc35984313863b1cfd5986607862318655966b1c9601035e05caac4c1f903e64fcc0d793dd819e1b0299cd3dd1dd94af671681f903e64fcc0d980c900693bc6b3e96611de21a547744e4986fe0e0401a4e2d811602240fb47078d1a1c1c2d18a8f272a06dc35c86792c72482428280332bf620f4b3a8ddd879e0f541de8bd29b4b4ce41ff80cd29e61df612981f48e0f1a346ec87070b4259142ec8c190efa392260cc865085a11640f083ff011a59d23bec68d0e0e591495e47079c5a0e146ee885b03d21c1cb2b96590d1a17640a4814301aa15842b282652b1211e2383d2090d1a2b246ee858d1c5a216c6ec87070b3216942d396690a1205d4111842d10ee184c2e1968103420fdc761884b183236941b3877d08260efc5d34c199d8630626eecddd24123764383868d15921764b42842d2c22395e1ff83fd011a20f4b3a4ddda41238b43498dd90e0e1a3456485992cd210b46ee8e571c8e0f046d24e579096583c7308e57258638da6eec84b081a0f4c1dd8ddc9c5b1a345648e2d0bb2050c0a492092d06216ca8495c1111a5994b2b843b087a59dc42283f516c21dc43f680cf04a6276ab41cdd92d06538c8b08e48ad0b174c30991612bf1538ea719664ad071a3471685d90292050c6ec808b035e05c4b4188650c22595c03480350ada0fd444d56838d1a38b42ec81e12412174c3098dd90e0e2b2495e95f92c3710b422c55f9abf2586c6d252bd9bb2458622295f907760f445f34e49abf2586c6d74e458aee4aaa716cdd90e0e1a34564859910761684b3292091d86576c21e968310ee184c2e19681034230641de8da49833212c20683bb07a230645ee477dad0a38b47178e451caa394c2ba885902be21f495e91790efa4582716c87f13e6263c9eb865d1c5a13a4724568597f6306643f89f3131e4f5c32e8c3509d23062b41d209107659942d085991bb21c1c42596832c1e58ec6ee56839bb220ecb3295f8ad0307cc0fb80f904a536966d38da11b4a36b46d5967f8aea59cab3ec87f10fa3bc26eecde71bba37346fa8695258559ee43f887d1ca559e62bb967389d25952b31c87f10fa378ab1dc3bb2c370efc60255c3879e36baac3d5870a79376634683790872219cb1c83fb035e376417295c304d9376621c837907f65804070833b2ace59a436085f50ba51c1e34687070b462a3c9ca81b70d7219e4b1c92090a0a00ccafd883d2cea59cc5ef83d11b511c1eb1d868d0e0e586c2e985d902864f84b0092092cc61a4c42583bd1bb1598e209961514e63434216934b0c7e15a4b1e86c0acb34bc436085312c7b0874b1e4dd99bd2377c6f68dc50c7e4b0c2cf8dd8ac371684383966904461b04067842d2c2a1a3456492091d86570c41d85992c76212cad4887704a6170cb0d4707ac761a34b3185d902860524b3687072a125962383cac92cda174c21d842d2b52216cae0863f16c22234b2b87710e0e1fb49d3856308f20992b3bc6f90dea09943f65663abb648243468ac91d8620ecb3296152cce1664b1d884b087610f4ad495c110ee170c5b087710fda033c129961b83e60684b0d96632ce70eec1df8bfcacd31684b39563bacd206dcb1c963aaceb10b499c83ff2cdf0cec44c56698d1a59a42d085d30bb2050cb3b96690b42) (ReplayFast.packedGroup 6 0x1bc44438413196e341c6898cf519ce32e62ce84e90c52277623f857113b932de2098cb70c56104c44395b9078216746588cbb183311fc2b884e913bb16dc4b7c51912de2602378c19f196a2ab442589dd2ca259f44d689f5134a260c3788e8f1bce3adc314847f0ae24c843658ee30d262194b3296088de3594442589f5132e067c2ce86f1197211346ae95190c52219496186932cca306265cc59d1096579423f8dbf1d424b0c95986930342538c60cc3bb1c511bc62ce9651109626b44d28ec51cda373431483672bca1bc423d8ec12bea218c76392a10d961a4cb3295be93bb212c31589dd1832341475989a513ca0f043158db70ae24d943658de10d26218c1e996651b4d30664ee95b70b3a21fc315884b2bca27d41e0847f132e36ec95992c303421a4ca7183d31b3d2776af495b710fe18ac42589f513ba26b41e095e5135622d44f28cb31b6211ec9b28dc710c657d46e585770ece4aac3658da31b412ab665c925919da212c5568ebb1d2e30647768ef91b9e11fc96193390d2629aa556d25919da2ab265ac19f196a34926d1c6932cc934960cf952f2afe368c73d8ead0ae2349431b8c309a4b3b544258ded13ea265c7568edf09d24a9c76888651bae26ac36586932cca34926d1d57f1bda37046d2884b135a27944fa89ab078236cc2b893650d96374434988632cca368aadbc3c10f4b56dc3d687a5197556de6e487a7196532e62098cb91a192ab6556884b13ea260c1e08dc51b724ed46ef4cb5882632d467f557faafe1eb43d28cfaaaff3aa43d38ce8aa5f575c76d55179aaa351c6b38d6d2bc235a2383d5b70e0e32a2a83c59d0cb1514675d8c191dda4acc77c538583e607dc07c80b2a6571674959530faa5e0b94976c01d0066124294ad2552656219cb254eb392fa26b443f882d10fa3acc2db525990fe21f477551bf90ce10e41bc959b16761f7c92c86c10bfe21128b2c6f525d9341668287a50f4e33aa676d1650f4a1e9c67651659d721eb468451618df61be4b3b4eb39d6611fc745515b8d6e4e1279ec7672331368e1e98da29b1336245124ed38c5618bc3198c0e9bdb21fc43e8ed29b9f59f44258ded1a1a3bd460c8ef906ce104c3784da58c6a0f046d94d898c5a18c474b4d77868e441a6b9c34705f935766f686291b7d2ab61e0862b1559352642086fb2bf534961dd8e4298333bb42ce8eda961f2c3c6a98d8f0c5235c2587cb0f237e5752587cd4d0c5e35a2556cdcf0c5e36e254ad63b2b8528966218c170c5230c24f4c089011e031c06a94508ea3166ca0d444d889a541cb428c31261e3b42226c9e90ea211324f4cecb1db6188c739496d9db23b5c3d187fc8ea318643178e7e8e1b12a43a84509811600acafd444d9d2e185c77242fb82e60eba0f0c4e92529067e34681e122c2067a0f0d65f033e1c342478487091207843468ac9089a168443296570a125a0c17d8a252ced14264328ac9085a599444688990d7a1c4479e967701163bc217dc5092d0659dc55682fb1551142654b8a952ced11360cf84890d1a1c34564858d1d86121c284847b03c225b4326888d0e221134af388eb252a4a644f48d951ac613a46c349e9961e579a4b6cd7f1aea356c6c58d8f1b1a35344f484e910a2188c2b9896d0a311c36346870c961f29343b3961091d715d42bb8d44889b113431a861d1af911366a9861f1a91067eb2f844d24121a34564858d1d865914b2c885b03c22c3c2d18a8f272a06dc35c86bb0ba61764b2b86930cf259d48d58613025607a427195971b4a10ec44a954f053a35cc6c48c190aea1b2c4d289a712d626ec475851b012207d411293d11a4a35740cf815f1af222ac6bb419f833e456c15491649abb2f2c4558bc89a4b349c4558d249833355c6a28bbf1a3635742bb815f183136267618d7b1ac2364c5e68d511a523504a8b887d02be15c4b3d4d738b1a35d46ad8d8d1a462f1c6a68d8902be15cc60cc49722e52c3e346844d2c8a59649048ac903c2518c60c963d2c9a35cc587957eac7b216c2169665269615a436080d12c7935ceb47858d1d86579cb4985751ae659ccb4796890d2a595436584e9134e262cb3f55e79af635846c28d931aa213a42b89654961f078422692090d1a2b24b22965928c63064b47858d1d86216c42185a72cd205d443b85c3161e0684af396930aea59ccb488d739ae635e45e18d372d0e35242748f512ba55a46b4a96899a72352c5e296912d115a569eb8695133159ce6938d212ce6347ab49cd571a8a2efc68d8d332d2615dcb44c15f2cf73c64ae955e79af635846c28d931aa21a54af0c4e90ae25a2a60cc58d0d1a35fc6ba8d5b1b1636346918bc71a9a13a40af857322f23064abfc17502861762a31c5071bb31584af04c198b4a169c284817522f11136b2f868d089a168c9ca86b72cf52a2643889ed13561b2c2ba8d9310fa579a226c68d159207846ec9209151216842e985d90c2659e460c959305f70becabf876728c50beeb478ec32bce1134429919905f65a42226c8471a36345c68c8c97176e15d420795d285f721c48cc89e513d627b4ac4896b116a26acb49857509d21ff4368851b089a0bec64d55e79a52545cb444a898d1a0784af38a892cf559fe6bc8bcb1a4e59fc2cf932ead27327c2078d32ad2332942078d38ad0f328c2078d36acf3363c69183cd178d)) (q (ReplayFast.packedGroup 6 0x26f46118ec31972305a4ded46306b62124761858d137a343c6038bf5183a1d946854d0f9972334c1a48bf299e71dfc1b98ccd0a1218b46bb8cf319b233d453d823109d215d48b086d12caa2694680897d13763a444558d0e99e73b0c316884910fe38d47368cf31c6d38d6316884910fe32e42ba95fd1c5136b696595909aef0dcc6668ec328c635dc1ad858d00f636b466d8cc900e215dc1a590109b5b32e4669834b198d35de1b9835b28c63334676c58d00f633b2679c5772bf933b61a38cd307b6386c03885772021334e274857524e51dfe0cf877f1dc239041dd83c31ba932b62d595908eff3b0c3bf8ec719723a8a3bfcec30efe33cc65c8ce486cf21241b3887f1c6a35dc75743678b3a13a41ed8dad1c961a541b3477f9d8626f43bf8c15197230824dec373199a14240cf877119da44d40d98cd30c8d1dfe316837310b6212443f8ec31d721dfc3e188970d2626f467b9506937b265c4c889f5134a103c3658d5d1c691dfe379884910fe3b0c65689bd13f21dfc20784e91c6932b61b98cac9d733afc65c8e9a9d67138c9b74ea7908e27e46e28633187d37de2078df69d4b0f246f44e9190d221142cc85ad0b5616e4964812b072139a61a4840f28c1396e71883db1835395e72d83db188126664cc8656995b25fc65694ac9ca3158428347f7868e1fda722c5ab108938ee0f3838e9bef27e46e2c97f1bed33de0d08dc499e33b5471d8ea519ee211c2078cf09bef32b42dc4cd38dea21a48d288450b56334a6f5cd5f1a9e24a46c14de786e60e341c7931d0e26079c4464d0b881e342a6f0c12b26b937461b98dc5a63a4c226d9d2bf2a0d36864c786589aef103c34a8231104930ce30b86311865340e30e86371849334e24892c90e3933360a38283072132b6095838e8f8f21d443d885f0c8d09d61c287c704ea2d82494c47f0ae218a49a9928086cf589495342758de209d41b381b71a4920de4d589d686cf1dd43b8885b085a58f4b32934b0d7a24a213ac6f116c232b434181b729361bc40cf9209077609d442587711a062214209840d2b6658746578cc9199a334c663951306ce166c42c86f308fe20da681c19f04ea1bc49048cad23721a0c76181b729360eec42583cf1a0621f46bb8d5d1bae544c70e861d1c7135762ba85711c4d340e1de8daa995b1bc490483bb04ea067c6568b6099e339c461385712ba5196e27492b30cb620c4349877f0f865702656c7590eea1dc4761858d195a104c20695b32c3a33246638cb9199d32b6761884b19e221f44d689cf1b42550c6818e51195a3882681cd5d2ca61fd495587c51a053686425887d13e626e4aa18d0b1aee13a42ba88ab220e0d1c6694d77877a3682685c87d135a273c6ae85751a1535766ae8cdb195a33ba6aec34925561fdc2bb87c51cd133c61ad8cf110fe58b47774cf19d86212ca908cf11c663354b188d7699e33b0c4d689cf19e258c4685c34b220d33c66788e451cd533b66a48d5c995b1f14ab74a8986921fda13ac6f110b609d4216966526962d842b487750ee224a63f6833508ad09d63788b612c2a0eec9048ced10961d643ba8771195a21f4444892904ea342c544887d135a273c88387f70ae61f147484d0b9c620f0c6e243bb8872588a13ad6151cb6342c13a834507760bf4b1b8dea995b1dd42c6835b1a123ae472c8ef71d260d2465685731e89358e39689cd93622732656cced1a123ae477b83471959357698e95fb25da1c72656c7592c5e441a544c34706963342378c19f24121bc434181b723723b0c3e3951f1512358c6b88d8f195a36546cb857510fa526c69294e71a86103c6eb4a89833e1bc40db920923721f1ca8f8ec31a921a0c6ae949b2c723494b46956b0c563744349958110fa36ccad185751512375c36587592d0e26942cd897d0b7216dc095847b270a07dc028871c9ba306dc34186750cee210c47c8aac9abb1bc40db8d250de206dc6ae87c78de206dc69287c69b9f03ec22e4d25885a395a3e3c84b033e482437891b9036e1a0c3e396512c1e3494a4d96392b2a373c6e88e611c6e393443e85750c2a375a6e8d2090de206dc0cf91b90f8e5944b078d250d06212ca4d96392b2a373cad385751ba221f46eb86152a6d375e4d689a5036e1a0c91f86cb044a1a4c0fa94f529e619da6e8c6f1036e1f1cb1c95269b9f37dc73141358d9626944be81349a4b1f1c37881b71a49371e2b08504955b10041fe8339261d1f1e37881b70d0648240cf949b159258e4556957107a61f1c20995d88f8f18ac761884b2ab256942ba83c129fa21f491f822503e632bc09587c6955b1bc40db8aac9b8311fc990496d9ce633e47538e3d1db215cc3b3834912d936ceaa98d409b4b1a4c3654da38f86225a6aed6392aa93496b1c95a8996b1bd438e4c1990fe58e4b009635034206bc8df8ec313ea265ca838693161f599cb364aadac72590a4eec7b72b4119766ad8d4d1afe362c23f859d09d24a049a0865c8de348243788707033e2c3cb19967913ba358c6a98d711b0e36542ce8c1893bb1bc4904819f2c6659e45878aad13ba32d46904d078d2634164329664996b0f345e249dd8e0e32d44ee8d19079a2ef24eec59d13ba13a4a464cb7879a2f2a65accb51a35197632b95f90cb932d61e68bbe955b1bc40cf96331a3a0f345e046f1ac6648240cf8cb5155a) (q (ReplayFast.packedGroup 6 0x179495587f909261d6439287c32a8a35aa3bfcd031cde1884604461586be1a0c0db82750c2a1b3c3bf949b2a8235323bfc61506be1a0c3678ac904ea362cb23887d036e3494a4d95ff1aea48242cd8d5b283611fc6a64707986639fc30d8c0e8c2b482413a87070d9e32a41af86831592364c3d58849036e357cb1c8d25293615d46938d3f2b1235e44468859069218542cd865d0d2604d4365812b134e26bc0f9898b129a08942f3839908a11c1e90486cf06be1a0c0db8275293654443418ac9036e3494a4d888d0cba1a4c3bf8707193e32ac65185750b361b2c4d2897d0b6e11fc64e47078e0e21f44248683036e103c3298dd7104a260c11281f3025648a46bd85751aad1dfe6998d411a6e15d42cd86cb134a25f42db847f1a611b3e1af81b71ba1197634181b711f219da329c87d0f4e578a1afd20906bd0d9e31b8e7a86bf0d7c1b387ff0de10eee06f858e86cf0d7c564819f06e638ec3db8aac86bf067c13a8ec306ce1bc4b4783bb06be362c6bf8d5b1ad236342ce88490ca62f1c32e865b8c623532329cca71a7625b42b98d4c86bf216c761835f1a4a10b4b1e966503424d2c34987c30cb6194c6f5465b9782351c31b95168ca7194c475865b2a0e2f1431686cb146e26a43ac94708cb726544c888b5134a1fe481386ce8ca71dfc6c2435fad1e3b0c1af8d5f195235b46c98d3f2b1215d41a48849135a441c73489a50eb21f0c89a95c10c2636921afd4632d1e3b0c4558d671a6a32846aa8d6f069213a42ba86531ea23d049f3810901c20d7a329cd550aea13a469a8ca10692103c4d689f3123625b48838d47134a263c4dc84cd0cb6194c36548ab90b65a3c7618849115635646528d851a7215d473487c527a63602455d68f1d8622ac4cc8d330786346a4ccc59d109215d465c8d31193a25b62078e6925861f0c34995c091573b0c3bfcd61197235421b3c8ab06ce49643bf83731d86067c4b68eeb1dae342472c859d081e3a9a4b6c36724b21dfc4238ec3033e266467c8e3d081e26b44e7896c93330d9c3bf899907ba393a4ccc3670efe26641ee8e3093331dfc1b38ec313320f746684999a4b2211c4cc83e117f926f62d592c893330dcc20789f3131e33dc995436786ce22ae692842d035e44e428482e504c24c22284c0e1067653521b3c77f108e3b0c0cf83670a1222ac6f68cfb1d5238fc2ba8b00915722ac1ee8e52915722ac1ee8cd4915722ac1f08c009157167443f862b11551426423819f1dde3b746888e5f081e0f1c60c8df286cf1dfc4378ec3033e21f41b3899919e2211c1b98ccd0a1218ac4de8b2b19d638bc8b0840f078e26b44fa8dc313ca260c52796591d223ac24dec9bd07ba333a4dec575068e26f41f08bfa93330d9c3bf8ec3033e266450683dd1c5528360cf8a0d07ba332a506c347141a0f845fb4a0d8aea21f44dec847137926661b3877f168a26641ee8cc8933318ac274859d0aea26643498b0f141a0f2c6574a0d89d218ac2ba965507be0dcc6668509141a2ebc8b08dac968b1dfc5a283dd07c22fd25a2c77f06ce3b0c65c83e117e63b0c2ba877f10fa211c580c349137b103c3b4910686cf1dfc1b983671caa0f1c6f296350872596443695de86cf21f43bf884706e633342848ec3033e0d9c7558b4519fa13a48b089f3131e4a9c76795910b324acc0d096391baa0f3461743678efe0d9c66b83df17650d9e1b38c031d861dfc315859d10fa22ae42383731bed0d9e3bf862b06e633342848ec307b62c048b083672c025964ac885ff2ccd0d9e1b98dad06cd1dfe0cf877f183a349421689bd034244e477d8ef91dda3aeca2882c709d226544df92b911561f0c5d68ef4983b1dfc0cf8c47077630746f48c3f078a396260ec3bb183a377c61c83c51c9d311e92c83731d86343476d8e5d1092103c4f9898f19ee514260ed4631cb60eec60e8bfd07862f7a60ec4e91cae0d6c60e8cd106961634670857324e530762748e5706b60d1c1ed8e230ae61634939477f8efe0dcc666819f137a30ec75b8ed51de618b42ba8c3b0b1a193c03d8c1d1d1d1e0e09181748eff3b0c0cf877f0f06349421689bd1896068477f8edf1a263b141a3862d0aea5a54774886504b659943e186930ff22ad641b86ca8f0721fc761819f0f063bfc76f8d131d8a39842ba8c4b109218b4afe478386e633340cf83bb0f062ad461683db1c7d2ad655a85751c660f6c60f4ab5956a30041e18be2956b0d6c7618ab519aa0f0c65d4ab58c5a212443f95fd068e163403d8e2500e240423c1ce5f07b631223bfc373199a3b0c0cf877f252a349421681a122720b1c4de8ab50f063ab4611862d0b1a193c03d8e6d0aee307603890388f0726f42169139058e34940d08373199a142427485750f0630c45a38cff22c20d1c60e86211da2564412d85990f864acc3fc88b513293076b2a968b1a0e3b423c1c4e90b3a4cac4c98995131626fc45587830f86226412d889d10c61a4c6238df1265e3b9a55acec709d230747708ab5265530763c287830de61f0c77e8bad90c622624decde716c11dfe0cf877f137a307467f8ccb19d2518c2748bad06b608c41a591c319a6041c12980df0b2530764de819f183a30c41dd8bd907862fda60ec9bd0efe0dcc666819f183a0f6c7214c1da8c60d6c67649bd9d8633cc4de8bab19722ea24dec77f19e6) (ReplayFast.packedGroup 6 0x2f8c1208225248e225c6f987e90ac615746f78eeb00da1b9c33b86131bc623ec6e987410c8622346ed8dbb1bea1e8442a8f3c91f7167409885b911f64552775cdef0d0a1a1c3708dd31b9221dc3d48df50c6658ac3ad91989dd310f444c889b08b2373e22b8c33866a4f0a21ec4350866038a08dc11b107a2b4c567843d0d0a3ba435486b50d663bac1238c33038a07d47798dcf01c53bce2198899066a4f02775c43d1dd6349a774c11b107a59941c18aef1a4e10f434282471dd21ba221ec11b107a10f4b328383003a055221ecdd31a4e046c34986a90d5e378c6ed81530d12091c0aa859d009e07d421e8be29ddf1aa43754eed8aba225a775c3850236210c342814f00ae174c774c64307ae37d2773c22f0d993b8e18b8315069a0baa76ec0a32a613b6672c835c8efb022c044877c9daf0224047853c896f452c81184b720853b466bf8da29d9f20ec41e81289d9b28f458283d115553b261ef83d314253b1e37c84870e313b160c6817b1f513b0676086350c722882760ca310c762c5a75fc84110720eca3a3c7471089231e12388c69b1f1edc37b893f1b1d3aee2ab858e9d73090c22e47dd8df609e438d426f84de0baa3e9c7d30fba0baa75bc21103893ac602b81549c6f1bec71b4eaf8192036c2c74eab8b5611e2722c86d1c8930166028deb87ba37aa6d2c2831b49361ea7c8d869cc307e40fa81411cc13aa61b892fc8fb31f6472c881685fb0b3c17e4c99880a3262753c6a523ad3a4602a828482774c0c09d4e7f8f6e51e2734c4870b4a1762733c7d30f3127c643489f09cc3022c01a4d8f9bbe363a72fc08b011a100271bc7b71c6d3976aba82e28efb031c068877c9c77023c71d4e5b9cb6495c85982f323f9396e72d82ef05f242b272dd09d05e247ca676c0c701a60d62670c1b519c11c36676870c9c9f03847274e59865e0cd43cc4e57865e0b8a1ddc0cb0775395610c81729ca703749ef4e4f819e0d62726c26105d1392e1e48d2b87aa34aa720d36d032605fc7d94e3f8432047c0b84e3d843607124a8c02f12a138ee23480349c2711a4a9a85029b5b36b4702862f1c2536b63158dac9b1f2bf43db86f71b1e38de00e80332b5538d60b28009129d38ce08681649c630ce41754e2f8ef60b4a715c4750a05387e2ec8df790860e3a515c3b50762087c0b949bd9456368c4de4df19096547a6f6c33d052d37ae1eb83e1177537a62b284aa9bcf410c93b82a924a137962f08ab29bbf1bdc3db8afd0f3a09846c74a2b86e228aa6ebd01124d612e493744b7896e40aa0d8c1b10ce9360640d8d81102936969648d891b4926e64358d7f10891e064dc87809bab119c6c44dd18f6e0ba46c78afc9b875a14b304d7d9afa0f3c7264dafaae60f7469a4dad8c6a37fa6d4c3b5024621126d2c141071d368e43689f09b43534438d4d8f8f3a1f641714d8d828200d26c4c37506ee00d26bfc37b1afd361606f84aa8bf717ec2f888449a1716a4685496d92da4d7a6c0c55d0b1d35fe1be80349af7156c2c74d779f6e17848164d75867e0a5a6b2cd65181218e47394d658c6618ac6074a258ae21b421b3cd89144a0d9c76d4d61923a0e441ba80349a07163c40b4cfd9a0633f26adc57109c1356643685ad06fa21126abc0ad29b135566d483c917f91dfea82877e919b01844664cab80ae12440aa837108d9301665583cf07aa30126a4cd4907860f6c5f34d499b5e0f246024d13a02e0b1416082af1fd9343e4308d0e9a23046c08e88449a1f0df41d84135909204d223ec68f08f9342e34186729a13094c0f84d07823207d2681c3cf07ae397267ecd8f07ba34ea668c57119a133ee7a1910699f308fc07180a3158533862d8867499af1ea48cc4cd38aee594c7334cd188fe18a49414a95952a564a215cd430696365a214c429085524562d785049213338466b463199a63344318861b1d0913d629d890909ea245267bcbc10c76351a612c62f0c763092679ccf30c5e186473e4cf39d92188c7384cf18c2e18c45e14ce199c230d430b8c1299db21a43a74ce18c62186c7414cd79d9a30b43128e7699a73b4461886251cf5334660b8617186d22868b78fab097e45aa303c60d1142181a667ce1f1b3e057c5f94ccb87be34fa664c1b70cf132e629686ee995f5874ac44cab9a860f6c5e74ca5ab0a3652651c83d10ed328637386ef0d6608fa64fc4670959311e00c81551c5930e6216909a906736844f9443d834210f4a6f46cf8b3621640af86cf0bce06844c481f312fa20ca21ed3410cb106be21e81af07f930ce123961a983b10ecb3783fa9833161c2bf80e2975f1a342ea4bad90d221145b1c6ff284d2d16b068034965706dc1fe4b0f89061762580c6931b452ab62d586ff2be528363ed8a6b102a52c440949af931e541a4ccc6bd112d25b64c389e28d9f21640af86cf0cb123e631f887891d7542437886c091571a34b22472d8de6215c3e28725851a1cb2378d34b0ad25422367d6210bcd197601985b28c2b10ec9a5833b2271146634681b729250d7e5b18518802b268400a4275867e2ca20cfc19f04ea0d7c0db86150cba37446b4465d8c2a0d7c13a819f0d9e1bc43418ac91ade06dc6a496391a4a526c68e8d351aca482444688590cba1a4c392861d1a8d1c966aa857519420d242078d6d10fa1e9c6eb86cb103e269c4d4898b116a)))) (q (q (ReplayFast.packedGroup 6 0x2b3c35980e3131a372423f888d0f4257924c6d6631bc61a4c42480a509ea1e8499a81a11b65077e3f588050c86374c228830903b21bac35496630c82376c2cd88490c262f8c09885b9130a25fc48081df0122263427a8c1d8f4227e24c6cdc90132209e8d88cba83b31fac40286411bb6190c6e9859b1b76184c2288be3061219f434486870da616dc6f18c6f1b92518c4c281310452104423f890103b2077c413865521f6472c4a5c057263e0542413d1dd0a224762402c45117c60c245698acf0dde1bb433e86850d121a1c34986af0d6a1acc6f18dd318de37246ed80e30b3e186c09885b912f626144c789010cb2195c0d081a51b3a20146d582290822476c28881de900b10b422d83511a491fae42d845117c60c2406e84df0d521abc6f18ddb104e225419a87eb0dde1a244a58d9d08b620146d547eb904e1fac6f784df0d5e376c3548de30b3e1a4c22886130c8636ec6e98ef513124d7a413c0e1019a2f8c5698acf269610f460e48058d0a1a246e98c6f0c3608a447d44df90b6225c1a0950888a31144402885b09be37242c3857f15a62b3c21e909d2a1120165f184df1b9236ec4138ddb0b0a37cc2c3857f0ad60c245698acf1bea1d9c4c689eb116a35dc3fe8343100a10f422d4d7789be37243439360904f137c6e485870afe1a1c5f1830915a62b3c84d9459087a1904402cefd1b55137e2b584df1b7620146f9882706d237d2413c7a928061f0c5f187670c761fd44e789d112fa279c7a295610e82209c9d48dd2900b2b4c77584df2806426c4328be3159e162c402843d1b563bf443cc64110f1137e775850d15a62b3c6ed90170b1636ec26f8245100a1f6c35a8def095e125c5b08be31bb636ec31283091bea3cf4948929323a6192c8138e3f22ee06040bd8d772546447a813d293235e51746f185070caa4a2a80bc4df0f8637cc3d48ddb1dd614342b58be31b76164480b80cd1bea1fb442d90270c86374c6e08981116a534c3fa502797c637cc3d487c31b76405c9778df4a02f1d9c3fa937d131b2144313887089bf36ec26f8df3202e409c3b38df489bf2f8c7758ad3159e162c8228df509be1b644c644df959e2b4c5f18eeb208a37d42c584df0d6a2636856889c89bf36ec1848be31dd6500c6ed8625208a37d479e88510ad605dc859889d115a1a4c3548def095e378c24b859f23a245d42f28181131a258c26f50b38b162f8c7758ad3159e42b621e894ca13b1b6443b5017a02e4116ae086d925c9409e5f194032b821ad40bb86d91bb63bac28683091b76189481387231bb636ec2c884af092e040c8e8902b030245d2813d5c10db22f8ca0186b502ee143477586a90a0e378c5698acf269652c46ed8ad1159a36ec2c880e5020601c49a49045202640c40ae832109ca443446b50179be61ea42b58df52806376c4288be30c4e21c44f588b50ffa0d0c184845d12993bae2b58be30d6615742c185572806225cae08a591b7637cc6ed883b109a37d46f786250ece125c77589e513d6278c4be8963130e3d1426f86731bc6167c0c385e89ea3218c3f588989e8b19f43428de3276a374a7a1c10908b93d0653587db115a1dbca5888149e7b2b4c56787590ec237bc3db8a0d941a22b277dc05709213be61bb838e9def072428791da9deb0c244be89910b6e1bac34986a91bc64a0432b847b08fe138ca428dc88b6f1a1c2db847f1b913bae43893650ece37bc5358df286130c245f14cd7820e4ef2184c309183b0f6c6d5494d87be36aa184c309129a3bac44d494d86122b4c56786b3129a36ac1248ee8929b3cf436d830910ed252e44c833b183a0ffc09281be916f1edc40b44519b560f6c5f14415849210f2184c85b1bea0c2477d8daa86133bac4328ddb10b637d45f18627048e31bc120824910c637bc41e845115a62b3c18486930d521acc6f1966301c6167c20a95ef1be510564238a4f111a27943d08991135a196420581a107fa3672184c8651bb6216c6fa8be30c4e091c63782410492218c6f7884d107a20ec228822515a62b3c44e82451be61d6c52789e5111a1e8445b94b30ce6598c8cc8ef5082e10546ce8cbb1a4e538c18481bf02320e4245bc85b1bea211c41e87a107f63674444c881081626b2122c7df0489114634286890dae374c63784511dee2f8c09888892136226c44e95091bb6213443187df1bea1864a4c8def1be61d6c45b48899dd611463428dd310921a1c6e4868918de19f4b3186d70dc6222c1128dab08223d0420c8ef91296491c6f987a9111225341a5845092971064426889110c6219442d8def1bb637d430c8cd71be6205c40983430eb2252c2284f418dae36aca848f3d9bea3bee1ef8be29df3222c37186d70cfa598c3428dd30d0e372477b868918de36ac2088ad3159e4f445f18ef911221b8477d4efd87be37d277dc3df10ee37d277cd4032b82225c52c88171bb637d44268def1be6186c66bc75b19ad3bde3448c6f0d0a374c33e8de30dae08945698acf0492090421e80e317c6426c44e833b1bb653b430d88fb1b393bae1238c6f17c609241128ad3159e10b421e8d9d0d663bac41d884d10c6219442d8def1bb637d477ac6270816220477a8dd3026223eca4c8de3130a19f433a89012b913bd6342888d1b761e84313876123313bae1238c6f085a36742058881159e2b4c124843d0d66) (q (ReplayFast.packedGroup 6 0x266e0748181047230dc4839397079605a20b2c1d722c2530c277822501d207b49e481c70396074c22286c31f223e0472a821b1efe07fc8b586d91f3215442f091350472241c48193971336059434f810b0ca206fa8b5c68522d545de2ad8f1308b945ae37483b70ba944f67c882c5223d44de7cf913d098644da789c88d0a5a3c4a4f9c9f322c3075c903852d0d0a08942e786e90ab61174789ce0f02121642781c03700e527ce342888d03ae07b4a61852d13e61efc7814f118196037c2c84f03980e02645d44bed824605e249ac5572cb9075e342888d0f7e07b411286850dde173c31e864303ae27cc244893493e7072c0e99134926b308c04c8bb483af1a1444682250d0a1bbc2e7863d0c261baca4481ed03ad20a687190e7097e3e021f5c45904461acc2188a17142a57145f241d7844a074c0e591351e06116420c87a1108e075c4f99161126a20a4429885107d62f6c2138bec9e0721fc7898f111e0612fc28a8c0ca2c3089422c84190396074c89a87a1108e075c4f99199126a0f5c8b0916f22d6586c5dc516f86d60faa8b5c717072545861eb822508b210640e581d3226a075c8b0935d26aa0e3c5e8836507d545860e581d3226a1db45de5135832e42cc72a8f80a21b0b8c7c450fb843a06f2864c22102ed3b160c790b2983b30747628f8aa18743040c08f80a167089485a90c2a15b0214041907aa08b043482241ed844a07b484ec10108b941160ff817b03a600fc09dc13b0471409e081807ca02f1bd43b8871aa007099c19b82949e8b5a0410981f29cab047c72a4f3d8abe11bc2584f1f86e201541c74b738f622dca77ec7bb06213bd633e86a90ce93bbe08b81749dd70cfc14d4ea7843e05da733c6a72b1a19ca214c4292a6644e26fac3430ff937be33f949a8af7150c2bd4de3ab760e32677c3731089336e6f18cb319b60f2c67a4cdba68a33bc3b28cda9bc7378c67a87592145378e3b18cef10d61d6443a8cf50eda336a23bc83f0cea19e423b8dc69bb7219444b86b70ac2140a6e9c843107a182a6e2d32d08ad36ae345853e8faf54d43eb87969b3b10bc22a496592ca21c26bbc0591c75349635b8d0a99f32204115840b247d338610881bc99931ee43e0835a997709ac14c48e18e7e4b4a46dc28526aa4cb209ec8e111b604f2471c10300c6088c4714c6f8a96119424d4c4f841a520260ec18d030243225b9c6f70f312da63ea881496af1f543cc4b318b9a2b2257dc67f28a5257e4be895e94eb20f441d81b7200629d2569c85b16052a6e1b58a9a95a306949eb4acfa276067a566c2252c352b163d8888c958712e49424ab38cfe2232502d43710e127662f081d893271f5457e498d8f760d4c40a494d90d641b248bc91703d22da248bc3dd07962bec7868ac490431ed441048cb867609b45b348bb8e9235d243cc54516e5209e1038916900b217c43c47eb8f5e399a23ec0ad08f91f763418cc88f4b57ac62747418f825492351c7bd166116de33e8ea68a731a0c67045378f7e1f72228c67f23790dbe342874086db00cc912430980ba4e4a113c2011195077e43e8b5683bb14e44458536807b132c01e807283b306045b984bf2616275400880031175046e0418ab2812f0d441a680e2802b0c242288515002a025c6ce840b080a10246378dab19761a24502888d0d6a1acc5618827061e10cc22d40978612114428a8de303b237d45f181df18de1a2450286ef0d261abc3098ddb0b3e025c6e983d91a4e0dcc6e2888d1326482432c81a103b9025e18484510a2a378c0ef8c6f140a1abc6ed859f0d121bbc30986b30d6a1a4c00a81d91bea2f8c6dd8097132619640d081f30296349c206811a83bf0054184841103bd005618481d91bea00545f183df03bf586c6d541dd83e607d4027927107be3c7c6d5411b9b56046c98d4015861211440ec8df517c6367400a8dd30d0a1d0437586ef1bb61ad435986131b76025c4408847183a223204bc85115a62b3c4f383df2ac236acae28df2802b367418484510a2a378c0ec8df517c61b0c5688acd0c6616740ef8ddb21361abc20c86eb140a1a1c6378dc9026223ec11381a51b7616e423f897b130a54f44c7893512021394273865907d60774351836f06da025c00a45158cfa3bba0efc1d91bea2f8c4a68d9d03be1a4c2cd8be303b237d43198881108e0c2428a85b9025604c4637868903e622340d087a11b65145634986511b3a0c244bd8983131e19640d081a518de116418486b30d6a367444081d91bea211c5698acf086633e44a187a513e9077e2cd81d91bea2f8c3198881108e114418486eb140a1a1c6378dc9026206942dc897b130a260c4c7890113b2077428a89f483b311445f1830910b61fac40286130c8619046dd8dd31bb6166c0ec8dab03be26343758a052cca542433e86870b6e31bc6ce8419086a378c6e4897b130a04c40d281c108fe263c49a890113b207741f5851106ca439c8d680570459263622887eb100a184c6dd86431ba619046ed859b1dea2624349935f299e37ba0efc1d91b5611443f5830903be1bac35486b50d66586c413cad3159e3674205840918de33e465d41df83b236ac3f5880510b61a243698c6f2cca102c6ce41d983b2077c207882683bf2f8c4c68c6f0452077a4c6c7eb100a190c6e984510612076437586a91bc636ec3098ad30d6a) (ReplayFast.packedGroup 6 0xcf49bc829504d20e32780c33d16513b46331888c990311d4335850a98670ec41da821f1b52290c0b94b3f885a115a17ec40905f9266e4cd8b3f16c12d2e3df871a967f1dc44cdc99b188528c6265926c94131a2c24485d293e73b4401a49d58fb61dbc3db8f411025266e518891707960f745ef8bfd12cb10c450194cd08b2115c486c5691865242e3f195c08d7f219435f889a920b15a42b088d891bb16a47154209840a07f4104914e918b016c02e80611f5920a610281fd1f411fae3f592050a9248023f5c5450aa648422f5c88b03e9178eae094b1269506fe33e8689037d13be4458312860b0c141ad44e7969a166c99e44e58f6a0b741ff83fb1082049490f879c898321244258bc0892b1bf43f5441d8f7a1c821f5c68d0bb10eae0e981c920f10e8e19e829486031fb42b4889a85970cec17542c98ab212ba11dc43d113508de37381070dd107b642489ac83af075c0e781c9211d075e83f81d32311066e0cd905a8323064482841aba0c243a40e590fe833743e40e590e2832343640e590ee831b1dec58f416581d2074c8a394a1047504fe18080e2827700ec03941138306065c0cd8fb2821f00bc0a74041844a010434285cf0dde45dc374409b84da0b8a020c041031e026a04ec21b07ee01b204dc0e903da059404888c7008200fc2da86c3088a411404d809d04762e7c48388dd07ae04fa04ec2252986111434286c30b6a190c9ad86e922d643247cf8fb303fa043c0c8813a813716d4361844501d20104822803f044a07b404888c729860594342818d0476241c45e88dd1e062cfc09f83d7173e190c377935b0dd245ac27790c9226d010611281ed29860594342809d0dde190c08980410122231c0cb81ab044a1bbc30986eb0d262e545cf876d10a2026c4f18987111a17ac38884bf225506ae11286eb0dde52240c08b9f0eda2234388912b097e447a04dd56107960faa020c68503da0594a618225013a1bbc08986eb0d8601040d58f7e80833e54a448f91097a3e6c2a2806101d202042228e5521924f8441495af005e042c0fe8237120a240c9c588c5129e069c0eb809b008242420ebc31905da0b2c88641ab8d0a07b40b294c3044a02740898091118e06ac0eb84891721075e04888c7141628247ca86eb0a1a14442b98f93173a15845a586ab2b8906ae0ad90b28227089437586ef0122231c22286c3171e065c7ca90b329123e442a280e91caa4f847c0810b03fa08dc482890d271625e40d485790ca214342888f930ac22d2a04ec1ed02ca0244463809d0226065c5c74113844a044c36c89f31f2e3dfc0c28b8e8227530c34286e91f32190c2e084ef19023e442f08f7f1caa3e04a2e93c51f1a320a04ec22503da024446394c302ca1a14361809d034239548b586130c861b6408991af227a3dfc7cc85e1226a2e52089ce5509de15ac23d8f91219644740c08b95173e1db42f18964813b530c27780e903da024446381650102111436181d703fa08dc483890512064e2c46281131f2200dc04e809b0356517488e92cf133644620d5c2ed0a1a016c0fe86850db2156c4f985d51f7e446c8658e2b03324c4c0889119172e0f9427384e5114e253c12b82c906320b8c8844113888a03a40b286c303da530c0eb81fd046e241446289672716024446383ab08320e8c08986d913e6430a089cf0128ba3e6496785511f26119432a84f3035206ac001811327d6026a1d1c3ab088a03a40b286c30d0a07b4a61822503ae07f411b8905118a4e2c48393970122231c01b809d01361074374945d0c864b3c24a84c10746087c7c48173021606a2260d0d31336433224ac7ad098a130c98981111e0e0604440840913aa21648cc8b9e883b03a40b284450d8608dc48288c5006e0274286809b0986242c4cf81ed044a024446394c30d0a1b642ad89f30baa3efca478f131c562e545cb9111112a448c1a38495092e13a43e4912e8757018422280e902ca1b0c0f694c303ae07f411b89052716240c04888c701023e7426083ab0db23efc96790c30986445489190d10a964c4c783841d129d430e7cb8f7f030a177c5ca44c1a18604440d48651259e3e2436c90d51f2e13047cd50d58986131489650c39efe131486a4f9d888a03a40b286c303da530c0eb81fd046e24149c589f328ba0eac9678f890352042c50181749f133e242628f991f1b19547c94f89a262195489349f3a9861a1436c82210baa169c0b943ab80c2111407481650d8607f411b8905118a240c0f6808128ba4b3c4f98f99224a00dc2a5809b0756253a4f9c061088a03a40fe8237120602042a8894f063227cc7c68329065a0c947c38f9d1f1243061338739052d27ce22280e903fa08dc48288c5006e026c1d5c2ed0755266e32a8197172d0eae18c8225123e11520ebc4ef0122231c1128f8121c6130c26290e921da1b6487581d7074611620ebd0c3218217845ca4165844a071c0e581d303ae27cc8b094c309de05941d5916b21d2130c87143ab82ca075c4f99161298613bc0f693c90396074c22286850d86190c36c91a521c643ac262820321da0e8c86085e113350e8e10f8ea702e60e9c1d183ab0e1236a28d2c1d31caa46948d7c20303fe434a8d2c1d3227b395427791b9235e46948de84c5227946f689885e1223d46e672a84ef088a266c8d7d0cb098a43548d2c7111119))) (q (ReplayFast.packedGroup 6 0xb3c885818f23810f667d782f10112022c87883d90f421c9c5a18b3315da29dc0988099034a412a393cfaf0e4e13a466d4639952629045468aa309d20f621f6cb6b05e204fc43780890052006404583ed0f7220945098a41029e2a5c31c8aa70355209609f88250eda2c4a412c13f07da20947608faf0f720bc4437808b147228845248adf045606948c88aa785ee193a51cc76d027d06ae84381aa904b04fc3b68b168f4328b451184e9291628d21ecc08f0112022ca1783d9231a074c84143d9811e0224045942f21c90bde34584891dad0bc617882f70f4204fc41283d9147120963b4813e8f4304fc3b48aa68a7704fc0458af885ef0bc4112813f108e03440638af704a6531417b8b3d025a011c5b58a971426297c541863908122b6c41242f781a2031c57b8253049a531404780890f421d9c347853b05ee3b5a5b5c3d7027d2be6ad7918695ef1d643db8af7298a2dac57c804696d7596c2298b49a5ba206a57cc7b725ae280a57bc2f1027e28767648a1d07b22a1a3b3d44324ba336a178c0d1018e2d24129824b0d122b2417880d1018e2d2412582530d1238b40a5948b00fe50440958b6b110204fc4238767143a2be457b8a670c66167420486608ecf04fc1ef8a390ece28825b5cfaf027e2b741ef8a1896930efc9ae8b4915922c1247fc8ff22a92d2606880c7005200640f5824d0d0a0542582c13f0ed20f8451c43bf9f5e0b32178c0c705e20344a65824c85e31d64a65808b011e1a0c33c8843107e20ec0688029289605cc06980c7005a00ac1298e5f21a20a54b2081a2827f0344063808f0052022c09f82f120022dac1df8b5f151e2e0c5828b49049a1a0ca258679188e05cc41d88431f5e01fc02390d188620eca5a4ca3d151e2d24316808901162d040f890d1045629725a0ca8f004202240168029003200ac5a04b05947a2dac5478b490c5a034401080c7011200b4014801900562c14129823121a22d060a88b4102a94346044808b03e243fc0988a5c97072a3c047808b0c9217bc2f9867a96831a0c7304adb8d26280a1dfd0011682297451e82f116d60efc5798adb170601fc53e804726ba482c095814b04e62d24a568981124e522c5bf87a705820bf25c1cb6b10fe28f406880c70112022c58282530efa10140f8868d0d1e04ac5a48b37109252b44c189f500fe497256dd001155640041ea8a3c877f28f47d78aab21a20efc56d4b41a0022e0c8008a3d05e22dac11580d1018e071c12690e9027e0224046802b011613a459b8b41230a1dec8ca90d51f5e2bcc1678a7d0f820c4c18a94211f7222ec1589182a1ab071c51e80290032022c555814f025e435a5a0ca3d16d608ac06880c7038e0934874865101aa00a400c8655034a2bcc7d78aab029e04bc88086c10be62d0486a90fea1d3071c047808900520064045918d034a50bc5798faf029d400609f802d00520064015934516b50bc609f80d5005a1d64178880509510bc609f900121120bc2869c6851591422606a802d0fb6500c2545001827e00b400c802b00522d6a491c83d10821d323c0c2fd059e1e044914b83a9162dfa5bcc089011a51b2262c759098a472216ac0d501a22a3c321863f0d8104fe16280c700324b7c16a813f0eb200ac06982971a252a563de89e8924b2b941678b588e4f0b3c57284e915c10be62188456827f04fc3ac90a3027e0b5417c8727160a031c069835900fe434a458c1cf21111c9e16a8b7929162dfc01580d3052e04fc0638019011a022cad794c515e629f416792df0e4d0be63ac90a311610b5609f875905aa428c178cb830ed62c9216ac13f0eb20b541a1948b01a6031c00c802b01161edcafa89dd08f609cc1788359050a428cad7837116fe29f4579838f0f4e0bf40958925111a45944bf85c70b3216ec5a442f1827e01fca628ecd0eb221ac43a42d585aa022404682f10f6e2774189948b00320234015828523e23ebc5bf8af314fa0b3c1608ffe85e30b54a45808d21a243a4ada8b7f17062bcc53e8347059e3ffa09fc75905f2035406980d10042031c09f82f085f30be43ac8a9521d51c9e80087271fd543ae06980c700320234015808b06ba0d643db81a31f5e100414288410e352a5654a81a3167b10b4b2d4a9580fe56d454a48b191622e0a17cd0eb05f243b4216875921da3ebc5b0944083372cf40cd50e98112023487450ed81a603440d1844285f3034c0158759052a0bc64318f3685df0be41788f6b05de3dc2178c2f105e63f6a875c75916c250fc044808d2cb6011c874c7bf0625438e06980d1008e110a86ac62d1691434e1e78aaaa1a30de472f4ffd9fd61dec7fe4faf811a022c7d74f6f93f6504c59042f99ede3f6417c8ffe9f9b060c7e648358f7a20d21c1c031070543363de8718a1971bd48018756a1871a2c24491a90d4542ce431960a89ef13dc3538672a1231efc2479522a11f03ec058507f8df609e435150798d6e51ba822c6c7040608e27dfcbb717b204dc5c44f9da98a011a7cdc66f25e13e5e889819e987b266c61e462f8c5e18cc5de4f93848e1ba27c6ce73026e3212635c6bd248d215e64a813318d51c9642b87248bc71dd43db947f0bc620527c4ceeb299220527a0c2170422538a6e7c42d0de254246e7934a876f0fe41db966a9b9f373cb0d4f138eae3c041d088449e0f19ec2b786109e07) (q (ReplayFast.packedGroup 6 0x25644a28422968715b42554b4186824fc42b3802d01c5299e5338590967b082c02e839d00164e949d88911001e0a3a005c009001642aa58ec31906620ccc828905704ba0e74352c28f11ca2c722aad06701c203342a485530aaa153c82f905b20c641742528b3d0dfa12549ab86a50b292cf635b931696674b7c7b2420183fe0804597d049074e415a15bc73920ca033c06580cd018e2cbc7b28aed056e4152597c739057a4192596c5e1164f22548314b1782023d94084905f019a0ab48288b27162e0a5a593c1011eca0ab482880cd165a416c5938296965b041482681011eca06040ff808500b6042482f80e5097e07642f0813b20c622e445e894f15ba0c9c5499056964f00cc06784aa962f150c2a2854720ba416c83186031e792c16824818702d12bfe1ca83a7163a412257cc2ad20a12bde3bc82ea94af040c9cd8a5692ef25dc4b993971c692bb6031810101c529de1ca83a714ee4122573c3e515cb071c0de4ae384020c7c4a74ae1889208040428325018a22a44a281c728ae107c82583e503792b76042832527492b6e18e832320aa503c8294abd8aa2154c5499062955f0afc162905526664192553c46d25fd2a3602f8a8d20a92a5e1108172952722548334a8d85664edc8274a8786320c6c18e832120a641448609066950712cc5b2905894e74be4a7b4a6d8aa229b48314921a7b63d92482d3db20991f4e02f90548f9312fc2598f65289e4162334c33b0ac61e4ca5985050a0e00cc334913b05c91e365bd92de85a70c9c16989210f9510dea00900300ce0cbc1d384370f1a412221bc8e7133e400ca00872304ce0cdc065843704460d84a8690630fde1f4c3bc90670aaa1f223c6c78d10d60e545398361120a086c10a904b209a29de0c1938c920b502c482924694e70e542178453084e41348e281ff03064c1c0b14a71853e413c15493b71ec924d6290893494db152c2a2905d20be023c4714a678a424162532c2bf1ec9298e15a904e94bf4b447b24a578542413a529d4190c21276e3dc89da9483038c12292470ab6205a31dc63b204612fc941463b896612e481c463590fa29021b3c3671aca3b4c31d8635185129461c6935d00aa0542525c40d0812103c69645f78bee17bc42246038bfa180c1354a47948e3f4c0c3914c948f06748634a4581da4eca209ce4318f604dc6a141b18d0606c2206c40d0826101c65f4a4190fe220470c4a3fa12e2fa42068bb89473065c0c39144931f263c890851320bd263e28b850f20b9260e0c081689177159c45d8749006612c2492c6b3248d15ee287857b0ef625d44b384f0904b0e544fe457b8a1e15ea3d0d40127ea0c523b3c2950e9d1c9e208951c8ca7194c8f682c51fad194e15c82bb1ff518e65cc8c8f0266319229dcb53213e3f52298c125037913b685a8ec5216d106e25f84b320490fc637a87db10c642243a643ed8b4257ca17bc14b0d1a38b2178c5750da1077e2cd86190b7100860108b04827f1ef417b412d8b3a04c42dc402185e2022404581df03e22d041f8802129162d62010c13f03be006417880890056008401683ed1cc21a241f894e50d1e3ebc096808b03e2052c0958847291601fc5768b43146a1d9c53b840909d90fc60ef801905e202240158021005a0fb4730868f0d12022c0f8814b1f5e2d04095813f108e01fc1f88ae314322b945738ae114ca1674a5684e912f6260c4c786530cae0f3456e869314062aba1f8c1df00320bc4044802b004200b41f68e610d1e01fc3b386891f5e04b404581f102962d04095813f108e0fc45388cdb141e29cc53684e9295a16744bd8983131e27d432b83cd080a1a4c5318a0314cd0fc60ef801905e202240158021005a0fb4730868f00fe1d9c3448faf025a022c0f8814b168204ac09f88470812106c1f88a23164e13b4597441b87c228b21f8c2cf0812077c00c82f1011200ac010802d07da3984347807f0ece3ebc096813f108e0fc4178808903be00640158021005a0fb4730868f0d12022c2f580d5018e1d6495c87c30b1e204a1f6c2f10a62077e1788b6b027e077c5a083ed148243c420d8a87298a297c29d8a83059e522c551441b87be284a1f6c2f103be2d0409f8faf0c720fb4393935d16822a3c43780890116106c57187a11431106e5a080d301a2110c83e8a8f10de0224045841b157a285c3d0d4cb211a18cc32481aa8e4f04fc17881df16820fb41ef8a0a87db18e452383ed21e118e69ae83be87db3ebc56e948b00fe2bfc1678a6687b30b3c3d041df87da2dac17880290032522c0ef814f0c71077e1ec87b729160fb4178813f108e023c0468faf00fe1c9c4128a0b148a292c52b8a3f059e13a420491c121a6294c11881df148e1f0ca6683be904b3ebc178808f0116209466d8a77141e299427481a5231a08ac9038a72904b3ebc178808f0112209449280991472286457684e9212608ac9038ae694730bc4044808b034a0b3c83b8a350456481ca72492595c20b3c59948259f5e023404587a115c2288c0d291850456481c59747a1811e0224046808b013242a483d84e9034a2bb2393cfaf011202345168a51165a29c404c8925211608aca7443d9a9160fb45b582f1005200640a886391f5e01fc1ec8a5114e2249487843d985e22dac1f680190052054431c8faf011e02341ec8a0b148a292c52b8a3f09d2) (ReplayFast.packedGroup 6 0x2f418c831b053a047c09183ad074e415c46580108e8712fc5418f648d430df408f83a707f90c6e3f480bf817a0c64014802f009602fc1759053063641545768f65052e1a7e39c8329858a419205fc0290632008c05e8031003600bc72480bf052e0c763a18746817f00c40148023003639241f280bd0632042c01781230b62049c824850b2096417405f87230e92416c1fe8f6f164d02fe14e843916ce57b205ec3190062006c011802900964144194831d0646415c82a9053017a2bb47b280bf1c920fdc34f94650546413a34fd0510652415c1959067164e414419190530656419c3c9905d0ef20ca482b80bf07ee412c1f2831d20aa00a405e802327a241344bb905f0186030408580310d8e195459088f712d22684279869f08ca1774b1f905a817f414418e9055009600a418c80bd15da3d94194905700464f4482680e312ee417c19190530656419c06180bb006200bc175932d0f220d44221837d1b4622544ba87e320c6048c58b904913b2416a05ed0510656419c2b1905d0ace416c232856920c6008c4bb905f0646414c18e90550652415c06180c1017e02f418c810b005e1f9417282eb06060f941fb904f2096096432a8b2111e223dc45389a100761a847b286c7120925de19590670096157456d497591221e444224973912e20e43cb48bb8ef6414a452c37b2bee5832352c32b0bc21ca4352454f8a92154c2a7905f20b6417404789de864b0afc82a4011864a414a003c20b00ba03c40c08007124222e445e938911be260c0b185dd0012004445290671176416c2a289cb15ba1c8c5b5492181e200f482c846d00e612fc26b84d520b6419483093330e7e17dc2564007841601740788001000e000c01d8163209e23a49cb93f512ba1c8c4e5905b0e92419c452c549065a4e92412c729093901f6084807c8fe30cd49de46c981da0664039457d95f23d920bcc55300c20c9c0428179041e080c82b904d0afa0ccc025939882f3154c19380850d921fc439481788fe3021419385530d92018407888d5115e235c4ae84bf009631ec24f90490bba3194828882502ed1b2603080f111ae257425f804b0e4631ec24f90490bba05cc0bb837d024645922bec44501e2114c8268203114a2dea231c33106ba15142b082a520ba4ffc4ad899f08c6414c193877b0fa1118e1818c4684af414c12b83271c5d0a963918a8d1eca046c0bccc6520a1046e54687ce80f3046c00f82a520ca4b4400f807920aa2a1c9ed904d01e611bc82e808708ce416423880310096417c0ee898f0a8615f483086c9098e15e4583897512e6259c4a78ae308c607fc0fe90570ca2412482594970c0a05e4acc8e3c8afb4abc39f82ab854e4142152c11b003e4b840fd411b8aca4f6c8268de9095217742f9860520c2412408d90510e921cfc8339065004215f415282ab20bd0a962a482a48afb012c18c832112410aae0819371273632d2152c1ff00ba03c436487f109a625dc2be411b8aca12a430290490bfa17746f487230096295c82f82ab01e20a9483287370e62419c195811b167a412c82b83f5024a2ce2490caed20a90aae52b905f0a92419c9f89065054b0a94155904f2842415243cc8af15d51f4e224823884334f6c3e740f181e203d415d404b8096414410c87cf855a3d923c6c2a920a114864048594886f09b417542c181be032c2ca40ef81e603bc15dc9212099094639f829680df061c7b2404b8196037421b806f0f1a10dc03782c12092032c96f804b209e0aec159906504a2415221bc0cb086e3d9496f804b209e0acc3e9443799020b0610c8f65030e01ba10cc0cb00f907ee160905482db154c833406f81ba3d9403793e9188d01be53990651eca016c0fd80cb01ba1c8c39c873f0e7a419c82d855300de412410f82190426415c825904d065a020c07688c3119e235482c93ad133e1f3c3f7816d052a400c12b905305a20bb41a3835d20a905b606b80d105260ae41d2816d154e413a037ca7320ca1ce4833873f20b6154c399873d1eca14840379063042e10da290cf6501ba0a5412f8c46886f2d4c826406fa0b61784833872303f6037c065839502d223a4985895d10f227ec63d84a120be417403784b908be0034008830920b20cb419083270a42415c82a90530a0a10bc21b8f12991f4c340b44c81a092084c0cb904c98f7178424f4b539eca311c53990651eca03b406e8b5527d2416c391873920ce154c461871520b129ce1628f64856f0b0c7b241619b4612a2080c26720a6021412f904f2092040419e85e120c6088c12b8723056e29cc5a9905d02c2417c08482b520a92d4e067826704d21c0401990b30cd64d5c6404a73a09e41242f0906304ae00ac012801d01c6156c2b0905f20ba2ccc0b0c46500c200ec9ff88b312aa058445142b784be413c015802516a61d2415b8a7320b52d4e2ee8033162e2cb482d410184ce414c12f904f0bba00cc0158025064e419c08092f920c6178482d8749162f159c2584101864e419c18d9055056e2c5a026c10106620a5c96f804b009a32d2128c3a727b6094495d905e84a3094482c93db209a0e9c82b844904020e5463d873f16a612cc82d4c7b8662507414b4b538e461cfc39c905b20ce1514230832d16a61272632d3f5188f0ae48274b83820a3cd25bdc0f1032e41125b5d40120a52d661cc904896a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c406040c5800a416c03090490216008c014804b01ca03c4071905f0ab6155c83188ed20b901e60178079018a03bc9c39054818b0314030904903fa0cdc19e833120a6415c82a8399030907f603c80be818b001482d80230052012c2a085530aa21514833906320be0cfc4a980e3020602ee1928f6480f3001482d802f01760cf40fe807920aa0a541ca8abd00c2412410280830022042c18482bf03060aea03cc02f278e020c0309049040a004405d833d03fa0174002905b00f2417c2a280c52616042c025839515fe29dc62785df209a418c8308453020a1b6c1294079834202ec19e81fd0106001482d806120920044011802900960424a5887f101c6418c03c85411bca01f48fc845309d907f6391800520b60184824810b004600a4017804b01ca03c407780e320be41542ad8557278e418c82e839511d902ee03081a11d9e00bc05d80ef03f902ee03081a11d9e00bc05d81fda0aa4f1c1be83b281770184824872320ae02ec832873920ce048402e800520b6154c1028011010623544cf818520a6069c1f286a12a19069e002905b00c241240418205021600449d885df20c21784831805d11aa251c467938b044e107c0d3904d088a071ca194185800a416c03090490106081408580112762177c83085e120c6017446a8947119e4e2ca5383e728ae071c11384452866413205dd0570342001482d8061004600a4025875900f20cfc0c285410a8a02ec071418580c200140d0875900f20cfc15b872320920814041905b00ba004408580230052012c46a88d7018a251c4ae930b0242313c831856901c602ec25e849d08ca4174413842520a60f943c9950c80f33b3c491874d107e04a2037c06107364122002c00500c2412403781851eca01e40028395005e1cfc9e39065058641520c2c005072a0184824801b005e4b7c066829500dd04ee0309049004600a4025813a80f300c403c84aa827752c40849057280e0e748284079800a0e540309049005e038414e806f87364142002c0050aca418c03090490a8208342ac905f01e2042c008855f20ba021c18480cf00364b7c03740058036001482f8a5f00f2415401884ab0552414439f82c320c901e6002905f006212ac25480230052012c168810913be1fc4a058554800b00c4255872309520184824801101e204ec83185f320c201e47b287310842062426a905511ce4c2c0fe88af117e41440398005051d01e69ed8079030a4132398c031095204ec83185f300c210849858189117e111c3c6413b81e200c42558723095216b42ee806120920044085820d0a8e4ec4041800b20964144092813a888f03bc01e82c320b2238483241fd805e012c168833103f910860309049021617742f9818902cd0b460309049021600c4168833106660cbc828905720a612a425585dd0e462b5c16bc8e515d50b4603090490022042c01880230052012c07189df15da0394082905f1eca41340c081ff02c60c249858083000222fc8258073024a049c26b873120c907f62a790670e920a5a090c06116b1047e47a894727c609741ce82d1068a515a030c061023e419c19a9055067e0aaa08fc06102424154199832f0662415c8299051023e243c0fe8723072e2baa0fec11f121e01840909055066241441999057065e414c0fe905b072e27f20fec06101c250c208fc11f2096018409090550666415c197905307ce0cc4828825d03fa0384008810b00624eb49c582d7035a1de43bd86510a164172090c06101c2048c0908031005e1d1c828842120b604ec258816f0531108608f904b00c21d1c828833d20ae0cdc82983e703fa03bc04180110e963d9402d8553018a251422384208e970184066949c8e8f0184066820780360aa459941fd80c2038408f904b004600a40fe8207209a415c9ed93d1067a3d943c690548d431de43e843ad95da1f3a193c56120b9086610c904c817b1504085802f0ace15a42b1905b20c6417432a8b2108ca02f218dd05506330aa47b243058f1e223c42242b7804600a402580e501e2038c2ae905e80c301840b0c11b20a10306a108f6480c3047c825808302460484008804b01820e541d683a7108a415c103816120b6018405f831d0dfa419c350950d0aa6414c15b88d5128e515c2228447089241549cc904c856f006c07292df155e3d920b0c0c1074e048409183ad108a05bc0188745162e12c42b2889e82771d143a58844818300bc14a40bd89e60f9457b40bba0be042408182b720a9004605d906700221f8c05e8319017f00bc14b40bb802202f418c802f0f860cb4193832120ae414c82a80bb052a0a5c46c87af0f6a0c1421382e2817702f418c802f052a004419390530f2a0cb482b87c3017e416c05e80c3018202ec18c810b005e0e541be83a70752211482485b1052e1c8c3a6813b151a3d9209dc1871186058c82c930b259e1c5445f905f209e12fc09d40bf802202f405f905d06360584833431b806200bc98a87490f1e0df418d4161863202f40178295017e41742af8011064e414c3ca803106fa058218dcda3162d02fe05e84e3006202fc8338749241902fe00887c315f9004605e8319005e0a5405e801120ce0c9c829950d065a10e482b4011817a0c64085802f017e15742b385690ac6417c82d906320ba0c6c14e83950e86004482485e1189e4c346374011805e) (ReplayFast.packedGroup 6 0x184824801b004601ac82a942320be02e482681d925c23d9205cc05d0016418c0118079209601ac82a942320be004c030904900de41440068011000a416c3948b3d20ae00a49ed93c308a604143e48f650ac2393c1b093e5054641743f7895b209e267c18188bb0f9501ae03782aa80bb004c0379051000a416c0309049002201ac02e90670e522cf482b833305a101ae070801300de41440059063000a416c0309049021602e407880ef20be415409d8335065e05ac833905311ce1ca443c405d802601bc82880612092004408583410676415c829820b073a505a009c06f20a2002c831800520b60184824804b0bba177c830801301e203bc006905f20aa038436c813b066a0cbc360906720a61ca457587550189004e030904900de414400981ff0431004e030904900de41441cd805d20ae002c831801315250176002905b00c24124037905100ba0044085839d023e004c83380bd119e0c24060849900de4144030904900ba042c00d8289114601ac05f40c180c24124008810b061201749d28911274601bc828800503fa416a009c11f00de4144005906300f2412c002905b00c2412402e801100461ca409093a527462444538828f20aa004c12c9423093a413c82f84bf01810486002905b00de414439487c30016418c03c904b0062021404382ff20a641742b0866f0a161e54ab2411f823e4154066806f040e414208fc06f20a2001482d8061209201740088335065e419c8298729010a4dfc57540bf80f63d92037c00b20c601bc19b9053067e419c04280110662415407780612092017419e90570416235c4b480c5129e240c46a894701c2042c02580bf209a112c08f820b0bba1b04361823902be108a062c0792096001482d86510cde280482e40bf80de0cdc829808500220cc482a80ef00c2412402e833d20ae082c46b8969067e419c070800b20c601e4825800520b602fc2ee85df20c21b6c09092f120ba194450040bfa7b63d94037833120aa03bc0309049067a415c105833720a6021419f80e1019a002c831807920960044085804b12ae0624a1a86db036a0bd2037c0c500de001482d80612092042c01781a71eca12fc05f8723093e25649858295072a061c0b340c580de002c83180792096001482d80612092004401785dd0bbe4184062815d034e3d940c0904d0db6048482e8185116503160628f65034f01e482581270062006c0118029005e0a5414b89b90e66419402681fa818b018482485dd00de002c831800d0022042c01780c511a2082c82b800b20c601e48258127024a00bc4498845052e1ccc19441218ac23e6a062c00520b612fc005906300f2412c018804b010e000482e80730ac219bc28188c10d8214344bc86c30af101be0059063001a01e4825800520b6018482480110216008c014802f0096417c477855b209a038c0ff81031eca060403785dd0bbe418436c86c10cde417404388d080df002c83180792096001482d8061209200440858957119a021c25c905d20b219bc967400d804600a402580e501e2038c2ad905e801701e4825869300de00341ca802f0016414419e829d024e049418e8a58801b002c828806f067a0184824820d000a416c2f080792096049c0928011021600bc62788e912ba03149d88085010e0034829905d09420fdc391950d053a1e541d48844818b00bc062406f801641440179057024201bc07790550662031606281858e460a5a037d057000a416c08580612092048462788e912ba4e5c0059051041a178403c904b024a0174008802f27622b74006905309420cdc391829d10ce0eca005c06f14e24154002905b030a419c39481a700c2412410685e10022042c062800b2761069e002905b00c24124085832f0666414c82b839d05ae313a0c2ca7120aa0184824820d000a416c2f0807920960044085804b066a0adc05e93b1030a0e541ce904d20ae114c08284430366092a05ec079209600c40178085010e414c05e905c830b29c482a8335056e0184824820d000a416c2f080110216047e0c18956817b158c3c982eb0376142a03cc0bd0576419c03c90510052012c19a82b7075a0aec833806120920814041800520b6017400885410ac615a42ae88d720ba418c82f895d08ca17843a1849a817b0184824807920a20e6c82a811f00f24144002905b017a415c0c28a6d0631061682a80bd20ae03bc15d906700c241241028083000a416c008810b165a4ec205ec11f01de0aec833807920a2018482482050106001482d805d002200bc02581ad119e23544ff8185034e4e2c4b389470bba17842ef905307ca418c83080bd05d61de43c9905d08ca13cc32886c10db6108c225904c835b001482d80230052012c2a0854501c6417c0818318823f03bc15d906700f241440309049040a001482d810b006203841a0833b20ae414c1ce83e7023e06140d6854b0ca241743f3850a857701e482882bb05a329c482a42bb85a20384002905b00f24144394806120920814085804b065e0ccc829905704ba2c741f3839d0d4a17742ef89fd0576418c830890f01e24e2c82f922703590b46002905b00f24144394806120920b441cd80c485a30184824807920a20e6c15dc00520b6154c0309049040a0044041805d11ae257446a88af00f24144394810b061207f61478a710026096482a849d209e)) (q (ReplayFast.packedGroup 6 0x21246d940118f82355a007c84110720ec2005c7ab0f8a1bcc3c040099c82062c0ce8194800f0d049e7400581f6014405992c5275d000e07a917c80032a347b28af900022a347b2800320ae0c7c19680bd20a9000e00080c3151a3d940018005188d00060049055151a3d941549051001241540008a8d1eca001c53140098002004c5468f650212417c57c800920b62a347b285470a92418c8338749017d002654685450aa6154482f90670016418a003c25f002603345468f65052e001c82a82c320ca2d5439c816d20b5001e00980cd009604242a7905f20ce15143a4905a800b004c066825f052e21ac06480c7151a3d9400283a1154e0afc82c801120a9000600980c9018e2a347b280050002046c828800307420ea415f82b920aa413c12f800f00224162001c05d2092004c07280cd151a3d9414a829b26f2413c15a82bd20aa419408481050e7e417c826905b02020762000c05d2092004c07280cf151a3d9402d90570416001c82a8109020a417c8268181000241441ce82b105464194001904e8003001c82a800120ae2a347b29377209e00ec0098c6500ba4124082904d0302042482f820b01ca016c15e93c72006419413490530e7a2b7445e8920800f00045468f65056a0aa4003904f04be4142003c013019a2a347b282a9052a4142000d05700de4144003800120b20014042905304ce021c82e8013019235dc8278a8d05723d92000c007001200041ca805d2092082c00980e5151a3d9402690550212041482f904d099606049c18072800f0e5402e90490416004c0728a8d1eca016c4a793a512064e5c003805d2092082c00980e5151a3d9402d80050096417c4a48109209a41549d0844b044e412c5738a44800f2a347b280070649003e12f8aa6800f004c0728a8d1eca016c02e904904164e949cb8395000a012c0828c65209a21ac0c093a1000e412c1bc8ae51151000e05c894f274a0c2445c89110006003c01e8073051e416425f872325a6416a05cc0130212417c02e904901ca2a347b2800902c61c549859059117e00f2037c05d050e0eba02ec16100de0e5405c894100260174082904d151a3d941d3820120ae112405d83e5083e0cb405e40bb951a3d94009805d020a413403783a720ae02ec829939d188d02e602e80ed151a3d9408d905118ca21a405c90610be209ac9e3801300ba042482f8105209a03b405c90610bea418c363811b20a2240c0728a8d1eca0e9c0cb82010fa6415a05cc0ed00262a347b2805d02364144632886911720414826810920be039406480c7000a13540cc80b9007a413c82c937704be0e94553405d809a4152009c013009b2a345324013951a3d9482a80f120ca004c08d90510e7e3192009c2a501e2419482d8013009a017440890670b22018403580c106ba14342a98a8d1eca0cbc829888d0a4a14b482e90590ef612e4278940d09390306232846114ce4172035c59100c24b9a026c013009601ac829808d009901ae16380c120ba416c5468f6520be12fc00980f120ca012c08d9051266601aca03879f031a419a085c32f06c10306009804b011e0136a0381608027416c15280f120ca0384060888b023e004c08591f906c2419c82f87ef009a41443b787a0809b0bb42a08a8d1eca0a8c827830320a605e412e804c8027058408f888b0f4203c4832873920ce047c1a982ed054a2a347b2801320be118c52c40138a82038406d80d50096254c2ab90630026417208fc0f101c241941ae8a8d1eca046c8288c470ede4fd2060c0f101c241945468f65018242f41ae8811101a0ae4156904f20a220649fa40c1951a3d94446830d188d013616990630ef60c9a009c465151a3d9400984a112aa25649d6930b128a047c1ca80c1009a2c1208fd3c72006095a026c0c1009a0e9c19690568027178400990488217201c19a836081e32a3453940ef84d60a5a076c005009605ca062c545096651ca060c20d041e2cba05fcc65255e159482a80bf0962177430286032092062422388b911be0a6414b8395067a05a41059056817f4abc83084d501e200cc22f846708de416482e8543280235d482990670fe615ea05dc19701da0e5402d8005009602ec82a833115c2153c05ed067058a0ae4832904f0e724fd205dc343064902e601d86c9209a0ad4082905480fb1bdc38f406f800a012c0b8405d80ba4154832806f0206299203cc46727e101be2ae90550556012c035c33f0e722a2a02ed06500ba01f439c857c80c31644343859480bb017403180670af901763c3804b29160032026c39510220e9caa3940520ad004e002804b294900461988295074e41240c3801120b60a5c391804b0d3e419c2a788c301e203b482f904d08a647e4194401186620944832804d14e5003608487f080173d94005800d009602ec19a8952801b00140158019005a023c010905d20ca152c82d873716b5002e0338af8800b00c4002905b00f2412c0928127001615042a985510a96419c831905d0cde0c14285400b80f2412c03090490022042c01180290096002c831801300ba01ac83380bd0ad2038c006905f1292508c081904d20aa3d940c09214801b01ac833806f20a2002c83180230052003482693db121a0c6a006c05d0016418c0068013000a416c03090490036076405f406b8016418c02e800d002601e4825800520b6) (q (ReplayFast.packedGroup 6 0x1f0c6bc849f094213746af8c19088210d469383c51a7d13763d48dc1130222d4ada87f48943127c04884991b2a19046bc86431ada353c30984651b261284168944d1b22357c3ae8dc108fe26044b1929e89431bac24f8091093236543218d6d1796137ca8484651b262a7c551841527a22ae469f8c6702a604c41a5910e893f11946c98d4f0ae651346af4499996e349c501951a87df4d843fa436b8eee4332048ca9f1546024411b86e90dce0dac69f8a031796349c24c80072b820fba24cd50907df0f346ca436b86d6024437386e9046e2a7c551800707de57046ca43ef95462a7c04882370dd21b9c24f80078aba001a1b5d509113612646ca409188ca364c34286890d0e19f46b68d5f2d1e360c42487a901221bb49728d9506d634fca8a84651b2615ac1e38d2710ce225c3e18a4d28e90dae6338a031a4e0fbc20c842d1a5e4fb41b5945a87df227412c878708b502460488bca83c7426c003940281831a146b6867d0d0e11946c994630a0e365416885631b22500c52786191af102463428d6d0cfa360c2ce868918ce1a1c23281310122518c2838d9505a218cc0608d91109e2812048c6850d12054c6338d6d02621284371822508ca364c3438d5f0f52212433e8d832d1e137404880b10036078c1f794e32a2a55321f7c59d18ce34bc9f681a507de439c28790e489bb1a14344815318ce35b409886e3044a19f46c1859d08ca364c3438d5f0f522124b47898f0b7626144bf890122aa34bcacd8d2709ba34fcb3294e3048230e442d955b1af229bc6ca44dd882227e2250c6e30d0a35b433e8d830b3a11946c986871abe1ea4424968f0d12319c067824901f2141c5e581532a2a04c44c7954a88cb119425090371b29127e24c889688cb2f2c2328d6d0c86127a232cbcb0c2611945358d91140e357c6a7847f094236543208d791b82125c4c0896300e21d9426e449f9b2a127c66544f1878a349a250c423093f1194501948c893b091ca8d449b8d0e571a24cc8672a05119623286d51591119624c86b308ca085c11184590849119624c87b708ca205c54f8aa3266e1092232c465093a184c24c8d950d261aa435787db1b0635e46c8859f0ec6126a232c4991b2a1a4c34286890d0e19f436986d71ada319c6af8d830b3a1abc6bc86190fb636443b1846513ca25f44c88b4d03be585c77b8658893b2a8c54f86ef042e12646ca82450492546a24dc46512da353a24cc369268e35e481b86431ada166c6a786d90c261a4c6c8935f131225f46e08d5f28fe1b4c36c87b7153e2a8c3ba881b0d521ad412280fb09e9122e3b2828d2479119635794db1af1030e061928c88c732a420484171a5e067c633445f8d525702225c771214511263d58d72888f08dc2c886e6884b3294211c3d72a3510862ae8520883f107c4458972883f19dc339806d107620fcb329567113e49ec3cf43f7870e038c35d823a870f1ae41c343e790ce28aa1f2c85f11ba21121d6c3ad0c4630921d6c3ad0c4e18cc73743ad9812186460543a98efe1c1c7398c290c4a3b2a1d3c60d022e181a1ccc75f0e590d7e3ba832c86530ca464e83d517510cde97293e12a1103be1d983b5067a03ba196c7b70e350a7619e829c86532ea490583c919610c9e651838c80fb1ec442185a50b4e4b2403e85c907210b0e5018431058507564cb899113ea26940ea86cc864b10c40b3431f8586226a18ec37113790c6e21682c32cc90c663d8807c86131adcb3243058d6e16a454c42ff93a207664da872481eb03d418441b183b206c217ac5f51ca90b762fa90c885af10f435f824485a71ce477542d190c61acc3f48896858f21544c389b122650b0e22c8457121a226215ec2bd18a6101462842bd881e102463842bb80d2375215bc84920350ad60de81c3043a19ca158d0210a22407a155c09522d90a961528bd507862fca152c3db0792367a151c56d09510a3e00e802f02a10a2619e94b884fb145c289927284d7051c0a08b6284d318e41348131026e2f22134cc2b025e35aa133c53f0d02142c0ee425d8faa533212cc8631135095ea3b889a84a307d402781f2844f015402881f681730b3c05c4219823a55b2107c623092e1cac9b2420b86e23aa45a24207822a09fc0394205881623fa100c27f1ac102ee13f888b017640cc1c841fd8d9a268c32b41fb99a6594c75a41d9855e194a0dac57106be28920d8c653055a0a847f341ad8d5606c20d4c7b315a9069e01982e305d20cec381419d8ee628320ccc62b2331065602180e9039623240d4418d8f76276a0c5c1150e3906262ba87f4830b06fc4464163828e058a0c0c7d5113105fe3dd8353103505e638e8841072105b624592d482d73c7c90541698f820c5a0b3c37124164d7422b8459076201549fc416384fa2dc20b0c1310cc10576018801f029d04ee09d8131026631a209dcc93025e35ba090c11f191a04bc6b3411f826204cc631411b811e019c19f95b08227023c2b093b88203040486781931f6104060bf81871f2903c641d8843076503b624b872e81cb037414b40c38c76132c81540c19b221d6c6c940bf8226291a05ec5a1141102ee243848f0ba2358205cc7a3264d01ce3df871e80df0b3c933405d8f6a0b743ce405b829a57c45b8404d89f61f32025c27d029a0e4201ec0fd015d00ee1088e5d26aa0464b0f401390fe) (ReplayFast.packedGroup 6 0xd1c3fe41b58cbe06d2107c9ad0aee2694a3a8b010d9506d60da920918cd06d60da8d2f0122362c0968d791b061a545688991134a2f2cb269366836b03cc6ca8a9f1546373a079c12d1af205840488d8b0c3e214410781b5046653ec0798d5f0d024d8412840f38122362c0b08d930aea29340794251949a09448cc4233908620ecb32866d2635083e0968d7910a202446c581611b26360c34a952a836b05845268233025a35e442880911b16187c0b08d9310e227944f589ed126e22d44d586cb0d2603cc6af8681036a1f0c1f741b58d0209440da40f38122362c0b08d93025a35e430f885110e227b44d586cb0d26280c69386990d361b444f588b513ca211c2228a9d15421ea40c487fd0f860c84079820e846702446c581612a92364a110c15f22fd083e4a7889d120610b41e68d2f111208ca0dad4cd1a4e227433a8419085a2a6c697412d884604b46339209025a319c0b08d930122362c6af8575041e3654110830908ca57040da87c31b0606244e789d112fa25846a7848b25020b1c26d448b88f611fc24e44659abe083c6ca82210122362c0b08d930aea1ea40968c67153e2a8c34986bd0d9626a445a81890ffa1f0c1a1934b05873ae421e41b59abe083c6ca82210122362c0b08d930aea1ea40968c671a16138cacb95691a9e35b4424847f138e246c0da8971044a275c24f420f8122362c0b08d930aea0b0c4f589ed116a26ac365869302c2364c0488d8b10ca083c44b42c382c2364c54f8aa3149e36444348a4d10e2214c1618d26825b02446c581611b260c24232848b1ada21240968d5f0f5215d429d923e841f1f0c5268188825b02446c581611b2604b44d28bcb0456083a096c48b1ada25f43de888d0d02360c0968bca8917024c23283090122362c0b08d931abe15d424589a50da214ee1158bca891702446c58d931abe15d43d489ad108e365431f858d1ea9119643281c70122362c0b08d93153e2a8c23193ed085a599412d86bf0d261adc35e87c3012e360c22d82250d9a2f2c4d289a912fa22d40968d6d08ca357c1108188858f124cab48d6c844305840d08d92841f55243684161953e2a8c0b085e3299a531a0b0caa3153e27546c881611af2215411087c31a9e4e9c24b848b1b2a1d841079365106227ac4f189b7130e0b1c39785e90d26280c1cd8d2689172a8c54f89d51b221edc3ba90a31f12122c69341618fbe1f845518a9f13aa1edc0b08c670122362c16b80cb06ae15146ca87751796428c40d8f890456335c081853a8a8b0f845e544f1885a4cdc22b430990ca5a3c18494fa893b22ac6b644238846353a0b0c1610ffe12746ca416188b22a7c551823d1796115c99b86f102c1126635c924688cb0244231868b258e1262211c0911b1618dc5e5425181224b9c23142218122362c30e8d4e83131ea40c4416187c23652051c29304e102466a782211a4e2f2c27984231b2a2f2c051809126b60da436d864302c2054c276805f80be1172110c4231b2a08842ee81610146319c2118d9501221a4c5e5933b02be35b4342864326924eec5b285da814711946c980a303431dac6a740a388ca364c0518d3f069602443578d790d52360c2cf8b1b09e21a242118d950d2648dc65782510342196400989951ada22d432194dd0ff90946344888d246e11943de80a3195e15146c98d3f06960244354968f163613c40fa82511a9e357c85c857319f51516344888d08ca364c0518d3f069602443578d790d52360c2cf8b1b09e21a4c1ad8cc9061e357c0fa81a11a9e19642b991031329028e2118d95153e2a8c6e780910d6a2f2c05186af02c21aa427881c50232231c07b84ec89e70f6c69f44f1884636541238bcb1a7e13cc43084f089e7024436d84f28a87212433044f3884621dc6ca422186d235e2051c689048e09440fa84231b2a02443498a9f15461abc35486b50d66216c4468d791b06028c7798bcb128649c485c845b0dde10c430986431a4e1b3c6b6416182c2024411084f302ee108c9ad8d9489e71a2404886db05ea4f8408b81f282c3058469f84f30786349a279cc6708463654048822109e635b46bc859b02b61a4c5e581730262186c1be8123293225ec4c385e710aa45946c84161812208842118d9502c235b4279c6850c864d6c5f691ab0ba90586048822102ee35e42cd8c6709e6108c6ca935b1796395430995af29f64fb40b045418d124904574442390de108c212452d90ce58e41bc84392abd108e21180910d52360c3578d790b3e5a3c4238693153e2a8c279852d18ce15044fa8d2f132e10b418d8659107a55422a0c1a5106514b6574849d88625232211c0910d661ad454f8aa30a5a1274211961b08ba34bc04b8409195114b654f8aa318ce54549f684172c362cfc654834d2785028e04b824708b607d4051843c8a431a2499f44f58dea1a8a0b0c84902c113ce2328d930f524d843438d5e89bb04c450244a18d123e4a24fc8871bea117224ccc67082e22343e08ca88183105c3d589f8812311946c980910c26126434286890d0e19f436f86e11ada319c6af8d83179604c4a4f897d13ca030424f85731a9d127e6c18c671ada2f2c0a981312252448487e86550452439c69f955d1406433c693815f1af2426c61c821b0381126604884651b262a7c55184991b2a190ca8484df2b8219046a78bcb1ada)))) (q (q (ReplayFast.packedGroup 6 0x1c5491840b18f222c8c5c08027122e15dc06480db0b2a1cac033806500c63ec47fa839b1e1a2b6204cc74f00ce018c91082ad20210186033806300c2344c9fb874680c30364064806700c622345b6830d0361009e395879100ce01940318099004e1ed451d878d07aa0ebc55484530e96344a013c791164602645c0876b0f92296c06d80d7019201a403180230cfa06fc34280270d0e01845ae8b47166a030c43f88490ae611fc3d486e10e9e441c8e681cd235902663c887c914b62c8c39580c900d2018c00b8ac90cfa1a14013868716ba2d1c59a80b1013229ec47e86e10dc6030a04cc47f109221fc03184170f5a026449c95e509aa3dca3e4c72b0d12091c56487b58e56117406c80c923620d723c8c72b1e1a1e423d0d4f1160206223c6c3c90f191e7e39580d90192223422e830d861a2b241ae479388160b1a3c8c3cb0f1b2b641f08a148e8f1d1c1568f248e9f019c03182bf0e9d1e1e25c91ce8f031dd45648875004e20e450f477f89963eb23bccf0d0e551d961b986a08ec319fc7844755816607c22edc14b0bb505a605681688ea7052c6fb83ea8e5741ac395886720d91cae39583db14c11cb6011801728f20542395d06b0e561cb43a58ab10792286a3a7c2a71fe91d2e58a894d0eed1d26805913f20251d1e0318f2505421d0e1538fda8e6301940318a391f561cbe0c18fca8e5b1cac06c80c900ce018c1b08d128e571cb4397872b20da0f5c542472f90ce1cb639583cb15611cae5818ad31e451c9e3d187c50fe90c6e216965b0635106e20d903d15864a3a392d219055a402213ac841107a210c3a9827512451c6e204840b18a9177e19c85de88374d8c20d902c8e0f1c1c6fe85751c151c1e2b885771c211c161e58d988e070f3c65346dfa802538236ac7bd09121a2c8dd46cf824e4e122edc68d0bb50b5e43293ee839f0b5c21e825a839307240e781cb21f9072600081c921291b3604c800089035084a1d845c818b031469883d71c5103161e791491aa5010e28b80430966118424080c48aa308342f08c8f0aa11b2e33585611c551836436860d1ed2210c1554509868a0d2c68a4475a55a1762155ce4513e5020e04185088027102c0094209908a07fe2d885af0069056e23a8ea8812b025415590710a2e45e2043c15b03fe08241069192810b021404392628d93172497b46c791361ba400386e680bb01742b188208d57162c40b453190523ee40ff8f9e87eb086c1fa85308d4b204408490bd0aba01aa350c42d07f50cf619e92f28d3f04ec5ce813717991a7633e86a70ced1a6e10f821308b2394a34cc21f02e119be44c890d113519b60869483271919860f881f90d0638f232dc1090b2919662ee8dc31d2e188460b46179b8630dc74286371dc9136e30b932112be136a32bc43f1ea10b6e504883f0d4509c616d870504e118b632b862d0cb635a232bcbbd178e18a45e0462d8c6e18b46a3465383860704aae81270062037c2558610840b08740e040138b3a069444080130cc21b1410246518dee211231dc5770e4d18e610a825682af00c400f8156825305bc094433d9bd23da2163c1a50b3a24f48b740f181e20cf416341218242309c09b8bc48c6316848ff4237846e092c374451f8a3e215c098812f1ae1147e6188b9f026e2f3a0f6c1ed134a212423f85710c520adc36881d30a3d18aeabc8d968c4f189c6a083d51805189e1e783db1799186e2d486b7293621942b7860a84632e3c63a82311909181656086728c0727842fa856f23ad17a62d486b720f237bc43283550ade18444f087e32b2d178e3ea90788bbf20f442184368bab1af49a145bb908220f4421826d2a1a0b2c3a7459f8fc64d5a2bec2b50cf1049609281c2846b1eac5444007820e001a096c235025915462a88c7a87e31dbc1f8441b897a106a17ec7a705f915ee33e8e668af31ebc3eb44b581ba12d2210c1090841157e3e0934e85db0bb452545558d162c3a27bc67d09ed153e1a98efc8a971ebc5ab45498d0e2b1a1aac67f06a9151e3d891668a8b21946354081810242b21b6c02d06d914ee98f8caa8a1315446f244f386fa36a225ac4330a11127e346958a893b1ebc3ec448b943a3b321d6c3ad0c61119637c964888c71aecaee44238f6e20621f7c46708e217621e6c05526b10c860a7815300ae1142002c30b00090c2634386ee858f20eca5d40c3818618ec26184bb096a4082061c0c3058e133c2639028858f49f426a901c8187030c93f42c3867a0a6a128c251045608c463c4251ab063002119c683236106d63418ace83431efc34e416190be23e2048c091179504b6963819e8123024427940f39bb21fb2048ca9f154603cc6ca80911b9e53ea048cd4f036a357c0d086931406349c0968d791796057c0798d952a123a9c42d96651a5e02446c586951b0605846c985750f520b0c119858d18ce3c6467c41a1979605846c981a10122362c0b08d930aea0b0c36589a9116a269c4c589a50f5203cc6ca885b025a35e40c487c3299a2264693842d265e34bc40f859f1112360c1288c66858703cc4998d9484a303cc6ca80911b1605846c985750f52216c54f8aa303121ff43e18343112e1ae416142338d0622343df8161012206d42c68d930ed610c46938d8b1abe15d43d4812d1af232a42318233139e2f2c75389ad02be3c62119c1611b26) (q (ReplayFast.packedGroup 6 0xfdc085804102b217621fbc39f110221f470481e91bf221fc701819d1c0a1aa406480ff044a19f43748a0307ed035e1c387591046220443f8e03033a381433e86a901fe08943748613073e383443889eb116a14542b5887d1c12220c06b43f78c9621948eb8e3f13c10e7e009888103d237e443f8e03033a381435480ff044a145443e8e0915be216c26f8f4307ed0e1e440838716c238321c3c0ff044a21fc4408e03033a381428a856b0cfa1aa4374861310fa38244118883070e21c44f588b5073e035e3e187d501ad0e7e411888103d237e443f8e03033a381433e86a901fe0894374861310fa38241c3887113c624b47b080c91c0e280c6cc8515105e41e444e8f631c020b2420c8f4f0e5217841cf43878ed21d8c7058a6b1c0d0676440887d1c1207a46fc841f033a383412e8704833b004c44081e91bf221f4704841f04ba366443f8e030f5e1f5456f885b033a4d2cae083871c0e10cc21a828d05364cdc40b8f3111c60afc782441f910221f4704841f0f6621fc9a78e02883f220470586c310fa382443f8e031bfa1634383841f09263834085856f0d5636b430f867f0bd238022b7c25b0add124e42d950926961a4c3e1952d29e226a445a95b50311107e44087070d86163443f8e03083e1adc449856f2a5a1b0c2c688810e0e07a46fc84311b32107c349887f1c061adc2b78e01112a10cc6fe8e0b105a208ca7889a7131617942f3849307363ce4aa7829a8adf220470086c31c1a187c24cc64d1ead107e44081e91bf210d438386c30b1a37f470580ff10fa382443f8e031eb21b147ab84991c1a042c3559079083e38043228afb0ade3c6c98285e11e951aae3e187e31c0e1d6c527937d0311126644081e91bf210c46cc8dfd1c1621f4704882b10b6570448587c31c0e21d43ac82ff85fe062207fc013110207a46fc887d1c1221fc7018adf0932383442d83870d56382c39595092b8208ec21a87c30e5a38143a78dfd0b1a1c1c3a580ff10ea2fac78587590f3620dc0c4474f8d0213ec3d98a990cee4b142d881bc8e9722042c687071e551cb6009888103d237e43958a031b322b7c43f8e0310fa382424c8e0d10b60e1c11d95090d56152433e844704922fac3208e011d4e057c78b472b910221f470487b110fe220470184991c1a1adc354888d25ca19fc32346ab802621fc4408e0303d237e443e8e090932383442d838715be09743ea87af033a06046cc95c11c0e10cc21e828d05360d5c79388ef102d1266009888103d237e443e8e0910fe380c56f872b0bc609743ea87af093220e4431854b03521e5c70392a909fe4c1439693d5087a0d5c40b86ab27f63ca479787291e4d1cb6009887f1102380c43e8e090e561f543d7849910721e5c27f81e91bf2178c7008adf0d761cb224cc013110221f470481e91bf221fc701872b0bc638043d787d515be060424c8897086a1cb699b872d0eb22da2395c72b10de220443f8e030cfa1a0433f8e050b1a1c1c6d6864f1ead1cae440872a8e5b21fc4408e0310461a4c3548e050c3e165a395c87d158a3822158c6a90dd107a644083db17d5042e440887d1c1221fc70186831589036e340944481b31adc30540d78fea382a064c7e314b101a675b81f880cf004c0a38d8c80c304140854025878e0f7c5ea4023822e05ca00bc2b11ee5004e00b806700d21cac009802301b228441c98327071a190c41e88412952009443a8689048e2ba4030958f112a1a9437540618192036400980230e562844193864307261cb487a80172952091c5198b1901b60182064c0230e56004c508930901ae0e4c06c83270c86009400b94a9048e1a24396838d01921c8c06d8515260207d418780990165036e0098a1100460e4c06c83270c8600941c6883d10ea1cb440680db01921b643a585908047004c011877901b20da40f4474ba1b6225a398c577020107a655f83c9145103660f480128047008c00987310c8607a2011c0230bba2dbc009402380261e045088023002621d443b872b01b2032413f871306ba2234370845c804728443958023002e20f41c781510d12091c3cf4747897248c2398d2e50025065e0c3915280c73edc0cb915080c31cc403480631e7e018425984cb1f99108e0c381831fa90c363548896850b208c4168a04816309fc3df8da081331ef495a406591221152030c06900ca018c8c588a10efe45ca013c24d08b900963958023002e4eac0a840138e5603243c88b23004e245c030801308ba009404c857113de2cd2012c0610e56004c22e8027019227bc757401380c2222c01389170f221cac0338063002e0094058835314f60c3475790a710221a2c347852b154a2d740d890cd0a8e2d1c52d828510822df4a328849071e1e9c578812b00250c363c88b2300d2019c186842305720ab416284cb097e48b48f387152479108e01389170f222c8c030830d0ae22cd43458b470c52019c03184230c9e3fda211c79100ca018c15084231f460e6c3bc8ad8884701843c88027122e2c8c1868571166a1a2c03480630846193c4e44423804e1e44591806900c61c5432780c2861b02c43c88b2300d2019c031830d1fea40a4157903d100e108c81f872916e90c36034806705720ab4162830c8163009c48b87911646036c064806900ce16545c085770ed602c415c82ad061b47ac92692390972) (ReplayFast.packedGroup 6 0x39cc7c685b9130222d4ada8234829356d40a4414f9d2a050c64441499a6235346308d51193a3b9c41b8234828720b409b8156813b016c42d805d00820dcc0fd8b2b07fa0fec9a584e5076d013634084fb009a027433b410b80b607eca84405b90fa016c750803b07ba389202dc02500ba050c085805b0bc611320a1c01329161bdc3d8802500ba21f4411814f02161f544ea854b0bc62bf40d48645260a24fc7af8f4d0eb2154ca008f3b06561ca43e88e9d1d0239d44e2887127462794412897d08c22d32085c6f700ba010408588630fc62bf45b981490d6e19ac982884506f2432a085c14f00ba050c35b81bb0eee042a0ddc7b1112a3b4457e414382861bdc02e8041037616a4a51959123660f0433d41bb829e009402081fb2b36226c44e94ed255254e49d392c103d1050e0a7802500ba191443286b70285053e37b87b1004a0174354867d00b603240fd889b10762a643398777127d052643187e303f6227a0a1c1fb113504b633e86a9107e20e4339878f0619016e33e87af1119009602d887d007638946098231004a4d54020405b80ba19fc562402580ba010411485cf004a016c02a8319029d009602e8025037204b4114863f008219fc231885b151e168c0a18845029206ec0a28679029e1e540fd8402829f00ec43e8320829300ec127804110fa05cc09c8c131d060e7478b815f1b7610e475f414387020dcc0a7412d8026009402e81b910b62a3c2d1803b008221f40db814b0a32050c0a4812d045e2114724850106433894609823187a20242117c67f151e04e423b42298026017433f85a30082174c02b8229036e4e5428c849f08d20dfc1c3422980ba19fc2d185d300ae010411780250372216c547803b045208c433c81bb064204e46774231802619fc2d185d3151e11a472486508453093c43e8c131d063a4c1ce86211e5906e642d867f0c860b82012c05d007601041cf81b90d52566c114887d1c4a0094750422980ba19fc44686a90f1207ec44e41b980260e7c0dc805d0cfe2a3c2d180410c9a174c02b84691c9208a40db9395070e127a114c01300ba2a3c33f85a3037219342e9805700820e7c2348e49050a00ec43e824f1e5a08c41ce86f7108a219c7778f1d0452333a1cfc1b900ba19fc54785a30076010443e83550fba19e4354824f037619341428f2d06420dcc02d839d02720e7c4224139802604e21cec2511d2506e602e867f0076010435b8def03720f1402d83c701920e721e3c6b710ca2784acd8912878b004c6f781b90cfe1adcacf835510ca456c54785a3029e0dcc5d68b1113c200d4489826d2c6908be009867f0d6e567c1aa8865151e168c2e994a300ae11a411743c187f201da1cfc88f15f90e7643e8e2501220f4c750438780263bc4200889304d90b8600986a929961b1c186422fa88e46ca114c22f0452303a0fdc041087200ec15241578b724d44773405d90fe017401d8e2110b63a3c43383c71b6d017643f887d1d16010402e843b01ff1f9c44c405d90fe00ec710887d1d16010402e87e302ae36dc606843929c20f449f493091a95017643f805d1d1e00ec710804101fe4d2a0abc3c5181903fe21c83c31b6d017643f803b1c420f7c606403b808221f443f80ff00761aa435982e11d1500ee00980ff008221f443f81571d1607ec747831b2c360b8441e883910ce038402e86a1263636dc01d83c11a95055e07f80410d72055c170c013085a596c18d8b3f2c3620f49e182e10d410a1632c861682af055c07f86b70d26010443e88231d2607ec7509619159a165a0fdc013008210b4b2d8dce82af004c020815710c60c6a0abc013008210b4b2d8dcf00261d6407f86bb0d721adc020842d2cb621f40ab8ea103f64cdc0ce41fb8eb2042a0abc01301fe1aec35c86b7008210b4b2d84f102ad06763d78b6882af1d6443e810b1d321d6c74f410b80821ec4a5e8547111a2acc02c86830d021994331844d0c8a13942c68053092252d47a98f571e1e055c2888f151a8a399409b8c7c81ff0104216825901fe042c06b819c8217542443e887f1d163a3c74493d50eb63a3207fc041085a5424682887f021615ac0fd80ff01ae53ac7388e7d1d1e320c30c8285026230320fdc0412b3610b412c94ed25523414a7192c1113a4e9ca84887d10fe07a40ce8e871d164f543c594b703f50676020842d2b363414a84889d04b24e9ca7192c129da4aa40f48355033a542a0f4c44d0c8a3d6c7a38f3b1e9a3c742f0839d1b690676020959b1a0a538c960842d113a542443e87d51d263a0c75096191b761934609815f1e39042e0098041085a22743e194ed06765424a718d052cb621f40ce810b037207a43ea824506ae3a4c750961908b6335c24c41e9acca20ec21695091a0a542c33983550d021134322858d1ead042ea84887d1046220c43f8e871d1639f474793d50c3e042a0cec041085a22743e195091a0a21f4411888310fe03fc06b8e8b1d1e4f54679810b9d1a457c43840d7acca20ec2168259113a53b4a7181bb037219f433980d7030903fe020842d04b22274a7694e310fa21fc342888d0f163a2c1aa80d7aa161ee4334404190fa208c440888310fe380c70481e91bf203fc112819d1c0a1aa433e86e90a2a184c2b583870eb20e7c706887113ca25ac06b889d112e10d441d874f1dea19cc6fe84e30a36))) (q (ReplayFast.packedGroup 6 0x226a3f9c48706ea13f2262c4c52102407426490288fe30fe43eec4fd071d1f662d6837e8faf426c357854908511e9e3eb8e9f0f4e33923ebc7a30f56338a3c0c37104f60a0c3c04605907e1aa4302830c8fa7431460a47d1a17217aa3e7c4852199140e5b980770fca140a3c6d4010f191a5e43384392c6a500434b47699a220542382c7050042036c1ee87688f97014402a81f88f93506c6d747b58dea3cdc23396408e0b008421d8704867f219c30b8899067e0ee2310c43f0c411ece24490cc8f5b1abc37547698eda1da23cfc6f90b4a4c923cdcc490f4e2eca3cac4590dd20e7c37747918e3a1c8441f93228f1f1be437d84fc8e9720e4420883f01de045c0b980dd043e1d2a3c6c29706620c423b1c76d10de51f43b18e9a8f171a6c6ce4781865645923b4c7691c4d0bf617e89271301080627e82008eff1bdc6ac4779a80235d43cc475b82de03ba3a7c2971aea584a3a5c6fb052e003a33cc42f0cf11cb6905935d028a0dfa395c2e5065e03346c0470587c21c12383d3b716ca1c82382c7630eda3042381c489238e2822363c37f0df20c72362c98d02fe001ca8746bba7ea115a19ec6f9067916e60bf852b1591104643384410b710af615e84110816105c65f46ab9caa0eba353c01b01651a762d086108ac32bec2b0857c8cf308f422c457d8b4619fc2be81190cf1111e195844686db007c1b6469786e20ee472a94b489fb053427e423b86f208ea208c411057919be44588148ad3088c071451b940615a4a6644ff94a20a3c0b7851a89fb051401a42e18cfa0b8227bc6a70ce613dca7584fd09fe5672335c4f3145519a61ef82aa8c670f7c4224631843257ca2d5c5ab0931161608c815089bb18cc26e44e58c7a18c2184c5850611128612394af09ca1282332c26d05d1197632e8d3107aa2fca32ec3cf07b62ef232cc357269918863f08b3a8c370f2c1f08bd48c330f246df46178602226230ac5a109311836431849f108907ee35b81fa8c07084c0bb45e9819e037c12544fb88a613ea287c095030e005e00b902f0a1e145c7bb45e787aa0f2468c45e58862438c21445e38d6a1fb444e45d99c7a07142dcc6b5113501a603481f68b2f410c0c3918086ab04249d541af86f210e40d78b2b11d503ceae084df01e60d522bdcd85122515e6188831501f60d822b7ce551e89017602e8df9081e33022a9c14b1bed150609b95ce8a730a3c1c84245885a596cb278245039f15140e74245885a596c22d964f0a7208f453a8245113114e6216965b08b6593c11e82450a72535444e88390ab615e47cb4539885a59c4b32447590ce0c6a06bc6a901ad08be344822e8027004c23a451b8026183228cc0131dd10826009820883ff004c0ff431b80260c6a155c01305550f3600983cc89f7004c337407d802601f2278c0131b9d078e00981e2800f004c00344e58026150218fc013063d080600982008177004c05d418b8026062a103c013040d044e00981128433004c10c449f80262d8a24cc013175909ae009826a8417004c10541cf8026073a249c013168111de0098aa688c7004c6bb400d80260032230c0131481111e00989b8822b004c08a443d802654fa21dc01313a9025e00980968853004c21e44158026105220fc0130851091600982448807004c4864401802638ea1ffc0131cc10fee0098da4863b004c18e43f9802636221fbc01318310f7e0098d7e87a3004cae243c7802639221e2c01310690db6009836c8783004c9e143b78026267211fc013047d0e7e00994b0873b004c4a9438780264cda1c0c01325f50dfe00992c88673004c96540e38026038a01ac01300690cae00992ac864b10e484d4137826e04c45de405b8026216c357864100b50bd617a83b2864310e411dd6391caa0eca11ad4030d5e1a5c2ae844684631aa454c422f80263282114c6a91dea245433b41d18d6e07420fdc8650c06186a0f4ca55061907563ea86a9061a04b49ea883b10ce152c93d8ef482af532c0ab41d18b52542421a8a032b82216c34185391a4a22340b887892b2e18420e6c06d0ced06ee00994eb001a4eaa0dac67d0d520b84223883b0af50676009886305a208ea0c0c2bf1fdd055e009868110b61aa426f95090a9210d411d8c191bb21a74a75806c829f0bac16583391131052634a8149293e48bc4bd81cd135d05260e881d52a0d050e4338324826b1f0405683148217004c3d787d51026067479989730f2e52c441c818081b7004c4b2409d805e197202ec409080a331a02dc6c72805014e43187e3113101062478acb0bb100ee05a805300a20c62012c04110fa00ec02e802500b6216c04e8e251cee036c0fd934b2a121a4c35486b71d2606d4a948c870286024489c94b50cca44ec1db40db804a21f404e8e7700b601740fd95090d521adc7499529013a016c0fd86f12696036ca6787ec81b721f404e805d00b654243548e930d264d2c0128e7700763894020833b0c2a02440a18c87036e0ffa04ec05b10b654b402d885b013a07ec0c0409d80b6009402e803b0082042c34986a9013a1ec40dd934b0f862aec272814901b604d4713814f1cf104d6012803b110622140ab81e91c3631d46ae8e1d026e04d20f4c88303d2050c7738e6519ba26a42ba834928bd07a64418c5518fa0d242ba94f1106e1fe20abc05b004a00ec4168e230e06) (q (ReplayFast.packedGroup 6 0x1bd40af88a3050609fc431845708321da41c7800906ca30c45f89069176913a639d856d04ca0a8a12ac2cb04fe58a438987150eee1bd49d787250c9616140af88a3008e248c12a888d0cfa218c27d80bf182e31342748c3092471ddc37a864b075a057c02388a306861c8c3ac887d10c613ec05f8c17189a2e7c61b8c31029230f2392c27f123e01d407080990cb50b2e47f82cb16c1131639284c4921f09ec23144c5921e0abc26248fb858a0ab491e84bf24991c9616282ad0e4a494c3bd92448597248c1c6832724164c241c9883d06ea184c3b8829903462534165831f0866236432394a90fda02643648057009e033c2ae8563217a1174112895505de005c6618ceb18ae33a447d8baa92ab0afc15c82ad23c525369a5838d06ea482c14c832707260fcc46c86472952026400f8057009e41bc4458947129a1b6cae0494d895a1bac6e3894300860a84262494780ea1b9422e42f385423fac1798f6c80873f7c7f48f6b1fae3f8c7ee8729008503ae15c82ad236e42648f591e5232e072c0754469928e25342348953898a0a844a7cfe11fd21dec7ec494d928225261508fdf1fc612cc7ee4947924211a44a1494192823fd24a2d1e7097e47aa4a1c2b9055a47bc8f0877b23d1248e3b8892292833fbc2598ff0810740144908ff51f623f048148083207524f680c877b1ffd24de06a889f14b21594789492384fe1c4c49b89391245002e60a8c111752002c5f5493986660d74972885b019e223432387ed0da6225a49bc45d25ca24ce323892d8dc22232491c459020a42f49a54921855a1d1e3a384cb097e48b23a3c747247100de01c8037000124767b98f7909663dd248dd00b09664032262cffd1fe5106e262841a830f061c48b88a08e5f1cbc4504917899612e48b9491581d208e2488c05700b20e4a487d03520121dec823490d9f423f1ca488fb8921715dc4754483a296450207bcbb51a0203dc65e4075821201d20b6c5cf090605b2312c6250c6e187461b4625988618947724905911641ba47fd3bb276e0e4a47cc0e10a9b033c988854c91ef4ddc9e3838d15de0e4a47ac4592a12115c08294348fbb210437f87dc91e34a949d395c080d705dc75390c901ba032c06f824108b61bb4035835c82bf4d74454886b1a2103de0af80f68ffb3a9c864889a81ef4d2407b8b6525ea409c83a917122ea010c8bf44e98f4630dc6118c3b0ae611fc6e084e912dd138603884e0845319f411441498aee212488387fd139e25f46e088490292027c61d865f184523be1678cfe906f20dc476c65b2aae1172041c323010523ae55a87fc91d30e341c7805525d11d163a283b491cf0cd43f648e5912a3c4a471c7150fe60e32270c57309c12386750876b1dfd2376988955691b741cc2e780ba91b341cc13f88a7914e0e4a46bc57311ab11fc26d48d18e6637b2270c47f026213844af85bc919f11fc24b84da919b219c17040af822a0f7c5214013a18604fc244868b0f7a39a4ac38051002641fc05780cf01fa142c99448cb806206f230fc8510c3e46622c3d37b015e161c37742b18cfa0ac206cc5a910ca0362464c6c910891d862448760817702ec03f827f00962ddc734848f07f1230e24283f8878b177c1bf83c491831ef47b3841c82db05b41c74825857620922aac555071d22fe1e583e107ba2f4a390cf670e4122f6252864f0c0d22ee41e88b98c9e2092030c16900c204d2459c75305ee121c1fd48b1862a55f418b458590ae0dcc98493552bf60a0c2c248af890e0fe23fcd379200644e23aac0711ab51a7e35b869082771a7c09d8c2e8a8304dc2a08c60842705dc9608eef0196084c3aa478f8d4604fc3c790c28097247410380731082012a100c07f0f7e3b1c29b8721091e0802239c5d508e505b6421816c867b1bd419e46598f7219622f2c42d0bc9055e06b8156878b177c1e246c9907a1fe2235c46b0d91175643285d48f9f21f404843f187e210ea2efc6f90f9d0fce1f985de91530dc4528441f9f5e107a130c26111b5000e101800280fb522c03e40bb80fe02ea103c07f040d0fee1fd8820914f015ca5448a39dde3be40ba44099146105c2048c72914733142058c58881f1bd41f64405881e10145d245538296154c5d74887910e33542048dfa910f103c2028cc48ac321a4420888707f105662be850501be05642b047f990861fe477a489f8fd21462447c84508da172477d47dd8e021f7230acfaf06e64d540a28614911305f48c04887894a1d5a24cd44b0b521262442c2bb093120b62ca81dc8aab210c2aa816d86ea13f40b683f88c7318e444d44dd8eda2204411882d10fa31cc70a84dd17dd096e12d86bd8d7a10a2441c42d0c2d21e612386891a0e231a367c88b108a3444367485784f614e2429c5a506fd213e1e5884e8f971f2c1b1c30b06c5213e1f08be4906f156c2ae8a588e071ef438148358ab63bb2419d09b1382500a418d4ff18b920be2a2882e8757586c59f8f41281106460c883ab1162460a11ec45708b208f41c3482f839e032c12183d090530fd410d8159071d209e34d845904461842412c84306ee181a410c38d0726051c1fc440d87f2019c1c742ed881a0bb464c8c9a903f29e45eb453986ea14e23b6c7050eda186a40cc4fd0721181633e88390c0909d643182d1108a12a413a48158f8252da3fcc6a907ea) (ReplayFast.packedGroup 6 0xea6184806f0cce01aa184c06b0f6e01ac03783810eea0eb41848457042a0ea440b83d126ba039c20443d180aa1c2c44887688753202c1cfd2dd28490e061c0806a861301bc035835708a6203440392d91139077e5189274835704349c0406f83be01ac33288fd09da117422c9355071e4ebc1f983f5107a0c2443a864b075a06ac5cf8b9b17162e143b6806e8613077c1c7883d06ca4d7403593551f3a11641fa841908ba4ebc33284ed11fa204418483810dda088c49283d087031dd432543098c8e0ea443b81ab173e2e6c5c594c11709077e035812b00aa117433288fd02a20d5c01480310b0a1edc0ef839f070210bc43d80bf06120eb44a595f5095a12dc2c0442f96c2192a1c0c459214610bc32583d10b060e04376439f80d604ac02a845d0cca23f40a880310b0a077c08c811d0052116432387c7017e2b243a3877b095a0e7c4e48581982e0f2c5ea439f86ae0e7c2cb867b0d2216042f2477b80d601540a8802908751d1e03588fd0285077e1a1827310221c543ba876f0c9612b405f80c31826302c6048ba9182e077c5f546c5871a21041964667a98a1b1230fc80f242d166e7078809098a165e2918eba897b3fc425e8ff48987130c7fb42fd908a1be41e641df85fa077a2a6cb1f16122b7c5348a4907b22c4a261d2330996492225dc531125e24c446f8907122a2432191c2ad00e903d615082ad1f763f647d18fe31f8a1fac298811106460e6c07a442388463fd425d8ff08847130c26a92388813102415382ad202510267fb82bf24450e5e204839b072e45a2204d15d245506667fb923b097e49220c2d21b097248720a4c6671089021e9d3847880931204024406b80d60124240806a80c7108c03140758e8e2502035c0870292242403583270a9a06140a4806b064e1ddc37a920b010e229c1c6839311b201d4421883d2952007c28980c309520384067893728cd01ae0438909029201ac43d854d030b21ec26e8c4b186a30b42cd8851079628146f08be280d706640a48087121206143bb828304fe1c2c0af806b013202d40af8585008e0b44431831f0ed220a420a800903562e6a0ccc087121205240cc887b04fe15347ae887b0b0a102426e8c4b186a30fc165861e8a9b1db447044dd8cca165a165cc490f562ec20ccc087030a09fc0a487770e16057c3ac86650b0a102416580091896312461a8c2d187e2f8c5d884dd10b21eac0cc42cb8eee1c2c14182ca8a2736ec1e58ea0830b4b940a4c0870c96191c0c2920b0a72229c1c683932952007c02788d90a260a6404c84ad128e0054364946302920f246094513830a192c1c6883d27a506163258b6111b2192c32387130ee206144968458830b192c49c893308b905969ae8371076a0ecc14787711bd9052649083c9002e307a07bcbe30a1e3722073d37726f2115a043c8ff02ca229c0b280f710de0eb43b6864b0292410c141827f0e1e1c5c0a18513013201ac4a5931f092202d449f9181225a119c85f8037252e05f4073877b225a043422283851e224b7496d818523be021c0d593808a2703dc437864b075a059438b888d04fe050c14188570eda05242a692670c36100c2ef852b0a4e272494b963f0a25100e248858d08ce27220b2c14902ca534438e416581ee21bc1d6876d0c960524222828304fe050c0b2827f028603dc43783ad0eda192c0a484030c351dee94c89c90a22301a2a6d00305ca0cbc6f345138ef64a720b2c06b0d86026405a90bf0c364a1c82184b709964c1494c9297259a156428980310b220544083912d23be523c0b24403a0864a1c25b84cb253220dc16442598062007c0a8414981ee21bc3bb86f50c9623640af8585008e09641c68393295201d4421883d003e015c7b3888b02921bbc12486e70806115c49b84a911c905262a6845d0292186a2a6c94d08b20ccc2a684a912b5096607b88d90b0a21bc3bb86f502be011c389892304b2223412486d70339213e066895884b3248c46e825901ee0a0c43787770dea192c1d6815f0cca218c3b480091336186c427857724ea0afc81c492388ba096607b82830e2623642c2886f0eee1bd432583ad0cca4ebc4ab888d1246114c36b825892bb0ab41e5881f2149256e061861a9247057c4914957929a255a4acc0dd0499255e437864b075a057c3328923817e540422c882903560b2e4318768858b11e439b894312a509d62c69429078903de07b8275071a0e4c42094a900ae1c7213ac0f70596192c1d6866501620a0c2c288ff1c9a248c05f80090b2e0e2c0a88031023a0b1404c931f04ea12b425b947d1d4509d637a916504e90b161d6864b2622237425482c51392401c67382cf1c19248e60b8c4d176a2fc43b5806e8ccb228c1b888e884ab156432d4149a622237425480c281ef03dc0a48049872601249cf909d25bd052624080f785961ddc391875910fa09541c6920b26120e4c421883d00ea52a432583ad11b2228c00c8057009e58a4332906f1182222c0a486e70dde100c72d80f719cd100e2018453113105261c994a9009e015c90588a3075a192c491864b0686052405f894d820a093406e835c82930eb460b8c4d173e30dc61881491885248e72d8ce719fe34346688cf480eb0e3441e884307261bd4a5488d90032007c02b92cd118201d422e8457000e3c4a12ac2cb04fe09542c287770c96))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c20f84510eca344c1a184d70016304a26bc61b0c31114620d84af01c2033c1ae8d12883f1bd4431884487c70b9417480cd01ba038420f435f81ee0f2c1e48c4a85e70c4c0a142efa6ea1aea0edc313010e1b9422e819788b20424199835c8307000c043815f8d0a4fda05ad3af277d021e1898003010e482c1c693090726011c3f98087071a000c05a88411086057c1c6884106be193205ac003010e0e341c9831324164c2402387f3010e0e344208843000602d40afc5d311161c7a075cfd103061cba05ac087071a210c420800306ea0e4c0a6831324164c2402387f10c9a1734446815f1bc60ba445188f903b602d43b884af053208e419480eb12aa0bba075c8f9129a116419983f50fda010e07582f3008503ae15c82ad032e03aa11cc075124225220edc0870f1e000a0c1c183038745ec7d6415f8b1a23b4292855908f1021e0af80030626021c02c8ac904f6121c2e887f126ba4d540234087810e057c00181db0c9a57d4228408782be000c0ed864d14fe0c4c1dd87b70ede1c545598309028a021c256837f0186135a043c00303b619340af8ac90e2a0c242e3870b0ede1edc53f83bb03860f8c04388168387000c0ed864d050a1c2c38a830902be2b242e3814514fe0c4c14180b50f6e2acc3b783bb27ea050c45183ab038613a498284af254a4c4405f8111032a257460b4195855a130a088cfc31f6640c47bd9023208208e42988fd30caa04440ca44e9818611e42839311017e16021ddc80b0775076e0af81db206d0eee40883bb073e11720edc15f0006076c43a883d10720e3c2e78a1e891339ac2878c1283b71dd40afc1db000612240af83130eee114402c8c9f04f61c0c243858d0fe2272426eca8f09af3ebc2a64451861205341c5827b09ae1e7c22844d78e964c9441d832b186612ee06993e889134b940edc00303b6172c22dc7171119076e0af80030626193447c84af11da076c5b044518fe20c8e7d781a283b70a0c13d88f910e61c4c3858ab30646117442792f103b50c8e9d7946b0fe20cac23c8dab0a0d057e001845b0626057c02c827b0e2a121c24488370fe203545478faf095227242a6428586460a120afc4bb08b60c4c0018309029a051413d86f502be4c9422b85a50656099406385e482bf116c18984bb04f6000c184814d07160514977815f08a213a406182850811114637a84510e7e1cf4061884506563ebc09f854c89770c4c001946b0976016425ec27b090e1fc225dc003062651ac3ee845b061212ec0a6827b06564c9225dc45b00060c4c184814d04f61bd41c58145097613a44318757108a42f4063832a89774ddc198835d018e1e02259c7bd2b0d116ea67864c886f01d41538921201a375c259900a8627000c189842f8d0a46c2189c00304fe1efc18943f39286253a189c38d06ea20f442193091dc60c4c18883f3086e213c22a4313871a0e4c0a688410d46423a083c3530f7623f4a878215109e4c4412683b7020e0c4ca2a881687c711449b5850707a34c4422e43a38ae215dc610438194420f8459243239b861892184cdf70bad0abe7fc84cb24690a2e41d84788473408c7bd85172071057e46e845c80df0c64200807680d701ac7fa84cf246101ae26a84c71fdd000e47f806f04720a2c037815f0006199c03582af15910a2e145845c855f151c6c785271bbd0a2e001806b0faa01ac5b9961b273901be0358003051601bc3d7830880df01bc29c806b00060d4c40393091cae2dca145c06f0a72000c03587af11fa11741c69309100e395c145406f855e000c03587af061201bc9aa800300d6201c9ce8b7280df0abc001806b0f5e01bc184c457042a0e7ca0a42af800601ac3d7845d100e01bc9aa838f273a0a2e420879880df0d5c02a838b02a201bc08c931b273908e6a5e806a8007000c03588a706310596ac78f13278e115a001c00302bf0dcc9aa805502a2046498d408391f60abc25e4025a60a1cdc57e40038006009403580b104f61bdc3d880811b8a151c3d886f700ee558c49f4081820a3b62012c0030102199405f80b108ba000c035854708f61ec437b8b61075a4e7472c807706ba4c1408489c9004a30545d48b8f181630243d584170ea1020621780038006020c389827f04f601ac37b877701021f8c6e2879881074b940018713126502060358105273a01be13f90bd16e5000e22e806b273a000c3258777075a1bdc392827f05061c54389807716e6057c72c835d260a1cd406580c30ed205dca47858080074b9422c833310521994437939d275e01ac22283850c8e21cc361827f06ba247c0b280cf01ce0a0c38a870b0ee22dcc3b484af112a13b40018b8f18222f54146819080070c8c29888c5010201d4191891d1fa203a425d823901060f8c481839b0516000c7da406b91fe01ac03783090d890c9e943928309ae408a184c06f07020c9c1d68539241601ac1848457074610221d7d3c70746116a02bc0570ed10ea67f2920f097e480a184c8a7101a41ba037d3b700d61edc2c2866500de0c241d483d110f60eb4035881b1026114c14193f9075e0e5c2cb89c91b7e2f543b684dc8b2f58fc9d384672be9161603587b700de041c332830907520f4443d83ad00d622341cf92dd01ba08541dd90bb08ae14ac14195f5219a4fe41648ebf072e12dc2cd8dba87a301ac32386e11591) (ReplayFast.packedGroup 6 0x455c241413d8f6e2d2201fc1c30a6200fa088c27b0dea0432000c19b145e12e40eb80010222072c870410d93e216ac01a40e9821a04f4719403f923a3f440ab80e913ee00fc0bd81aa82db132c25f926882af23cc7ca4111a1ee12e487c408781ea021c26784c72079021e81284d52509021641f884110721be419e83910af60e9a03cc0df122501663dc888d0a56206c03c8816800f20f42b084a5112a1a72001c007000612041c94007a776000e0018059010a021c34781110c8e091c574800726aa0e3c0ab81f2800f000c0428059010e04443238ae9275652bc3479445000e05040b6827f078a1ef43b8893882db2ba49d58333295e1a3ca22882126120e340198e31026a055c99a835c82af086c0ab930082230bdc0b68752810f000c04280870d120444446871316c104460ba8147022105d69d58689048e0e4c3e588c682232ba49d594af048e4c241c6947924e217ac10d930108be1aa40dd4087800601644598646810b0164001864d048e52bc34493ab0c96052c3a981f9122251e40b6927080b34b9400380030222016434784a1090a2a541fd4059832a044400180070aa60eb498f819900b209fc38b849116a251e4016858d08060214105817503ce02fc3e9808683cf1e2c0b94175a6ba49840014085800604442a98007032a066402c83ad0e2e51e4201931f02ea02120ccc1110006154c98f83ad032a001c90581750942244420180858c36163404241958222001c00184a1032a1a3c38a8485152a20820cac1111222000c00385530922119c38a920b0942163414281950b020ea401282b92071065600181110e2a0e4c2a9931f241605d43889261017d062e37a874a8223062c08880030bb60eb400384a120e6228c0ed83fb0062177c13a80f50c3602160428c16822304440c5d20b04fe050a088c003241204442284177a54a4e9c44b4111800641cc0ed83fb0222030c2ed8521089a228c00387770e7e1cec25184c30a32090c05f82ad004a40e2042ce851b7e0214110411180061284001800724121632085c55911d903d619380f50992132c82140f5a072134494c40859d4639b42ba8e96800f000c00380850f6e1dd445994790f8d021600196050c95001e0889037000e327c233963f0952159452c400795920444001888b0d1a1a0c347868925da001c13f83530a9e384c12284b513260baa003c0030d1a0444347931f25da0eb4344888b0286076c0ba843b12221004042871501ce042c395800722b2204c1ab87df085208f2003c00706ae20246bd889d08a602fc2c088090b36312c9c78c44800f19bc22e800708ad021608880030d1a1a3c0a181db263e4bb44888401022a10ec0ba83ad11164c241c98da11ba2079c0f58299010a117405f88071022160405f80f50331044656480030d1a1a2432380030d12241413f81110a8e287c0cf86f902863e741fd411180062414141827f04f657d434486830d1a222c3ba844d0286076ca5f840d0062062c9828597059201f425792a5102e067c06f889d08a600140bb81c5017e04440ca85808317000c482827f0286076c141827b081a1c2c34786830316050c0ed838f108620f423c831f04c2152c2838e51248d062e0018775120a09fc0a182830d1e084c0f5845d017e2044061858083070ebc427829482f305e43db86fb0e3d05e63db871f10821be440c4087a532020660a8c070aea303a01dc179029a062a001c8ff000500961d18c410ae6306a001c025010e52f41c980032916238c18c402580060094564803b00b217449ae9355071e3e74457403b810e151c0128003010e1ebc9038a7f077600ec3268309029a051413f825d03b604e424e827b0a960eac171407da60a4e9c57e403b8eea00960018183004a016413f82f2804b00942a38086804b1c5400181831146021c13f81db00761bdc3bb807d0f6209ec14180250fe211e427c850109c604049038777004a1ec437b864d050a163406183e3017e02042044101a0060b4c5b9403ba5ca021c001818304fe1dc437b81db04f60a0c3f8807d0f62223434288f9095e11e427194d7156600ec07388a30c2617341f9858d086e0f8c080845b09ae15d41e48dbc89af0f246dc445b879236c21f9c58d010213b41af83e3982a301c6078c0b257a30321afc1c300ea24841cd881f12390c4e2ba8db88307021c00181832916121c39641838006021c0c1854706e21ddc03e916483070dc49ae935b10c2170c328408780060c4c0c1920b071a0e4c0ed87f3010d065e0ee8dcd0a1e2f9a043c003010e1a145648196858b250c16283e2832f060c1c688410e3a060c9058087032e1174001838d108647fc36d831303b60924321819d0eed0b1615983f2832f000c04386851592060c1c688410e3a021c00186850626060c9059309071a210c8ff845b032e20f40ed84fb0dd61acc36486430f1e141c3bb831f08660d7407d8393029a0dd43f882e91082228c162835e832f187c3728196897b0d74219845888b7060c1c68843107a482c47b8f0108ad114630d84d7182d107e1cd81c39142245c0e141838006060c8698086855f0abc92543e3927a403a179c1db0979060e0c18003010e1a1422d41838006021c34283131c3e05140c191ff0b4a050c1bf81db9f5e011a0c1c1db00060bcc0c180870d0a387c2e1864306260e2c13980e704f6)) (q (ReplayFast.packedGroup 6 0xe34082c3770789010e0018017020a05441c7805504f6010a0a8c017000621a445c4105800621a445c838c808721a410c864f074d009e7d78027008d005e003801706461554003801706461a2ca158777028a0f1200bc003002e1e3a013c7c113d1005e1108af4800f000c003920b26ba05ac1b8886d002e4da4851876911d20ed439982ee802f000c003886d06e205ac9ae80170ada009c0218de90c9e1da447492f28087000c003935d02d6005c013886d06e21da44748744804f0dc4521814508c9005e003816b26ba000c02180170b1a001c9058003020a4d743bb8027028a1b1c13f948b09b90416001800702d64d7402180bb86e2103a021c1510052065a003c003000e217c7e7936910ea010c2f785f3017604148d982830e161c4c3b48845111a4d541bb86910cf60fd46708458820b013c00140bb80063f3c2f9885f10ea4da41c994a9003e4fc444b40838b1a020c042c08505720ab48f5408387920202035cdbd062636c2021c003000e005c021806b08ba115c10a824d018e077c42f887526d20ce438986110d3e223203cc70b0ed101ae001936911b2000c42f887526d251ac14183390e161c4c38a8845111a0ddc1fc86911d56198c308869b02e1013e42f93d28087001c0019369002e163498483930a7252a4453801f009e060c03c9073063223e417485050086117442794490fda10dc16284888087000c9b488a720e623e41c994a9003e0c64282838d10860ddc984906f11160ad429c82e9030600642c680830086213c199845880874da4a54885f009e00641ae806b020a244c05d8043065102ee1af892101d501e61c6884110864da429c839310be059405d845d08ae512403c40bb87264da4a548019071a210c42f80bb01070cd442f8875032a42f403581051226116403cc8950c2100ee6f484ab00f2182a013c41b03762722003c027002e000c01d87772992001c1c99355071e068c9ce883d10820ddc04191b3012a09fc03b819511ce084c3bb858d010e17cc44b4083a73a4ebca64877704fe0dfc0ca81f9121e01dc47380830427131428940838eee163404188fb098a40f481a902d1efa411c7fd85110e523af20fcc1950eee151c75587190a0e222c0fd4007804e00ec00b800703f20154109815111b200c40ca84aa84271634327894b018611420fcc777071a21044a5871c8077001c001886900760e4c1c7884306ee0dd40fc4191945e0ab40c8403b804e005c00186f5007601541c5827b04fe51ac086403b800621a4013838d108606ac0038017007502ee1a8889e81630ae41568944810b3f8c1508ff48077163432783671296114401b82a1055a3f92003c017000e1ddc01d839326aa0e3c0d18377042500ee00b80070eee009c001814d028a02c4a358115010a0e2c3f9803a810b1ddc058946b02ea0e32003c02711ee005c0428393071e0ddc00380bb28d6084a003c38f0726000c05d828328d6158400390bd020a1162042c0270006005c0a68615010a08861c5840e810b0e341ba8003010a129416684fc810b0e340a2814d000621a447b85a10c0e236ca358007063d009e00b80850726009c3bb94bf1a25009e042838f0726009c1bb8375108620f40fcc0030c9e181c25288d90506076c01a4085802e009c0428777051e0a646894085800621a4013864f06ce252c83986f503b634443b4833900aa181c042873f0811001e1fc83770d32001a013c3d1002e009c1c9827f071e0ddc1c981db03f21ddc109c37f1d8e222c734420d894a0dfa0fcc38f06ee0e4c001828306fe115c0738007287a1172013c02703f20e2c1ba883d028a005c00184fd041a1ddc10984670075084e3bb81450b42181c2e7803a841b210441e85a1094a181c2e78eab0632115c28388e507ea2bea0fcc38d04fe07e2013c0c701a2009a0fcc38d028a000c2d081db10ca0bf200bc01703cf57440014045a622116200bc01706a6050c022419786e2193c27f417987260e3c1bb837e820f5124327860881ef088c3278dd281d30d4c0ed80d986ae073a04ac911057501ae34d882707821842022c01706ae000c1a981db039d00de03584c2802f115c22e82150006093406380d90c9e005c9ae816b06e2290c0a28114802f036432780170b962b2200bc4571e06000c22b81e710520364327845d042a213c6f7886503be16842da824d018e4c449fd83b7083217741c281f90be6183c23988972b221f541b28375020e05e41c58451002e00dc0388045055a0abc10680e9057e4412022c09517ae0f2c6114017802e084c022839b01ee065c65994c11b3501161578ff51f0e3ef47f98f6d008a3fba109cfa9054e3e920fcc5a10c22225445b41e781b2193c598935481b3115c22e8215049a031c06d845708ba085412680c7000621940ef80d91222079c412838e83cf21944a585a1028a0e9c44282d681b3000c22b845d042a077c06c886526224fec0f386911591079e2d085d30c16222c44a881683bf512477c817083af075c0ef84cf09aa49aa0efd011098e402a0ebc1df202505ee3448e0f02f653aa0e5c6ef0dd20424707855b0b21070e8968889208506ee2e7894a83570cc4594419988ce51ec2558813032b0384067835c810b1c7465a808482f71ac4356838682eb564465687d881eb2724a438087810e03d426c84cd09a640820abc4b72296) (q (ReplayFast.packedGroup 6 0x113c05a41878c864d6a0becdd702db05b448d417b89be1fb20bcd469022e0cda0b3c79d0f2e1f9c9c8415982b22c342be415190ce0ecc54b889a827b2dfc52e8af314fa2cdc1ec8b5e825b0b7412b41258db618e2088c07f0229042e46982e71131041e2218616820b192c0da40ff85c64cb407f40f99c7a071410e889c81ef070410d821d1135020660e90f31f9205f48a14025804a0202075c46d242503a635583fc800f04e4003803481cf04e401a8b0d0f2e1e743f382e281b31c9c75990a0809b1aa40968231009a576a05acfd121be132c3c340b1835a038a04ad1b328f61e5a047c48d118501ae035806881071b943e8406f8d122b12035c0b300b3032c0e2404f9dbe23bc70b40498dfe0a2c3a64007834e001a019c41f00e9009e76d8ee10aea3ab200bc85d2c05002e43287e51331001e27c87cc80070124001920b04fe050c001c0070006002c34491b1295e4eac0bd8ae906661a24123835d02121eb2005c0070006005c13f87bf20e601fc19c8393071a208476e8467107a22340f5800a803f023c0448a210a1e2c2200bc0070006076c41781db000e0fec37c801f0062000c19c88b3002e0dcc2d5884510be016200bc1db000e0fec37c80030672013c42f8a37108a005c22e824300660e4c38a80268067076c00383fb009e005c22e8243000628dc19c885f0df221140f5888d0e22009a00bc007009e482400181db10be0fec00f803100660e4c1b184fb002d012e2bb8dca8067013c0ed800707f600cc72b9209000628dc3b8833910be32ec37c8845003e00c4025819511ce0e2c0018a370eb23f3c42f800703a2225c34985f300de1634042808300d501be0ca850711ce3b0c0198e5706861634309806f121602540588952812b31241e48df280df11a47528c3e80b3193c228877704ea0f1407a404f83b6001c1fd8031009e0f140188275003e001c459864f01ea1142027c1db000e0fec001833911661ddc01888691179012e037838b02e9009e420883d108614646ec85d508f1005e330845880171164a3486bd0c21001e003801708ae000c005886d06e205ac9ae920b004e0ed412f8ded0dea0fb43b440278006482c1b888e909ca1c3c52140178006002c436920b002e114c13f8166802f002c0038003002e21b41b8816b26ba482c3b488e9076a1bd49fa40178c7a1a14272801719722232005c0070006002c013845708ba092412081df15921edc09e86e30dc21b5c40b84930c1100fe0c380ea804f000c074800b804e09fc003800303b6002c22b845d0482077c01f838f108620f452985d5082900fe003800b03b6009c001838b00aa039c08883690eee344a005c1db007e06541c78377108220f4421802726aa4e74003800300160ccc1fa845306ba16dc065810928061abc3eb87ad02e2222c308860f0f3a08343f6403f804e076c0038003071601540ca800b08a600fc04c811106d21ddc4a58547106500fe31e86850f29009e0138393236223642e8804a804f0e34420883d10860e4c003800306d2076c013845d2892294c04a871d0eee1cdca014027871a210441e8393000e000c005833308a60d74084836f0f5a015c48240178c7a1a140e5400b800e426c00140078006005c42f936910ea001c9ae816b06e20a3c3b488e91d7e23441da4007802e079c003865f0006005c42f887526d2002c38a88a68017005c001936911b223e4476802706460ce442b8299000e1ef44468fcf0c26217c43a906f04e60a0c38588450ed20d941bb8373024a0fe40d388f5086610d420c8171008e1fb444b86930be63aac27185290016089427d803f086e1e9c0278e051c0637fc2ce81fc809f1c6c02782cf07d224ec49389bf08921e143798e9a809f1c6c6588cdd19be0b1c62a403f886e304c1e48dba801711141c2845d09da0d0c027800b124200fa027c1911735011e27c8076804f000c0278017802e482c13f80268087022404780c701aa20b2013c143002f001c0138017008e000c021805908ba02d48d981cf0b1203e40ee40b5800e009c00b804300b257d2023cfaf16f2011a00bc0270086001c1a981db002e46cc05a8393071e4ebc04a80f703b902d600b802706a6001c3dc80432c0e02d406c80f79022177c05040d9a366077438a8198816b009c1a9804303b6001c3dc838d1082025438f4017804e0d4c0ed834f0086005c0018869094e0e1c34d80b5071e03dc42184590c9e0f0430540b5804e0d4c0ed8043000621a400b80072c0e041400184a5094e21a41a981db069e1ee4984838d1086210404a81ab01361254133881108421c32013c043000e041c01380d9021602d41c78841012a0daa05ac151236602d423384ab04fe23e205ac1dd04fe02d20a8c777004e0e344208095219903660038107004e010c00184a501b205e2013c08d01123ebc02384ef004d041e021800704aa0efc0838393071e4ebc1bb809503ba11bc1bf4107800e010c12a83bf01b246cc08393af03ba119c255827f0329041e3bb815081b3010c00b800700060364434810481b30e3404a88c08087005c0038003077e010c06c845d08ae065c08388bb071d065e44a865904b503661df804301b2000a0c1c71503b904161c5833905fa211408b864f0679010e1df80430eee001c0c18105071d060e00b83bf00060ce43278865074d05960ca865a82a3) (ReplayFast.packedGroup 6 0x56c23e4011815a1a3c0308169026a07d41979547156e0044338846a8073065c01c80510d8e04f201cc069032e00844338371007207f40a08147023a0a4c5154039803e008401394ab032e036c34780690e46219c1b88395007204ac0a0814b028e09ac324844d0c1a03ac2cc809d25ee001c0ad856d034e18d409e87bd078a4edc29a853d0eb20b04052817300924b8c02e806b00de150c08b804e80df221c2028ba7059e2fa2035d00724b6497c8b192650972154202ec79b0f460b2a01cc021032e007c013868f01b615bc1c994ab06b601a40e3886706e20e541c288b322ca1ef413d8649089a4edc02e8031024e4ac40fb9681169e4c6406e809b0a160a8c29a82e50e2a272401c8705036a0664673405d8f7a22cc347837100de0dfc07382c102b614d2013c111004d01260b9919f017d009e0108197003e050c01386830efa01a41b891650b5e0fea013c1970286007c0348021004e031c06a8ced0efa222c0ed819710ce008445980270092006406392df003e022c0a180d101de035403485930272017444b864f0a760e042fe80c280bb01a401381970272008400f8143018e03542c988b300921df4445805d0e722d4202ec1970042006406392df003e022c0a180d101de219c1b883b50c9e14ec1c08601018501260cb806906e208648b24027804e0124028c19700d20dc42d691648093065c0348371004e2ab401088b303fa09ac0338371155a219c1bf80a30a76089c0854027832e050c00f80690042219c0138621115a29ac3ed8441040208343608253111615940c688a5038a006c01880b307fd009e0cb837110ce0084459801f089a19240a1806903fa04ac0a0814704d618340758599013a16cc0ad856d027a0f9c05d93b71d8618d402880490eb21634061805d0a86045c01340519d8618d439c81570b1a01742a180270eda045a00fc19700420dc400f84392c720c940d98150803f01a4168802128f21a240cb886706e2333445991650dea1efc1f880990d9e04f413d87170e2601440358631018e4b7c11a85910bee17c420d801e80d70fc43df916505a2195c433864b020a176410c823f0fa208ba034c02100d21a3ca55813d032e026454a81fd028201aa034c19710ce0dc409e80690c424fa40fe83b1086200840a381411cfe09fc03580c719da4b7c6898197018e4b7c4338371027a18849f4802d04f628ac2a283b50e2a1c2c2fd8b5b0b1e030c1c040ef8112031c6844039a25a410c8da9181038600e4336406f838a5a02034c069027a065c010886706e2333413f814303fa050403580c701a6035496f93e90fda0ed451588970bfe211438581e680d709ec43383710d8e0bf41f380e5004603c2028c0511c5a03ba034c13d032e00840348faf2c721a5c0d986c680d304f4010806f032d01460ef806900a201aa037c06f10ce0dc4666827f04f61ec437b948b028602ec1048779108a00c40a081230772049c07f84412d021a3c2814027804e3b5475681e11dbd045e2a1811682730dc48b2411d83fe082a08bd19907ba085205dc7b1017503be08a820881cf1c3c07540bba916039a010c19706e203bc01080bb22ca16b445440bb8176065a077c021032e219c077813d27d24dd406983710d8e05bc1d940ef8042065c433837103fa04f41d883b5086205bc4748a430b4209fc02a82fd018e33b438580ee822309fc09e40efa5be344a031c5fb076900860cb886700420dc4190402183fa065c4338021027a0154031818b0ed1018e02a862110ce0dc40a28a7f1456054403193e904be11040ac8a6b06da09941f886c080c705340a28f330f5e04e444685c7108900860fe819710ce0084031813d00aa1bd43b44063832e07f4010828f10ce0dc403182971bda037401183b280c707f40cb886706e2018c08e811701dd018e0cb886706e228aa010c1fd004205340a2819710ce0dc40d6811104fe081c27a888e8043065c0a18021049e08840fe814506e204fc031836d22ca168c2e48227027a0dfc06893b702e602fc5118a0f146a282c51683d9143104fe50482db027e214a031c1fd028a065c433837100c621142d2813d06fe12ec335413da416065a031c1970e9607f2010c19706e207f410e836d0d0a0884466814d028a459423582270042161c259402183fa05140cb8371043a0db411088cd22ca11ac11385990d0a4eec0a18411046e1a4c0b982bd02be32d41bf80c7004204f4125884700c6288c51a92c31459057e0cb815f241508760fe819710ce10441108371028a05cc466821d107e11ac2d28227067e08c49ba866a84631ddc3c84227a9160dfc18c421d843a065a110c64d032e0dc40fe85c322ca07f40a28197082205cc2e1821d90ce0dc40774219805200b42d9421590a238e2078c83f06e219ac078829684271b641fb843f1135083610086c106b20354230420181964f720fed35d032d07e65858ff1053e40320dac5091cc614240da41eb8e2651e20f3c35b1a25077e113938483bb26944e787a083b71f6c68141cb88663d420e0c30510ca16a435b907911360d043f685d50ac63c1a0dac34719b106b613f87770401066622686451d423834167925681371bf4431859f01fe0b7c04d802f0b65004e3b08012832f000c05a419581ba037c21a85e2816b22fc6a4408186920202019c0b5007e00cc5e940b582fa)))) (q (q (ReplayFast.packedGroup 6 0x1bec3df8771004e0ed42fd92e4801f010401a815b08f614dc3ac837b04f200bc00e80db0f7e03ac43582930136405c13883b105b24f6467e80c500e6027421288310aee21f43d1860d0b32003c3e48112801f20c404e80c519fa14dc3ac827920fe1634007810481d700d402085370eee218443b8041006a14dc0ad80eb02a24bb2075c041006a14dc3bb886102b60dec37d802f0f7e41fc9a780ea822b05ecae0409d818a33f404e861d1af904166be81050d261a5457d8d86820b01cc2bb890b020a0a9c79c41058aee242c9fe8847109610aa039c0730c5503960e4918f039250b487340ab8f52083a023cded1aea4d2a01cc7bf063222c201ac03501b6112c602403581b604fc09a80e5180a218412786270cba1d7401c8169029604e4094803502821ea4037814509c2045a01ac04102d2054c09f86270cba1d742bb80e5180a21843df806f16c20704418814d01ee21fc082820f0f46062c05587410e3e0aac03d803504e60d94023825101221b44648892b0711011e0238173060e0642055c7bf0dee045438580ab1161062e242848d0e1219a2094cb6f180900e606d813f0c4e19743ae81350aee3014430804126d2050c0948497007223c44188815028216343d48f4b1e92083a0afc83f0df2057a0b7c7bf003a0a0424680ab06323b8a0afc86d07be1d6c01a415b8f7e1bec13c871e822737c48838113247e113c2094113856e044c770415190ce1c240ad40418082219c06d8c0506d221d427591f102861d643b8814b0c4e197409f849702a2056646b814082a302640204141828205640a8414382860f541e78bf8829347c4602414182b234ca09fc141079e0522082c37d020904f69528f3d095a11c433940d990e227ac45a80d880e70f7403940418082046606d8c04822351d43fa882b1046358a07fc6f7035103ce3d5941f0fed010606d886123e24b945b086130eb204d4313813d0f561974020936902d203cc107887f1102053435b959b028a045c1ed8d2c81e70bb4b1c837908720bd4acd404181b62d8432e8771027a04d497291f110c2044432380410072189c2bb8b610eb24b9430980ff01e61a4c09f40ff8aee1eac0a68635041e04fc4258695028501065b0877125ca21843d886f702de057c020831902321a2c2df867f26e614b4281826301fd04fe3d5834711d50106430815f0e3e04fc9b98843008104663d886f702de218418c937302e604641e683ea82e7097c3bc416f90c200bc3bc84f280c7018c33541398cba18b41e7813882d321240a5404180820f7a093c12705420ae47e34163890a12341ef415f90c2056e24785c1090e18ca074c2252b9902b61bc80ad24aa109c435940101d1052e0a583d5079e2fda0a6c14d07aa0f3c5fd415987aa0f3c5fa415187b62efa0a6cd3907b62f120a5cd3507b62f020a4c14107b62f2208bcbb9147e045a0a2c3d5079e28fc08b8be882872f0c1ed8d36825359341ea83cf02522fca0a0cbff07aa34f209fca2b26ea4fa41d980dd02e504f609e83db079e2e8209ed5cb193504e631b862917ed04d609a83db079e2f1a09acd3b07aa2ff2094c61d17f1039607283db079e2e1a072cb8d07aa317a011c0231bda54ec515402387660ec4072802282472184017829709e504860908122824f46dc1568fc4824725543a18fd682430acc15082b91fd9047e0ae83ee823b343c17d411990c220fc421866a822f220410741139c863b6c73d863b192904463d281af05d9042e08480e30b060d72082c5ad025103c62088867042502b6213823a80cf02b4347924300ce07d2077c86504b6225a073c11329dd030e35c87e914b1019e08c8eb080bb017403381c4817f168c30288c881770f5c5de40b38c5e33da04dc701013502c6465959c815f56b444b40a5970e102c5dc40a3a95e1a2427b80b0809311fc3aa402780921e32007c00f004e37aa04ece4707a64fca046c4ed141500aea4583190efe00aa039c3d71a8101be43384390dbe58d2035c5bd2502047c0908b9680d32254365879680b32c2c0fc8fde8057123c24380ae801f0164037802b0862219c0079605034201aa007c05900d201bc2188867299a0cd4437800f0f7e0d4c1a8872106024bb423a8ee30112227a007c05900d201bc4338431001e01aea35831e801f277471b800e80cf1a9cabd405d848e1a244e9402b80de01a402c802b0dea028c1a88073123201743df8315011a1bd4039886b2122121c04e8ee300d609b202ec0a30f7e00ac37a807300de0d4448c8315069a0164435806925da4c7c175805d111a019c34840a380de00ac02c89dd28d6036a015c06f00d2016421894cd1406146c0078459042e239c0158386801f10c443394cd066a0c044038d75001e0cb204ec2d9088d026e1bd80a280df0be402c406b8b8a2232034c0592916036a033c379029256ba02ec88d2b5e589c12081be80b3009c029c3cb07c20f5c5db40518bca1152027c86908790126a0082910af1009e4378010803f19f433a4011832e0dc40108069003e00447d796392c6a06cc013816305b2127c086803990ce10e411d40278872014c0cf4011803e065c01080270d1e00443be92e70285004601080270d1e52ac034819710ce0dc406d8039015a07f40a081470c1a01240308169026a00440fa832f06c2126402c404982820dc413b806708ee) (q (ReplayFast.packedGroup 6 0x1fb447380b906762e843df8310806f021c0348bcf142613c40348bcf0ee21fbc5de8715276e003ca5f8bc9176e0a343898bbf0ae61d6442d8075012200dc3e286f3014a0bfc5e3407580d22f3c3b88bc90fde2ef438a93b7001e2edc14687130e162efc2b9875910b605cc01b80a50b1a48c403a847f00fa18fc5e040a58c8619045e088cf178500de5dc8bbd006e1634a3c82e1170e2f1407b81a51f7a467426791a280d321bc029400b838e2194005831b0149002e029876b0ae61ea42868bb70166002c37b87b1176e2194a678bc9017a1f0cae0934b16e61e5c034842d04da376c1c183e4817b0a343fa811113a220740ec40b38f9e02445de85730f5202cc3ac877117921c9c4e68398816720140b08bc703da2f02058cbbd0c26188c05980bd178501b6058806c81f33e642f08f7e81eb1b4c8d8402181ea000c010805281eb01cc010c77500410346039800300a70344039800300a5013e12482410396013a079c3c300062ff2075c00f0bcd031e063800301bb2d84079404b8ae2012a010c00f01d603740108b6117cd013e16880e280430374075804f077a2d840108bce81e703ac0684053801e014c72540dd801e037402940f1992e346cade86cc81d70f245b0800f01ba014c69540dd8006031a069c00f07aa325a062c131025e3472043c00f010d013e06380c50d122ba49d58247295e0ccc06994eb0446038c07d81f510f22254449961b009d0346007805301a22f3a069cae9275652bc0628109085103461de8be680bb225c02e80a39076028a062c689018e037c06293ab01c203548d8810a818f2d8403940c596c201cc35994ea80b71a1c02d40bb8d6e542205acbcd015b281c056800f00a62f3a056c77510ea21ec41c885f0f66191a054c00f176d021e6ee8086814f38fc86487830ce90286354830d0682226a037c4bd08b9013e18680f8808b02643df92c702561b540508a270e0e177c02285b92bea05fc2c4806f039e191a022c0990f7e2234963812b0daa02842ef8a27014e0a043838537008a1bd438c852b0a6602a402789c9002e21d432740a990c6072ca668766809f159cb1f804f021a16ec2778097086a1afa022c12b0daa4b1c09d93cb0f7e223405085df0e0e14dc13487c50ebe011438c80a90a5e106c90690472512132c94d40a99072210485780ac808b4b1c09586d50f7e22342ef80a7050214dc29980a9008a02b60a784ef069a185c218887500a6147a022d2c70bbe1efc053828102561b5444680990d0214cc054804509de12d4137404582764f2c13487c5015a224402288e6815b1f1c1b3864f0a3e1d8c94e40a9944e0f1c59f83030d41029e3df8f8f0a6e029c3a787070361029e5a58839083a1efc7c794bd0a6e02a444680a70a660d344418ee281532d2c41c800f117e21d46a440a7911a14cc18b40a18142318409b8d468143150463f812f181102762ad8568803b0074087409b8116000c007808d0bce2ef2046c3bd07aa003c5ea408b801e0a9201dc5a10c7e217c4558baf090e00ec1d340898d12016a043cbb707862eea039c00f016900a616980288083216c16e80412a1101be04380a102ad018620b80f28083087c09640398e6e4e9a01ac03500722e9a016c0dd005900e61a58345176500d61a38345180500b60658360803f1b6c670801e80534d2c14495c08047216c0118106804f0b0c775934a8047037c35a81148033047c256400f803200442258371001e522c06a80d301a2031c0148a8b0022219c97283e723e20ed42fa81148033008c007848b10c24f4c011800f091647c4a4580d501a6034406380190fda2a2c96f813f0c4e009c1b481350b2a19742bb802d0f8a28d41ea8090805b493c156903e804f008c007848b23e204fc063801925be035406880d329161fb4044802d0052022c54884b102864b94ae082d50cba055409484970db6066c0f8808c8047003c011844b0006009a011c003001e008c013c02707c20f5c5094027947a0f545554023801e0354069948b23e21fb4a66400f804e003c011920b02d609ec0af831c8047008c013c00f299e0042011c00f0022003c430837126ba008c13d920a801f009c01c800e804f009c007804100c2428c60287bf1f1e02b428e8035275619e4185957a806b003c03090a3004e21ac02087bf0dea1c643da8f8f05023014383842f0c96054c95b822d074a0e84004845904820e7c07a803480c3009c3b88118804f003c013803986d20462013c02721460462013c11910c2003c43b91f1030e1d6402087bf01b6050c09f86270cba052c24b8411004e056c023811d087e0564208868701e214fca1c80a71bb2038a013c13f0286125c42a800f030e052c8f8862710c221dc309875908f61c245a684e709b626043498573136e570426f81410f86048c0b180ed050e28aa007c11900e621b443a8771001e01cc9b491f10082009c0ad80db026a189c32e8139029615dc01c82810e164edc03081410b1a1ea423f90211ab20aac119933106f2053488b95e5032628fa030c00f258e010201cc0730082003c037815b0f7e1c7c01c80a902bd009e3b8800f00e64da48f880410f7e1c545b280db026a189c32e80270aee0184033c58d01090186030806680e7036c020800f034204a201ac0bb182d003e06d8149006a010406d800f180a21b41bd853704f2) (ReplayFast.packedGroup 6 0x48242c6800d0e2a026c47f808500960f24012400d8006003c003801100b622cc323804f2412163447f802720e60104006809a808311cc02c91b3008a1ec418c837302cd00361ad8436800f003c001804100222d84013805b009e093c023884106ea0ddc1b988ff00ba09fc389871505060e2c1ad888d09da00bc00680430126001c1bf8647008a00cc2918eaa808b013c00892af0baa0452006c003009e016c008800f004e2d8402388ff0082017413f824f071613b401a802f06b61c541bb8373009a1634ade80250092011485880e5236609f4006405d82420d6c03f90730726023c0dd404780222d84001800f004e016c027885b23aa0d6c023864702ee017498483910f1e4eec2e7858d0092026a02ec04f0022216c38a827b05061c2c42285a50b4e0cac132822705aa0452023c003009e47541ad800f00222d84013805b008e0e449dd8120808f004442d870b108a05d42f68faf21c65422018c00f006100a65b080290ff24c22018c03100063552018c05b0062482c00894cf16c20dc442d827b0e16011c031403187b600c202dd2e500210166008885b0baa2d0a028c7ab041d013e3ff8010809b43ec1fa950880830044972804102f24d52024c00f25ca01041278032808b011480582ad243501161538180807b0da401e81d710ee217416488030e9100f6063836910e6011401e804923ea47ec25c91f7279a0482024c04902fa003c02682ad2441013639f94be80930da400782ad04f6533c14c82c9030900f643980450c861b0c8088fdb20161b9436c8fc9202a080c141870b0e2651e43b4803d1f163dc40c7908503a611fc5c9404586d205b43b88176807707bc0f2888d061e06340374037819e03543f280ee80632f7c01880f3001500c61de8bde805f022c001808d001500ae001800a800300042ec4021801e377200fc6370091006e1028652802b1dc465a4009801e348c1e48bc680030024a678000801b322c63b8b910102315a000d4cb0d52003428a801f0002002442d950909be005440088090b16118410d801a802b002400686a90a2a19f400f8ac50229000600086a90029007e354867d0aae15740f4401b80021aa40ea849b04510036007802100021aa433e800d0cee19cc108883b1136095c050830d24f606dc03b85e90fd9003600086a9001a0056ae08072801b008433e8563001a270a009cddd07b60f2468b400d8d52137c004c0730003532c354867d01ae007c00082470482105412481e3039a038ca84889b113a1f9c41d8ef5016e3384018850500121b9c12380130c95002600f86a90002091c33e80d704820734a658415113a092407187e7113620ec77a8ce10062141400d80b7109a1f8408d95091406078c053804f0dca1b7449a8525075a4b7c1cb800917ca2f9c00a8be10eda0362000c01f00561aa406b867d0a2a00dc00080af113a10d42f281bd0a9200bc036927916e5000601b8515003e035c354867d0076032c2a48001019201b411440018cfa00ec01b80d703f61aa42a4800d056200043258065017d000633e86a91406145401d803701ae07ec05380cb039a033400f858b0fda1e2409e80030a92181407e8103001a1b242b5885b0372211449f8153004e16c4338875909da0004976846302410006026809b008a00045c9404d973200046084045813600045ca8001092e23545c8403b801a007c0158050801b00dc28a801f0d52532c4048109001a06740ca804d0b2100de28a86a9006e4f0444d889d066a042405140378a2a007c01583550bc9007e01586a901ae19f407080cf01be007c28a85570afe157402e81cc803f030c06f80cf01c200ac3548a0301ae19f412381cd0aae158c6ec80e70dce2274008883b003e114c017801b053a4bac4a88120805719f48d8400b80161ef4a5b802b1782002c5098bbd016218b4678805b179d00ae01594cf00a500ae00587bd269e2f2400580b500562f3c52789e512fa279c0439209170e2f0426080ad178a01ac43f949f08f603045d087770a8e0112015c03706862f24043800b24122e1c3de80b51426216c1a38ba125ce157c3438bc5178e00ac5dc80f7034a036c18f845d176e009c21a839f177a0a342bb91a0806f2f245e084c100a600dc02995b5001648245c380b500562ee4440803b00c2157c5d0403b810e002c9048b8700a600ac5dc8bc5034a216c07b8881179256d405a8a1300c22e849738687178e036c5db8027177a0a348d38577233610848d04037810e002c9048b87016a1f0c3e295c1269653340488693083210b45db80ff17721e4c5e2400b80162f3406e877500a5002e0348bcf16c201a45e7800b0057284c2788086801700dc5df8069179e2ef42b987710eb2216c509807d0056021c218805900162e1c04481d100762f1c5e28bc10c5a077423f8f2080b310c40138bc9177a216c5098bc311e2125c03a88972472409c352805880eb088c2188433004e48e4813839d00b100ae5df8069179e01f45de85730ee22f243ac934b0f8600ac5e1885501da26cc4da897d13a237040c487fb17822f1c1a3868523622e82015c069179e4d2c3e195090d261bc45df803700fa2ee45de87710eb21fbc84d80bb178e16345e281891252273c4eb8bc1137626ac03a94f10f621bdc015831902022d9404a842280fb1dc45e4828d015101d65e487ef0122))) (q (ReplayFast.packedGroup 5 0x14c97283c9018e003c00a86470d1a005c4468019001e1dc43ba87130022019a00cd209001900561ea8013001a00141238009044a014c97286130792031c007863f1a3a00549048d1a802b1d6400f896313520bc43ba8d28800b004c006805325ca0f240638873001e0f54540845d08b200542768ea701d618fc002401581d6014c009800d08ba005406380190d4a0424009805308ba0f2422c8333001e0f54540809d2b8100660388459001e51a41e483d525ca3e9c00b80090c82190ca7588792aee5254758803e802f15dc2b88d292956346a00ac0fb00750016199800f09da38fc10f85f10bf207cc0f881710356222c347800501f64c7c11c883501c500361e483d500a6004c972800f18b6003400a84ed01d601c400b863f0c82008c004822b1f05005e7538458802b03ac00683c9018e0f5402992e5001e01c400c93110012005c31f8023002a555c69485771f29005600783c900a6004c972800d07aa031c03880192622005c31f8023109e1dcc14d80151f0e0d4c1538f8a8033190432186db0c06347c01180f91f2200e4ae0401580e20f2400783d518b6034c20b800d018e014c97280150c82190c36d86e50c06347c68e8023013e3e1c07c898505423e444808f85260a03a40c180f0802b01c4006800f07aa0f2454080c700a64b944279311002e18fc0118f87054e3e2c5c18014802f031c029800f0c0600563ba83d500120f2400795570e6234a2006c0c700a64b94007801d02a6173c2e6801526d2190c00b884f262203ac7488295001a048411c881102c9004e0078012802f054c2e691b0802b026c00a93bb0c7e003c77786430b9a173c0ae92e72276163401f8019292a58fc00b8896802b4eec2e7801d0c863a4400783d50792002462d822b002a0a6409340239f7e0314636813318b5004616194c908ad003608f84a8800f43647c082a921b9000600780010022001c5b081eb004a000402a80070022216c275807916c10006003801100064b94027885b26120004006802d01ea095a006c00700024c2404d9237004500060088007004a4eec001800d009e0d6c04d92e510b64c2409283690ffa2d84a678177005234440008099004651e40a38711010600ca011c0250022216c0148d11000e0da4a67817700064b9409293bb001a1ff4275804f04b2015c113802280530044003836910b6533c0bb800325ca049401293bb001a1ff45b0804f0e121bdc011c03300461b6426f402587260044003800325ca216c9aa812506d21ff45b0804f04e64edc276802f04fe0d6c01a87150079001e0088b610ee2001a006c0290021001e008800f004e2d84018804f000e) (q (ReplayFast.packedGroup 3 0xe0058021001e533c5b0877501361d6400283bd07aa212c1c2842d17c22f445f28407000613ac1b48bd917b6125c46b809917ad000e0078005085a2f444408b610eea2f94a6781a3086a009c3ac92e50c26216c5ef80ab17ae48245c48051041e2e8c3d180930abe05bc5f1864702a6008c001801b00f600dc0d28097000d002e1de800f07aa2f9a001c003077a002c1e4802a8007003c005800317b9002e007800b1b4e0f3c0008d2080170f0c1de80011a7100160058001000a021a005c85b001e0004002800b077a285c18f4009800a002a001c003000b004c00293db00bd001607583d50026003400282470012) (ReplayFast.packedGroup 0 0x1a221bc00180010011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38850 : (runProg 6 (evenMask 217) (s38850,get4 s38850 0) p38850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h76 h84 h94 h100 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38850 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z2907,Z6822,(R u1 Z4 1)⟩,⟨(R u7 Z713 7),Z3881,Z7547,(R u7 Z713 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4834 u76 76),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2230,(R Z5523 u100 100),Z2230,Z2230⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u62 (R u57 Z3131 57) 62),Z6925,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u114 Z909 114),Z4256,Z7801,(R u114 Z909 114)⟩,⟨(R Z1735 u50 50),(R Z4993 u100 100),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u126 Z2382 126),(R Z5675 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z366 71),Z3458,Z7079,(R u71 Z366 71)⟩,⟨Z1102,Z4458,Z1102,Z1102⟩,⟨Z1914,Z5283,Z1914,Z1914⟩,⟨(R u121 Z2548 121),Z5957,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z551,Z3712,Z7288,Z551⟩,⟨(R u121 Z1280 121),Z4722,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2059,Z5392,Z2059,Z2059⟩,⟨Z2741,Z6732,Z2741,Z2741⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u57 Z2937 57),Z6858,(R u65 Z24 65)⟩,⟨(R u71 Z749 71),(R (R Z4004 u76 76) u100 100),Z7583,(R u71 Z749 71)⟩,⟨(R Z1577 u63 63),(R Z4856 u76 76),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2249,(R Z5590 u100 100),Z2249,Z2249⟩⟩,⟨⟨Z272,Z3318,Z6965,Z272⟩,⟨(R u28 (R u20 Z972 20) 28),Z4299,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1791,Z5198,Z1791,Z1791⟩,⟨(R Z2425 u63 63),(R Z5703 u100 100),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),Z3525,Z7158,(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),(R Z4504 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,Z5319,Z1951,Z1951⟩,⟨(R (R u114 Z2612 114) u122 122),Z6269,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨Z599,Z3757,Z7327,Z599⟩,⟨Z1378,(R Z4768 u76 76),Z1378,Z1378⟩,⟨(R u121 Z2112 121),Z5432,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2772,Z6749,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 Z2962 121),Z6878,(R u1 Z41 1)⟩,⟨Z794,Z4060,Z7619,Z794⟩,⟨(R u127 Z1598 127),(R Z4886 u76 76),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2274,Z5614,Z2274,Z2274⟩⟩,⟨⟨(R u7 Z314 7),Z3359,Z7037,(R u7 Z314 7)⟩,⟨(R u28 (R u20 Z988 20) 28),Z4336,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1826,(R Z5223 u100 100),Z1826,Z1826⟩,⟨Z2449,Z5745,Z2449,Z2449⟩⟩,⟨⟨Z472,Z3606,Z7190,Z472⟩,⟨(R u71 Z1175 71),Z4571,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,Z5349,Z1977,Z1977⟩,⟨Z2651,Z6509,Z2651,Z2651⟩⟩,⟨⟨Z649,Z3808,Z7428,Z649⟩,⟨(R u28 Z1398 28),(R Z4789 u76 76),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2164,Z5454,Z2164,Z2164⟩,⟨(R u126 Z2818 126),Z6774,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z3048 121),Z6897,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z843 65),Z4194,Z7673,(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z4940 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2322,Z5648,Z2322,Z2322⟩⟩,⟨⟨(R u71 Z332 71),Z3424,Z7060,(R u71 Z332 71)⟩,⟨Z1064,Z4380,Z1064,Z1064⟩,⟨Z1844,(R Z5251 u100 100),Z1844,Z1844⟩,⟨Z2493,Z5786,Z2493,Z2493⟩⟩,⟨⟨Z506,Z3654,Z7233,Z506⟩,⟨(R Z1233 u84 84),Z4654,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u71 Z2018 71),Z5370,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2674,Z6703,Z2674,Z2674⟩⟩,⟨⟨Z679,Z3854,Z7489,Z679⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z4808 u76 76),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2207,Z5483,Z2207,Z2207⟩,⟨(R u127 Z2860 127),Z6800,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2914,Z6827,(R u1 Z12 1)⟩,⟨(R u7 Z720 7),(R Z3974 u76 76),Z7554,(R u7 Z720 7)⟩,⟨(R u62 Z1509 62),(R (R Z4839 u76 76) u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2237,(R Z5528 u100 100),Z2237,Z2237⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6933,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z921 20),(R Z4266 u100 100),Z7817,(R u20 Z921 20)⟩,⟨(R u114 Z1755 114),(R Z4999 u100 100),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u126 Z2390 126),(R Z5682 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z370 71),Z3472,Z7111,(R u71 Z370 71)⟩,⟨Z1109,(R Z4472 u100 100),Z1109,Z1109⟩,⟨Z1922,Z5294,Z1922,Z1922⟩,⟨(R u114 Z2589 114),Z6007,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨Z555,Z3718,Z7299,Z555⟩,⟨Z1313,(R Z4736 u76 76),Z1313,Z1313⟩,⟨Z2072,Z5398,Z2072,Z2072⟩,⟨Z2748,Z6736,Z2748,Z2748⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z2941 57),Z6864,(R u65 Z28 65)⟩,⟨Z770,(R Z4014 u76 76),Z7599,Z770⟩,⟨Z1581,(R Z4861 u76 76),Z1581,Z1581⟩,⟨Z2253,(R Z5596 u100 100),Z2253,Z2253⟩⟩,⟨⟨Z290,Z3322,Z6976,Z290⟩,⟨(R u20 Z976 20),Z4306,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1813 u100 100),Z5204,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2430 127),Z5713,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z436,Z3534,Z7164,Z436⟩,⟨(R u7 Z1146 7),Z4520,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1959,Z5324,Z1959,Z1959⟩,⟨Z2632,Z6323,Z2632,Z2632⟩⟩,⟨⟨Z621,Z3761,Z7337,Z621⟩,⟨Z1385,(R (R Z4772 u76 76) u100 100),Z1385,Z1385⟩,⟨(R u121 Z2121 121),Z5436,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 Z2786 62),Z6753,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u62 (R u57 Z2971 57) 62),Z6884,(R u65 Z63 65)⟩,⟨Z804,(R Z4076 u100 100),Z7623,Z804⟩,⟨(R u28 Z1612 28),(R Z4898 u76 76),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2291 u76 76),Z5621,(R Z2291 u76 76),(R Z2291 u76 76)⟩⟩,⟨⟨(R u71 Z319 71),Z3376,Z7042,(R u71 Z319 71)⟩,⟨Z1024,Z4351,Z1024,Z1024⟩,⟨Z1830,Z5236,Z1830,Z1830⟩,⟨Z2472,Z5753,Z2472,Z2472⟩⟩,⟨⟨Z484,Z3613,Z7196,Z484⟩,⟨Z1197,Z4584,Z1197,Z1197⟩,⟨(R u7 Z1987 7),(R Z5354 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2658,Z6633,Z2658,Z2658⟩⟩,⟨⟨Z653,Z3824,Z7461,Z653⟩,⟨(R u28 (R u20 Z1402 20) 28),(R Z4794 u76 76),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2171,Z5460,Z2171,Z2171⟩,⟨(R Z2846 u63 63),Z6782,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3058 121),Z6901,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z851 65),(R Z4208 u100 100),Z7705,(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z4949,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2330,(R Z5658 u100 100),Z2330,Z2330⟩⟩,⟨⟨(R u7 Z336 7),Z3430,Z7064,(R u7 Z336 7)⟩,⟨Z1074,Z4403,Z1074,Z1074⟩,⟨Z1879,Z5258,Z1879,Z1879⟩,⟨(R Z2503 u128 128),Z5812,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z518,Z3670,Z7261,Z518⟩,⟨(R u57 Z1242 57),Z4666,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2023 71),Z5375,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u20 Z2684 20),Z6716,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z689,Z3861,Z7495,Z689⟩,⟨Z1469,(R Z4813 u76 76),Z1469,Z1469⟩,⟨Z2213,Z5490,Z2213,Z2213⟩,⟨(R u127 Z2868 127),Z6805,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2923,Z6834,(R u1 Z16 1)⟩,⟨(R u71 Z733 71),(R Z3986 u76 76),Z7560,(R u71 Z733 71)⟩,⟨(R u62 Z1516 62),(R (R Z4844 u76 76) u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2241,Z5539,Z2241,Z2241⟩⟩,⟨⟨Z247,(R u127 Z3255 127),Z6939,Z247⟩,⟨Z954,Z4280,Z7828,Z954⟩,⟨(R Z1760 u100 100),Z5017,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2396,(R Z5688 u100 100),Z2396,Z2396⟩⟩,⟨⟨(R u1 Z398 1),Z3501,Z7124,(R u1 Z398 1)⟩,⟨(R Z1124 u94 94),(R Z4480 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1928,Z5307,Z1928,Z1928⟩,⟨(R u114 Z2598 114),Z6143,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z559,Z3735,Z7303,Z559⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z4740 u76 76),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2079 u100 100),Z5408,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2758,Z6741,Z2758,Z2758⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2945 57),Z6870,(R u65 Z32 65)⟩,⟨Z777,(R Z4024 u76 76),Z7607,Z777⟩,⟨(R u127 Z1586 127),(R Z4866 u76 76),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2257,Z5601,Z2257,Z2257⟩⟩,⟨⟨Z295,Z3327,Z6987,Z295⟩,⟨(R u20 Z980 20),Z4318,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1817,(R Z5210 u100 100),Z1817,Z1817⟩,⟨Z2434,Z5727,Z2434,Z2434⟩⟩,⟨⟨Z453,Z3583,Z7170,Z453⟩,⟨(R u71 Z1161 71),Z4535,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1966,(R Z5340 u100 100),Z1966,Z1966⟩,⟨Z2642,Z6407,Z2642,Z2642⟩⟩,⟨⟨Z629,Z3784,Z7383,Z629⟩,⟨(R Z1389 u92 92),(R Z4780 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2128 121),(R Z5443 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6759,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z3021 57),Z6888,(R u65 Z67 65)⟩,⟨Z808,Z4092,Z7628,Z808⟩,⟨(R Z1630 u64 64),Z4923,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2295,Z5627,Z2295,Z2295⟩⟩,⟨⟨(R u71 Z324 71),Z3385,Z7049,(R u71 Z324 71)⟩,⟨Z1044,Z4355,Z1044,Z1044⟩,⟨Z1834,Z5240,Z1834,Z1834⟩,⟨(R (R Z2480 u46 46) u64 64),Z5759,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z3632,Z7200,(R Z488 u76 76)⟩,⟨Z1222,Z4603,Z1222,Z1222⟩,⟨(R u7 Z1995 7),(R Z5360 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2662,Z6653,Z2662,Z2662⟩⟩,⟨⟨Z658,Z3828,Z7470,Z658⟩,⟨(R u28 Z1406 28),(R Z4799 u76 76),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2180,Z5468,Z2180,Z2180⟩,⟨(R Z2851 u63 63),Z6788,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3092 u64 64),Z6911,(R u20 Z161 20)⟩,⟨Z859,Z4224,Z7714,Z859⟩,⟨(R u65 Z1700 65),Z4966,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2339,(R Z5664 u100 100),Z2339,Z2339⟩⟩,⟨⟨(R u7 Z341 7),Z3445,Z7070,(R u7 Z341 7)⟩,⟨Z1079,Z4414,Z1079,Z1079⟩,⟨Z1894,Z5264,Z1894,Z1894⟩,⟨Z2507,Z5833,Z2507,Z2507⟩⟩,⟨⟨(R Z540 u76 76),Z3677,Z7268,(R Z540 u76 76)⟩,⟨(R u121 Z1265 121),Z4699,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2041,Z5380,Z2041,Z2041⟩,⟨(R u114 Z2694 114),Z6720,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R Z699 u94 94),Z3868,Z7506,(R Z699 u94 94)⟩,⟨Z1473,(R Z4824 u76 76),Z1473,Z1473⟩,⟨Z2219,Z5501,Z2219,Z2219⟩,⟨Z2884,Z6811,Z2884,Z2884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2929 u128 128),Z6838,(R u65 Z20 65)⟩,⟨(R u71 Z742 71),(R Z3996 u76 76),Z7576,(R u71 Z742 71)⟩,⟨Z1553,(R Z4850 u76 76),Z1553,Z1553⟩,⟨Z2245,Z5562,Z2245,Z2245⟩⟩,⟨⟨Z267,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6946,Z267⟩,⟨(R Z967 u84 84),Z4295,Z7844,(R Z967 u84 84)⟩,⟨Z1779,Z5194,Z1779,Z1779⟩,⟨Z2406,(R Z5698 u100 100),Z2406,Z2406⟩⟩,⟨⟨(R u65 Z418 65),Z3519,Z7152,(R u65 Z418 65)⟩,⟨Z1129,(R Z4494 u100 100),Z1129,Z1129⟩,⟨(R Z1945 u46 46),(R Z5315 u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6213,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨Z564,Z3741,Z7314,Z564⟩,⟨(R u28 Z1347 28),(R Z4746 u76 76),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2083,(R Z5419 u100 100),Z2083,Z2083⟩,⟨(R Z2767 u125 125),Z6745,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z2955 121),Z6874,(R u1 Z37 1)⟩,⟨Z783,(R Z4040 u76 76),Z7613,Z783⟩,⟨(R u127 Z1592 127),(R Z4876 u76 76),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2261,Z5608,Z2261,Z2261⟩⟩,⟨⟨(R u7 Z304 7),Z3351,Z7022,(R u7 Z304 7)⟩,⟨(R u28 (R u20 Z984 20) 28),Z4328,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1822,Z5215,Z1822,Z1822⟩,⟨(R u127 Z2441 127),Z5734,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z461,Z3593,Z7182,Z461⟩,⟨(R u71 Z1169 71),Z4556,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1973,Z5344,Z1973,Z1973⟩,⟨Z2646,Z6431,Z2646,Z2646⟩⟩,⟨⟨Z641,Z3801,Z7405,Z641⟩,⟨Z1393,(R Z4785 u76 76),Z1393,Z1393⟩,⟨(R Z2159 u46 46),(R Z5447 u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z2812 126),Z6764,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u57 Z3034 57),Z6893,(R u65 Z71 65)⟩,⟨(R u1 Z814 1),Z4112,Z7662,(R u1 Z814 1)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z4933,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2318 u46 46),Z5634,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨(R u71 Z328 71),Z3412,Z7055,(R u71 Z328 71)⟩,⟨Z1054,Z4362,Z1054,Z1054⟩,⟨Z1838,Z5245,Z1838,Z1838⟩,⟨Z2485,Z5771,Z2485,Z2485⟩⟩,⟨⟨(R Z492 u76 76),Z3647,Z7221,(R Z492 u76 76)⟩,⟨(R Z1229 u84 84),Z4636,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2010 71),Z5365,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2666,Z6679,Z2666,Z2666⟩⟩,⟨⟨(R Z675 u46 46),Z3833,Z7476,(R Z675 u46 46)⟩,⟨(R u28 Z1410 28),(R Z4803 u76 76),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2187 u122 122),Z5474,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2855,Z6794,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z3121 u92 92) u122 122),Z6919,(R (R Z190 u84 84) u100 100)⟩,⟨(R u114 Z897 114),Z4244,Z7782,(R u114 Z897 114)⟩,⟨Z1706,Z4987,Z1706,Z1706⟩,⟨(R Z2346 u125 125),(R Z5669 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z3451,Z7075,(R u71 Z362 71)⟩,⟨Z1088,Z4440,Z1088,Z1088⟩,⟨Z1903,Z5270,Z1903,Z1903⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5848,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z545,Z3696,Z7278,Z545⟩,⟨(R u121 Z1274 121),Z4704,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2052,Z5386,Z2052,Z2052⟩,⟨Z2719,Z6726,Z2719,Z2719⟩⟩,⟨⟨(R Z704 u94 94),Z3876,Z7516,(R Z704 u94 94)⟩,⟨Z1490,(R Z4829 u76 76),Z1490,Z1490⟩,⟨Z2224,(R Z5509 u100 100),Z2224,Z2224⟩,⟨(R Z2902 u64 64),Z6815,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2908,Z6823,(R u1 Z5 1)⟩,⟨(R u7 Z714 7),Z3914,Z7548,(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),(R Z4835 u76 76),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2232,(R Z5524 u100 100),Z2232,Z2232⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u62 Z3181 62),Z6926,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u114 Z910 114),Z4260,Z7808,(R u114 Z910 114)⟩,⟨Z1743,(R Z4994 u100 100),Z1743,Z1743⟩,⟨(R u126 Z2384 126),(R Z5676 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z367 71),Z3469,Z7089,(R u71 Z367 71)⟩,⟨Z1103,Z4462,Z1103,Z1103⟩,⟨Z1919,Z5287,Z1919,Z1919⟩,⟨(R u121 Z2550 121),Z5959,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u28 Z552 28),Z3713,Z7294,(R u28 Z552 28)⟩,⟨Z1282,Z4724,Z1282,Z1282⟩,⟨Z2064,Z5393,Z2064,Z2064⟩,⟨Z2743,Z6733,Z2743,Z2743⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z2938 57),Z6859,(R u65 Z25 65)⟩,⟨(R u71 Z751 71),(R Z4008 u76 76),Z7584,(R u71 Z751 71)⟩,⟨(R Z1578 u63 63),(R Z4857 u76 76),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2250,(R Z5591 u100 100),Z2250,Z2250⟩⟩,⟨⟨Z287,Z3319,Z6966,Z287⟩,⟨(R u20 Z973 20),Z4300,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1803,Z5199,Z1803,Z1803⟩,⟨(R Z2426 u63 63),(R Z5705 u100 100),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),Z3527,Z7159,(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),(R Z4506 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1952,Z5320,Z1952,Z1952⟩,⟨Z2613,Z6271,Z2613,Z2613⟩⟩,⟨⟨Z605,Z3758,Z7328,Z605⟩,⟨Z1379,(R Z4769 u76 76),Z1379,Z1379⟩,⟨(R u121 Z2115 121),Z5433,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z2774 62),Z6750,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z2963 121),Z6879,(R u1 Z42 1)⟩,⟨Z798,Z4064,Z7620,Z798⟩,⟨Z1600,(R Z4887 u76 76),Z1600,Z1600⟩,⟨Z2280,Z5615,Z2280,Z2280⟩⟩,⟨⟨(R u7 Z316 7),Z3372,Z7038,(R u7 Z316 7)⟩,⟨(R u20 Z989 20),Z4340,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1827,Z5224,Z1827,Z1827⟩,⟨Z2454,Z5747,Z2454,Z2454⟩⟩,⟨⟨Z473,Z3608,Z7191,Z473⟩,⟨Z1182,Z4576,Z1182,Z1182⟩,⟨(R u7 Z1981 7),Z5350,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2652,Z6513,Z2652,Z2652⟩⟩,⟨⟨Z650,Z3809,Z7438,Z650⟩,⟨(R u28 (R u20 Z1399 20) 28),(R Z4790 u76 76),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2166,Z5456,Z2166,Z2166⟩,⟨Z2825,Z6775,Z2825,Z2825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u127 (R u121 Z3055 121) 127),Z6898,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z845 65),Z4196,Z7674,(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z4944,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2323,Z5650,Z2323,Z2323⟩⟩,⟨⟨(R u71 Z333 71),Z3425,Z7061,(R u71 Z333 71)⟩,⟨Z1070,Z4384,Z1070,Z1070⟩,⟨Z1871,(R Z5254 u100 100),Z1871,Z1871⟩,⟨Z2495,Z5794,Z2495,Z2495⟩⟩,⟨⟨Z514,Z3656,Z7234,Z514⟩,⟨(R Z1234 u84 84),Z4655,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u71 Z2019 71),Z5371,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u20 Z2675 20),Z6711,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z682,Z3858,Z7490,Z682⟩,⟨(R u28 Z1417 28),(R Z4809 u76 76),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2208,Z5484,Z2208,Z2208⟩,⟨(R u127 Z2862 127),Z6801,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z2916,Z6831,(R u1 Z13 1)⟩,⟨(R u7 Z722 7),(R Z3976 u76 76),Z7555,(R u7 Z722 7)⟩,⟨(R u62 Z1510 62),(R (R Z4840 u76 76) u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2238,(R Z5529 u100 100),Z2238,Z2238⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u126 Z3207 126),Z6934,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z922 20),(R Z4268 u100 100),Z7821,(R u20 Z922 20)⟩,⟨Z1756,Z5009,Z1756,Z1756⟩,⟨(R u126 Z2391 126),(R Z5683 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z387,Z3473,Z7112,Z387⟩,⟨Z1114,(R Z4474 u100 100),Z1114,Z1114⟩,⟨Z1923,Z5295,Z1923,Z1923⟩,⟨(R u114 Z2590 114),Z6011,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u28 Z556 28),Z3719,Z7300,(R u28 Z556 28)⟩,⟨Z1322,(R Z4737 u76 76),Z1322,Z1322⟩,⟨Z2076,Z5399,Z2076,Z2076⟩,⟨Z2749,Z6737,Z2749,Z2749⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z2942 57),Z6865,(R u65 Z29 65)⟩,⟨Z771,(R Z4016 u76 76),Z7601,Z771⟩,⟨Z1582,(R Z4863 u76 76),Z1582,Z1582⟩,⟨Z2254,Z5598,Z2254,Z2254⟩⟩,⟨⟨Z292,Z3323,Z6977,Z292⟩,⟨(R u20 Z977 20),Z4308,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1814 u100 100),Z5205,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2431,Z5714,Z2431,Z2431⟩⟩,⟨⟨Z440,Z3566,Z7165,Z440⟩,⟨(R u7 Z1148 7),Z4522,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1961,Z5325,Z1961,Z1961⟩,⟨Z2634,Z6331,Z2634,Z2634⟩⟩,⟨⟨Z623,Z3762,Z7347,Z623⟩,⟨Z1386,(R Z4773 u76 76),Z1386,Z1386⟩,⟨(R u121 Z2123 121),Z5439,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z2787 62),Z6756,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u62 (R u57 Z2972 57) 62),Z6885,(R u65 Z64 65)⟩,⟨(R Z805 u76 76),Z4080,Z7624,(R Z805 u76 76)⟩,⟨Z1614,(R Z4899 u76 76),Z1614,Z1614⟩,⟨(R (R Z2292 u76 76) u100 100),Z5622,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩⟩,⟨⟨(R u71 Z320 71),Z3378,Z7046,(R u71 Z320 71)⟩,⟨Z1025,Z4352,Z1025,Z1025⟩,⟨Z1831,Z5237,Z1831,Z1831⟩,⟨(R (R Z2475 u46 46) u64 64),Z5754,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z485,Z3616,Z7197,Z485⟩,⟨(R u20 Z1200 20),Z4592,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u7 Z1990 7),(R Z5355 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2659,Z6635,Z2659,Z2659⟩⟩,⟨⟨Z654,Z3825,Z7462,Z654⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z4795 u76 76),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2173,Z5461,Z2173,Z2173⟩,⟨Z2848,Z6785,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R u121 Z3059 121),Z6902,(R u20 Z155 20)⟩,⟨(R u65 Z853 65),Z4212,Z7707,(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z4950,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2332,(R Z5659 u100 100),Z2332,Z2332⟩⟩,⟨⟨(R u7 Z338 7),Z3434,Z7065,(R u7 Z338 7)⟩,⟨Z1075,Z4404,Z1075,Z1075⟩,⟨Z1885,Z5260,Z1885,Z1885⟩,⟨(R Z2504 u128 128),Z5819,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z519,Z3672,Z7265,Z519⟩,⟨(R u57 Z1248 57),Z4668,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z5377,Z2030,Z2030⟩,⟨(R u20 Z2685 20),Z6717,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z691,Z3862,Z7496,Z691⟩,⟨Z1470,(R (R Z4814 u76 76) u100 100),Z1470,Z1470⟩,⟨Z2214,Z5491,Z2214,Z2214⟩,⟨(R u127 Z2869 127),Z6806,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2925 u128 128),Z6835,(R u1 Z17 1)⟩,⟨(R u71 Z736 71),(R Z3988 u76 76),Z7567,(R u71 Z736 71)⟩,⟨(R u62 Z1518 62),(R (R Z4845 u76 76) u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2242,Z5544,Z2242,Z2242⟩⟩,⟨⟨Z261,(R u127 Z3256 127),Z6940,Z261⟩,⟨Z958,Z4284,Z7830,Z958⟩,⟨Z1765,Z5018,Z1765,Z1765⟩,⟨Z2401,(R Z5689 u100 100),Z2401,Z2401⟩⟩,⟨⟨(R u1 Z404 1),Z3503,Z7139,(R u1 Z404 1)⟩,⟨(R Z1126 u94 94),(R Z4484 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1931,Z5308,Z1931,Z1931⟩,⟨(R u114 Z2599 114),Z6151,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u28 Z560 28),Z3737,Z7304,(R u28 Z560 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z4741 u76 76),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2080,Z5412,Z2080,Z2080⟩,⟨Z2761,Z6742,Z2761,Z2761⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2946 57),Z6871,(R u65 Z33 65)⟩,⟨Z779,(R Z4030 u76 76),Z7608,Z779⟩,⟨(R u127 Z1588 127),(R Z4869 u76 76),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2258,Z5604,Z2258,Z2258⟩⟩,⟨⟨Z296,Z3328,Z6988,Z296⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z4322 u100 100),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1819,Z5211,Z1819,Z1819⟩,⟨(R u127 Z2435 127),Z5728,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z456,Z3586,Z7173,Z456⟩,⟨(R u71 Z1163 71),Z4540,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1968,Z5341,Z1968,Z1968⟩,⟨Z2643,Z6425,Z2643,Z2643⟩⟩,⟨⟨Z631,Z3786,Z7384,Z631⟩,⟨(R Z1390 u92 92),(R Z4781 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2131,(R Z5444 u100 100),Z2131,Z2131⟩,⟨(R u126 Z2806 126),Z6760,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z3022 57),Z6889,(R u65 Z68 65)⟩,⟨(R Z809 u76 76),Z4096,Z7632,(R Z809 u76 76)⟩,⟨Z1640,Z4924,Z1640,Z1640⟩,⟨Z2308,Z5628,Z2308,Z2308⟩⟩,⟨⟨(R u71 Z325 71),Z3386,Z7050,(R u71 Z325 71)⟩,⟨Z1046,Z4356,Z1046,Z1046⟩,⟨Z1835,Z5242,Z1835,Z1835⟩,⟨Z2481,Z5764,Z2481,Z2481⟩⟩,⟨⟨(R Z489 u76 76),Z3642,Z7202,(R Z489 u76 76)⟩,⟨Z1223,Z4608,Z1223,Z1223⟩,⟨(R u7 Z1996 7),(R Z5361 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2663,Z6659,Z2663,Z2663⟩⟩,⟨⟨Z663,Z3829,Z7472,Z663⟩,⟨(R u28 Z1407 28),(R Z4800 u76 76),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2183 u122 122),Z5469,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2852,Z6789,Z2852,Z2852⟩⟩⟩,⟨⟨⟨Z163,Z3105,Z6912,Z163⟩,⟨Z864,Z4228,Z7718,Z864⟩,⟨(R u65 Z1701 65),Z4975,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2342 u125 125),(R Z5665 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z3446,Z7071,(R u7 Z342 7)⟩,⟨Z1082,Z4416,Z1082,Z1082⟩,⟨Z1897,Z5265,Z1897,Z1897⟩,⟨(R u57 Z2518 57),Z5835,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z541 u76 76),Z3689,Z7273,(R Z541 u76 76)⟩,⟨(R u121 Z1268 121),Z4700,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2042,Z5382,Z2042,Z2042⟩,⟨Z2697,Z6723,Z2697,Z2697⟩⟩,⟨⟨(R Z701 u94 94),Z3873,Z7508,(R Z701 u94 94)⟩,⟨Z1484,(R (R Z4826 u76 76) u100 100),Z1484,Z1484⟩,⟨Z2220,Z5503,Z2220,Z2220⟩,⟨Z2888,Z6812,Z2888,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2930 u128 128),Z6850,(R u65 Z21 65)⟩,⟨(R u71 Z745 71),(R Z3998 u76 76),Z7580,(R u71 Z745 71)⟩,⟨Z1554,(R Z4852 u76 76),Z1554,Z1554⟩,⟨Z2246,(R Z5587 u100 100),Z2246,Z2246⟩⟩,⟨⟨Z268,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6953,Z268⟩,⟨(R Z968 u84 84),Z4296,Z7848,(R Z968 u84 84)⟩,⟨Z1787,Z5195,Z1787,Z1787⟩,⟨Z2408,(R Z5699 u100 100),Z2408,Z2408⟩⟩,⟨⟨(R u65 Z421 65),Z3521,Z7154,(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),(R Z4495 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1948 u46 46),Z5316,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6215,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u28 Z565 28),Z3750,Z7321,(R u28 Z565 28)⟩,⟨(R u28 Z1349 28),(R Z4747 u76 76),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u57 Z2086 57),Z5420,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2769 u125 125),Z6746,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z2956 121),Z6875,(R u1 Z38 1)⟩,⟨Z784,(R Z4042 u76 76),Z7614,Z784⟩,⟨(R u127 Z1594 127),(R Z4881 u76 76),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2262,Z5609,Z2262,Z2262⟩⟩,⟨⟨(R u7 Z305 7),Z3352,Z7023,(R u7 Z305 7)⟩,⟨(R u28 (R u20 Z985 20) 28),Z4330,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1823,Z5218,Z1823,Z1823⟩,⟨(R u127 Z2443 127),Z5736,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z462,Z3594,Z7183,Z462⟩,⟨(R u71 Z1171 71),Z4560,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1974,Z5345,Z1974,Z1974⟩,⟨Z2647,Z6435,Z2647,Z2647⟩⟩,⟨⟨Z644,Z3803,Z7412,Z644⟩,⟨(R u28 Z1395 28),(R Z4786 u76 76),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2161 u46 46),(R Z5450 u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z2813 126),Z6765,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u127 (R u121 Z3045 121) 127),Z6894,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),Z4114,Z7663,(R u1 Z817 1)⟩,⟨(R (R Z1656 u94 94) u128 128),Z4937,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2319 u46 46),Z5635,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨(R u71 Z329 71),Z3413,Z7056,(R u71 Z329 71)⟩,⟨Z1056,Z4364,Z1056,Z1056⟩,⟨Z1839,(R Z5247 u100 100),Z1839,Z1839⟩,⟨Z2487,Z5772,Z2487,Z2487⟩⟩,⟨⟨Z493,Z3649,Z7222,Z493⟩,⟨(R Z1230 u84 84),Z4640,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u71 Z2012 71),Z5366,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2671,Z6691,Z2671,Z2671⟩⟩,⟨⟨(R Z676 u46 46),Z3835,Z7479,(R Z676 u46 46)⟩,⟨(R u28 (R u20 Z1411 20) 28),(R Z4804 u76 76),(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R Z2188 u122 122),Z5477,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 Z2856 127),Z6795,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z3123 u92 92) u122 122) u128 128),Z6920,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u114 Z899 114),Z4246,Z7783,(R u114 Z899 114)⟩,⟨Z1712,Z4989,Z1712,Z1712⟩,⟨(R Z2347 u125 125),(R Z5670 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z3454,Z7076,(R u71 Z363 71)⟩,⟨Z1090,Z4442,Z1090,Z1090⟩,⟨Z1905,Z5273,Z1905,Z1905⟩,⟨(R u121 (R u114 Z2542 114) 121),Z5850,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z547,Z3707,Z7279,Z547⟩,⟨(R u121 Z1276 121),Z4712,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2053,Z5387,Z2053,Z2053⟩,⟨Z2735,Z6727,Z2735,Z2735⟩⟩,⟨⟨Z705,Z3877,Z7517,Z705⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4830 u76 76),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2225,Z5517,Z2225,Z2225⟩,⟨(R Z2903 u64 64),Z6816,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2910,Z6824,(R u1 Z6 1)⟩,⟨(R u7 Z716 7),Z3942,Z7551,(R u7 Z716 7)⟩,⟨(R u62 Z1504 62),(R Z4836 u76 76),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2233,(R Z5525 u100 100),Z2233,Z2233⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u62 Z3183 62),Z6927,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z911 u84 84),Z4262,Z7810,(R Z911 u84 84)⟩,⟨(R u114 Z1744 114),(R Z4995 u100 100),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u126 Z2386 126),(R Z5678 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z368 71),Z3470,Z7096,(R u71 Z368 71)⟩,⟨Z1106,Z4464,Z1106,Z1106⟩,⟨Z1920,Z5288,Z1920,Z1920⟩,⟨(R u121 Z2551 121),Z5979,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z553,Z3715,Z7295,Z553⟩,⟨Z1288,(R Z4734 u76 76),Z1288,Z1288⟩,⟨Z2070,Z5394,Z2070,Z2070⟩,⟨Z2744,Z6734,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z2939 57),Z6861,(R u65 Z26 65)⟩,⟨Z758,(R Z4010 u76 76),Z7586,Z758⟩,⟨(R Z1579 u63 63),(R Z4859 u76 76),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2251,(R Z5594 u100 100),Z2251,Z2251⟩⟩,⟨⟨Z288,Z3320,Z6967,Z288⟩,⟨(R u20 Z974 20),Z4302,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1805,Z5200,Z1805,Z1805⟩,⟨Z2428,Z5709,Z2428,Z2428⟩⟩,⟨⟨(R u65 Z430 65),Z3530,Z7160,(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),(R Z4508 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1953,Z5322,Z1953,Z1953⟩,⟨Z2619,Z6281,Z2619,Z2619⟩⟩,⟨⟨Z609,Z3759,Z7329,Z609⟩,⟨Z1381,(R Z4770 u76 76),Z1381,Z1381⟩,⟨(R u121 Z2117 121),Z5434,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2780 62),Z6751,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u121 Z2964 121) u122 122) u125 125),Z6880,(R u1 Z44 1)⟩,⟨Z799,Z4068,Z7621,Z799⟩,⟨Z1606,(R Z4894 u76 76),Z1606,Z1606⟩,⟨(R Z2289 u100 100),Z5617,(R Z2289 u100 100),(R Z2289 u100 100)⟩⟩,⟨⟨(R u7 Z317 7),Z3373,Z7040,(R u7 Z317 7)⟩,⟨(R u28 (R u20 Z990 20) 28),Z4342,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1828,Z5231,Z1828,Z1828⟩,⟨Z2461,Z5748,Z2461,Z2461⟩⟩,⟨⟨Z476,Z3610,Z7194,Z476⟩,⟨(R u20 Z1193 20),Z4578,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1984 7),(R Z5352 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2655,Z6515,Z2655,Z2655⟩⟩,⟨⟨Z651,Z3821,Z7442,Z651⟩,⟨(R u28 Z1400 28),(R Z4791 u76 76),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2167,Z5457,Z2167,Z2167⟩,⟨Z2826,Z6779,Z2826,Z2826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u127 (R u121 Z3056 121) 127),Z6899,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z847 65),Z4200,Z7682,(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z4947,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2325,(R Z5653 u100 100),Z2325,Z2325⟩⟩,⟨⟨Z334,Z3427,Z7062,Z334⟩,⟨Z1072,Z4392,Z1072,Z1072⟩,⟨Z1873,(R Z5255 u100 100),Z1873,Z1873⟩,⟨Z2498,Z5800,Z2498,Z2498⟩⟩,⟨⟨Z515,Z3658,Z7243,Z515⟩,⟨Z1235,Z4656,Z1235,Z1235⟩,⟨(R u71 Z2021 71),Z5373,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u20 Z2676 20),Z6713,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z683,Z3859,Z7493,Z683⟩,⟨Z1447,(R Z4810 u76 76),Z1447,Z1447⟩,⟨Z2210,Z5485,Z2210,Z2210⟩,⟨(R u127 Z2865 127),Z6802,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2917,Z6832,(R u1 Z14 1)⟩,⟨(R u7 Z723 7),(R Z3982 u76 76),Z7556,(R u7 Z723 7)⟩,⟨(R u62 Z1513 62),(R (R Z4841 u76 76) u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2239,(R Z5530 u100 100),Z2239,Z2239⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6937,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z926 20),Z4272,Z7823,(R u20 Z926 20)⟩,⟨(R u114 Z1757 114),Z5013,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u126 Z2393 126),(R Z5684 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u1 Z389 1),Z3475,Z7122,(R u1 Z389 1)⟩,⟨Z1115,(R Z4476 u100 100),Z1115,Z1115⟩,⟨Z1924,Z5296,Z1924,Z1924⟩,⟨(R u114 Z2592 114),Z6053,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨Z557,Z3721,Z7301,Z557⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z4738 u76 76),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2077 u100 100),Z5400,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2755,Z6739,Z2755,Z2755⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z2943 57),Z6867,(R u65 Z30 65)⟩,⟨Z772,(R Z4020 u76 76),Z7605,Z772⟩,⟨(R u127 Z1583 127),(R Z4864 u76 76),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2255,Z5599,Z2255,Z2255⟩⟩,⟨⟨Z293,Z3325,Z6978,Z293⟩,⟨(R u28 (R u20 Z978 20) 28),Z4314,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R Z1815 u100 100),Z5206,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2432,Z5715,Z2432,Z2432⟩⟩,⟨⟨Z447,Z3572,Z7168,Z447⟩,⟨(R u7 Z1149 7),Z4524,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1962,Z5327,Z1962,Z1962⟩,⟨Z2635,Z6335,Z2635,Z2635⟩⟩,⟨⟨Z625,Z3763,Z7372,Z625⟩,⟨Z1387,(R Z4774 u76 76),Z1387,Z1387⟩,⟨(R u121 Z2125 121),Z5440,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z2792 62),Z6757,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3018,Z6886,(R u65 Z65 65)⟩,⟨(R Z806 u76 76),Z4084,Z7625,(R Z806 u76 76)⟩,⟨Z1620,(R Z4901 u76 76),Z1620,Z1620⟩,⟨(R (R Z2293 u76 76) u100 100),Z5623,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩⟩,⟨⟨(R u71 Z321 71),Z3382,Z7047,(R u71 Z321 71)⟩,⟨Z1028,Z4353,Z1028,Z1028⟩,⟨Z1832,Z5238,Z1832,Z1832⟩,⟨(R (R Z2477 u46 46) u64 64),Z5757,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z486,Z3619,Z7198,Z486⟩,⟨Z1210,Z4594,Z1210,Z1210⟩,⟨(R u7 Z1992 7),(R Z5356 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2660,Z6639,Z2660,Z2660⟩⟩,⟨⟨Z655,Z3826,Z7463,Z655⟩,⟨(R u28 Z1404 28),(R Z4796 u76 76),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2175,Z5462,Z2175,Z2175⟩,⟨(R Z2849 u63 63),Z6786,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R u121 Z3060 121),Z6905,(R u20 Z158 20)⟩,⟨(R u65 Z854 65),Z4216,Z7708,(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z4956,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2334,(R Z5661 u100 100),Z2334,Z2334⟩⟩,⟨⟨(R u7 Z339 7),Z3441,Z7066,(R u7 Z339 7)⟩,⟨Z1076,Z4408,Z1076,Z1076⟩,⟨Z1888,Z5261,Z1888,Z1888⟩,⟨(R Z2505 u128 128),Z5821,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z531,Z3674,Z7266,Z531⟩,⟨(R u57 Z1253 57),Z4695,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2031,Z5378,Z2031,Z2031⟩,⟨(R u20 Z2686 20),Z6718,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z693,Z3863,Z7499,Z693⟩,⟨Z1471,(R Z4817 u76 76),Z1471,Z1471⟩,⟨Z2216,Z5492,Z2216,Z2216⟩,⟨Z2874,Z6807,Z2874,Z2874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2926 u128 128),Z6836,(R u1 Z18 1)⟩,⟨(R u71 Z739 71),(R Z3990 u76 76),Z7572,(R u71 Z739 71)⟩,⟨(R u62 Z1519 62),(R (R Z4846 u76 76) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2243,Z5547,Z2243,Z2243⟩⟩,⟨⟨Z264,(R u127 Z3257 127),Z6941,Z264⟩,⟨(R Z964 u84 84),Z4286,Z7833,(R Z964 u84 84)⟩,⟨Z1770,Z5019,Z1770,Z1770⟩,⟨Z2402,(R Z5690 u100 100),Z2402,Z2402⟩⟩,⟨⟨(R u1 Z405 1),Z3505,Z7141,(R u1 Z405 1)⟩,⟨(R Z1127 u94 94),(R Z4486 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1934,Z5310,Z1934,Z1934⟩,⟨(R u114 Z2602 114),Z6155,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u28 Z562 28),Z3738,Z7306,(R u28 Z562 28)⟩,⟨Z1341,(R Z4742 u76 76),Z1341,Z1341⟩,⟨(R Z2081 u100 100),Z5413,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2764,Z6743,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 Z2947 57),Z6872,(R u65 Z34 65)⟩,⟨Z780,(R Z4036 u76 76),Z7609,Z780⟩,⟨(R u127 Z1589 127),(R Z4872 u76 76),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2259,Z5605,Z2259,Z2259⟩⟩,⟨⟨Z298,Z3335,Z7003,Z298⟩,⟨(R u20 Z982 20),(R Z4324 u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1820,Z5212,Z1820,Z1820⟩,⟨(R u127 Z2437 127),Z5729,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z458,Z3589,Z7176,Z458⟩,⟨(R u71 Z1165 71),Z4546,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1971,Z5342,Z1971,Z1971⟩,⟨Z2644,Z6427,Z2644,Z2644⟩⟩,⟨⟨Z632,Z3787,Z7393,Z632⟩,⟨(R Z1391 u92 92),(R Z4782 u76 76),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2136,(R Z5445 u100 100),Z2136,Z2136⟩,⟨(R u126 Z2807 126),Z6761,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z3032 57),Z6890,(R u65 Z69 65)⟩,⟨(R Z810 u76 76),Z4103,Z7637,(R Z810 u76 76)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z4925 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2310,Z5629,Z2310,Z2310⟩⟩,⟨⟨(R u71 Z326 71),Z3388,Z7051,(R u71 Z326 71)⟩,⟨Z1047,Z4358,Z1047,Z1047⟩,⟨Z1836,Z5243,Z1836,Z1836⟩,⟨Z2482,Z5766,Z2482,Z2482⟩⟩,⟨⟨(R Z490 u76 76),Z3644,Z7209,(R Z490 u76 76)⟩,⟨Z1224,Z4624,Z1224,Z1224⟩,⟨(R u7 Z1997 7),Z5363,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2664,Z6673,Z2664,Z2664⟩⟩,⟨⟨Z664,Z3830,Z7474,Z664⟩,⟨(R u28 (R u20 Z1408 20) 28),(R (R Z4801 u76 76) u100 100),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R Z2185 u122 122),Z5470,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 Z2853 127),Z6791,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z3119 u92 92) u122 122) u128 128),Z6913,(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z875 20),Z4235,Z7723,(R u20 Z875 20)⟩,⟨(R u65 Z1703 65),(R Z4979 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2344 u125 125),(R Z5667 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z3447,Z7073,(R u7 Z343 7)⟩,⟨Z1084,(R Z4422 u100 100),Z1084,Z1084⟩,⟨Z1898,Z5266,Z1898,Z1898⟩,⟨(R u121 (R u114 Z2535 114) 121),Z5845,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R Z543 u76 76),Z3690,Z7274,(R Z543 u76 76)⟩,⟨(R u121 Z1270 121),Z4702,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,Z5383,Z2044,Z2044⟩,⟨(R u114 Z2703 114),Z6724,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R Z702 u94 94),Z3874,Z7514,(R Z702 u94 94)⟩,⟨Z1485,(R Z4827 u76 76),Z1485,Z1485⟩,⟨Z2222,Z5504,Z2222,Z2222⟩,⟨(R Z2899 u64 64),Z6813,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2935 57),Z6856,(R u65 Z22 65)⟩,⟨(R u71 Z746 71),(R Z4000 u76 76),Z7581,(R u71 Z746 71)⟩,⟨Z1564,(R Z4854 u76 76),Z1564,Z1564⟩,⟨Z2247,(R Z5588 u100 100),Z2247,Z2247⟩⟩,⟨⟨Z269,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6955,Z269⟩,⟨Z969,Z4297,Z7851,Z969⟩,⟨Z1788,(R Z5196 u100 100),Z1788,Z1788⟩,⟨Z2412,(R Z5700 u100 100),Z2412,Z2412⟩⟩,⟨⟨(R u65 Z422 65),Z3522,Z7155,(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R Z4496 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1949 u46 46),Z5317,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6219,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u28 Z566 28),Z3754,Z7324,(R u28 Z566 28)⟩,⟨Z1358,(R Z4748 u76 76),Z1358,Z1358⟩,⟨(R u57 Z2089 57),Z5427,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2770 u125 125),Z6747,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z2957 121),Z6876,(R u1 Z39 1)⟩,⟨Z787,(R Z4044 u76 76),Z7616,Z787⟩,⟨(R u127 Z1595 127),(R Z4884 u76 76),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2269,Z5610,Z2269,Z2269⟩⟩,⟨⟨(R u7 Z309 7),Z3353,Z7026,(R u7 Z309 7)⟩,⟨(R u20 Z986 20),Z4332,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1824,Z5220,Z1824,Z1824⟩,⟨(R u127 Z2444 127),Z5743,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z464,Z3595,Z7184,Z464⟩,⟨(R u71 Z1172 71),Z4562,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1975,Z5347,Z1975,Z1975⟩,⟨Z2648,Z6445,Z2648,Z2648⟩⟩,⟨⟨Z646,Z3805,Z7417,Z646⟩,⟨(R u28 (R u20 Z1396 20) 28),(R (R Z4787 u76 76) u100 100),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R Z2162 u46 46),(R Z5451 u100 100),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6766,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z3046 121),Z6895,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z823 1),Z4116,Z7668,(R u1 Z823 1)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z4938,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2320 u46 46),Z5636,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u71 Z330 71),Z3415,Z7057,(R u71 Z330 71)⟩,⟨Z1058,Z4372,Z1058,Z1058⟩,⟨Z1842,(R Z5248 u100 100),Z1842,Z1842⟩,⟨Z2489,Z5783,Z2489,Z2489⟩⟩,⟨⟨Z500,Z3651,Z7223,Z500⟩,⟨(R Z1231 u84 84),Z4642,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u71 Z2013 71),Z5368,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2672,Z6695,Z2672,Z2672⟩⟩,⟨⟨(R Z677 u46 46),Z3839,Z7480,(R Z677 u46 46)⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z4805 u76 76),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2189,Z5479,Z2189,Z2189⟩,⟨Z2858,Z6798,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R u62 (R u57 Z3129 57) 62),Z6923,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z907,Z4248,Z7798,Z907⟩,⟨Z1717,(R Z4991 u100 100),Z1717,Z1717⟩,⟨(R u126 Z2377 126),(R Z5672 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u71 Z364 71),Z3455,Z7077,(R u71 Z364 71)⟩,⟨Z1098,Z4451,Z1098,Z1098⟩,⟨Z1908,Z5274,Z1908,Z1908⟩,⟨(R u121 Z2544 121),Z5866,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z548,Z3708,Z7280,Z548⟩,⟨(R u121 Z1277 121),Z4714,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2055,Z5388,Z2055,Z2055⟩,⟨Z2738,Z6729,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z707 7),Z3878,Z7518,(R u7 Z707 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z4831 u76 76),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2226,(R Z5521 u100 100),Z2226,Z2226⟩,⟨(R Z2904 u64 64),Z6817,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2911,Z6825,(R u1 Z7 1)⟩,⟨(R u7 Z719 7),Z3955,Z7552,(R u7 Z719 7)⟩,⟨(R u62 Z1507 62),(R (R Z4838 u76 76) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2236,(R Z5527 u100 100),Z2236,Z2236⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u62 Z3192 62),Z6928,(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,Z4264,Z7813,Z917⟩,⟨(R u114 Z1746 114),(R Z4998 u100 100),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u126 Z2388 126),(R Z5680 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z369 71),Z3471,Z7101,(R u71 Z369 71)⟩,⟨Z1108,(R Z4469 u100 100),Z1108,Z1108⟩,⟨Z1921,Z5290,Z1921,Z1921⟩,⟨(R u114 Z2587 114),Z6005,(R u114 Z2587 114),(R u114 Z2587 114)⟩⟩,⟨⟨(R u28 Z554 28),Z3716,Z7298,(R u28 Z554 28)⟩,⟨(R u28 Z1302 28),(R Z4735 u76 76),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2071,Z5395,Z2071,Z2071⟩,⟨Z2746,Z6735,Z2746,Z2746⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z2940 57),Z6863,(R u65 Z27 65)⟩,⟨Z759,(R Z4012 u76 76),Z7587,Z759⟩,⟨Z1580,(R Z4860 u76 76),Z1580,Z1580⟩,⟨Z2252,(R Z5595 u100 100),Z2252,Z2252⟩⟩,⟨⟨Z289,Z3321,Z6974,Z289⟩,⟨(R u28 (R u20 Z975 20) 28),Z4304,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1808,Z5201,Z1808,Z1808⟩,⟨Z2429,Z5710,Z2429,Z2429⟩⟩,⟨⟨(R u65 Z431 65),Z3531,Z7161,(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),Z4516,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1955,Z5323,Z1955,Z1955⟩,⟨Z2623,Z6299,Z2623,Z2623⟩⟩,⟨⟨Z620,Z3760,Z7331,Z620⟩,⟨Z1384,(R Z4771 u76 76),Z1384,Z1384⟩,⟨(R u121 Z2119 121),Z5435,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z2781 62),Z6752,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 (R u57 Z2966 57) 62),Z6883,(R u65 Z62 65)⟩,⟨Z800,Z4072,Z7622,Z800⟩,⟨(R u28 Z1611 28),(R Z4896 u76 76),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5618,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩⟩,⟨⟨(R u71 Z318 71),Z3375,Z7041,(R u71 Z318 71)⟩,⟨Z1023,Z4344,Z1023,Z1023⟩,⟨Z1829,(R Z5235 u100 100),Z1829,Z1829⟩,⟨Z2463,Z5750,Z2463,Z2463⟩⟩,⟨⟨Z483,Z3611,Z7195,Z483⟩,⟨(R u20 Z1195 20),Z4582,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1986 7),(R Z5353 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2657,Z6587,Z2657,Z2657⟩⟩,⟨⟨Z652,Z3823,Z7455,Z652⟩,⟨(R u28 Z1401 28),(R Z4792 u76 76),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2169,Z5459,Z2169,Z2169⟩,⟨Z2829,Z6780,Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u127 (R u121 Z3057 121) 127),Z6900,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z849 65),Z4204,Z7683,(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z4948,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2328,(R Z5655 u100 100),Z2328,Z2328⟩⟩,⟨⟨(R u7 Z335 7),Z3428,Z7063,(R u7 Z335 7)⟩,⟨Z1073,Z4396,Z1073,Z1073⟩,⟨Z1876,(R Z5256 u100 100),Z1876,Z1876⟩,⟨(R Z2501 u128 128),Z5809,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z517,Z3663,Z7259,Z517⟩,⟨(R u57 Z1239 57),Z4660,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),Z5374,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2683,Z6715,Z2683,Z2683⟩⟩,⟨⟨Z685,Z3860,Z7494,Z685⟩,⟨Z1461,(R Z4811 u76 76),Z1461,Z1461⟩,⟨Z2212,Z5486,Z2212,Z2212⟩,⟨(R u127 Z2866 127),Z6804,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2920,Z6833,(R u1 Z15 1)⟩,⟨(R u7 Z725 7),(R Z3984 u76 76),Z7557,(R u7 Z725 7)⟩,⟨(R u62 Z1515 62),(R (R Z4842 u76 76) u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2240,Z5538,Z2240,Z2240⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u127 Z3254 127),Z6938,(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,Z4276,Z7825,Z943⟩,⟨(R u114 Z1758 114),Z5016,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u126 Z2394 126),(R Z5685 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u1 Z392 1),Z3500,Z7123,(R u1 Z392 1)⟩,⟨Z1118,(R Z4478 u100 100),Z1118,Z1118⟩,⟨Z1925,Z5305,Z1925,Z1925⟩,⟨(R u114 Z2596 114),Z6087,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u28 Z558 28),Z3733,Z7302,(R u28 Z558 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z4739 u76 76) u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2078 u100 100),Z5401,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2757,Z6740,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2944 57),Z6869,(R u65 Z31 65)⟩,⟨Z774,(R Z4022 u76 76),Z7606,Z774⟩,⟨Z1585,(R Z4865 u76 76),Z1585,Z1585⟩,⟨Z2256,Z5600,Z2256,Z2256⟩⟩,⟨⟨Z294,Z3326,Z6986,Z294⟩,⟨(R u28 (R u20 Z979 20) 28),Z4316,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R Z1816 u100 100),Z5209,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u127 Z2433 127),Z5722,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z452,Z3581,Z7169,Z452⟩,⟨(R u71 Z1158 71),Z4528,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1965,Z5336,Z1965,Z1965⟩,⟨Z2638,Z6347,Z2638,Z2638⟩⟩,⟨⟨Z628,Z3764,Z7381,Z628⟩,⟨(R Z1388 u92 92),(R Z4775 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2126 121),Z5441,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2800 126),Z6758,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z3020 57),Z6887,(R u65 Z66 65)⟩,⟨(R Z807 u76 76),Z4088,Z7626,(R Z807 u76 76)⟩,⟨(R u28 Z1623 28),Z4921,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5625,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩⟩,⟨⟨(R u71 Z322 71),Z3384,Z7048,(R u71 Z322 71)⟩,⟨Z1032,Z4354,Z1032,Z1032⟩,⟨Z1833,Z5239,Z1833,Z1833⟩,⟨(R (R Z2478 u46 46) u64 64),Z5758,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),Z3620,Z7199,(R Z487 u76 76)⟩,⟨Z1217,Z4596,Z1217,Z1217⟩,⟨(R u7 Z1993 7),(R Z5359 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2661,Z6647,Z2661,Z2661⟩⟩,⟨⟨Z657,Z3827,Z7469,Z657⟩,⟨(R u28 (R u20 Z1405 20) 28),(R Z4797 u76 76),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2177,Z5466,Z2177,Z2177⟩,⟨(R Z2850 u63 63),Z6787,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3071,Z6909,(R u20 Z160 20)⟩,⟨(R u65 Z856 65),Z4220,Z7713,(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z4962,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2336,(R Z5663 u100 100),Z2336,Z2336⟩⟩,⟨⟨(R u7 Z340 7),Z3443,Z7069,(R u7 Z340 7)⟩,⟨Z1077,Z4412,Z1077,Z1077⟩,⟨Z1893,Z5263,Z1893,Z1893⟩,⟨(R Z2506 u128 128),Z5832,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z535,Z3675,Z7267,Z535⟩,⟨(R u57 Z1254 57),Z4698,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2032,Z5379,Z2032,Z2032⟩,⟨(R u114 Z2693 114),Z6719,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z696,Z3866,Z7500,Z696⟩,⟨Z1472,(R Z4822 u76 76),Z1472,Z1472⟩,⟨Z2217,Z5499,Z2217,Z2217⟩,⟨Z2878,Z6810,Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2928 u128 128),Z6837,(R u65 Z19 65)⟩,⟨(R u71 Z740 71),(R Z3992 u76 76),Z7573,(R u71 Z740 71)⟩,⟨(R u62 Z1520 62),(R (R Z4847 u76 76) u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2244,Z5549,Z2244,Z2244⟩⟩,⟨⟨Z265,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6942,Z265⟩,⟨(R Z966 u84 84),Z4288,Z7838,(R Z966 u84 84)⟩,⟨Z1773,Z5193,Z1773,Z1773⟩,⟨Z2403,(R Z5691 u100 100),Z2403,Z2403⟩⟩,⟨⟨(R u65 Z415 65),Z3517,Z7147,(R u65 Z415 65)⟩,⟨(R Z1128 u94 94),(R Z4488 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1937,Z5314,Z1937,Z1937⟩,⟨(R u114 Z2605 114),Z6175,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u28 Z563 28),Z3739,Z7307,(R u28 Z563 28)⟩,⟨(R u28 Z1346 28),(R Z4743 u76 76),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2082 u100 100),Z5415,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2766 u125 125),Z6744,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z2948 57),Z6873,(R u1 Z36 1)⟩,⟨Z782,(R Z4038 u76 76),Z7612,Z782⟩,⟨Z1591,(R Z4874 u76 76),Z1591,Z1591⟩,⟨Z2260,Z5606,Z2260,Z2260⟩⟩,⟨⟨(R u7 Z302 7),Z3337,Z7011,(R u7 Z302 7)⟩,⟨(R u20 Z983 20),Z4326,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1821,Z5214,Z1821,Z1821⟩,⟨(R u127 Z2439 127),Z5730,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z459,Z3591,Z7181,Z459⟩,⟨(R u71 Z1167 71),Z4548,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1972,Z5343,Z1972,Z1972⟩,⟨Z2645,Z6429,Z2645,Z2645⟩⟩,⟨⟨Z635,Z3789,Z7398,Z635⟩,⟨(R Z1392 u92 92),(R Z4784 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2157 u46 46),(R Z5446 u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6762,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 Z3033 57),Z6892,(R u65 Z70 65)⟩,⟨Z811,Z4108,Z7639,Z811⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z4926,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2316 u46 46),Z5630,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨(R u71 Z327 71),Z3390,Z7053,(R u71 Z327 71)⟩,⟨Z1049,Z4360,Z1049,Z1049⟩,⟨Z1837,Z5244,Z1837,Z1837⟩,⟨Z2484,Z5770,Z2484,Z2484⟩⟩,⟨⟨Z491,Z3645,Z7219,Z491⟩,⟨Z1228,Z4631,Z1228,Z1228⟩,⟨(R u71 Z2007 71),Z5364,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2665,Z6675,Z2665,Z2665⟩⟩,⟨⟨Z666,Z3831,Z7475,Z666⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z4802 u76 76),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R Z2186 u122 122),Z5471,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2854,Z6793,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z3120 u92 92) u122 122) u128 128),Z6917,(R (R Z189 u76 76) u100 100)⟩,⟨Z895,Z4240,Z7728,Z895⟩,⟨(R u65 Z1704 65),Z4980,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2345 u125 125),(R Z5668 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z3449,Z7074,(R u71 Z361 71)⟩,⟨Z1086,Z4432,Z1086,Z1086⟩,⟨Z1899,Z5269,Z1899,Z1899⟩,⟨(R u121 (R u114 Z2538 114) 121),Z5847,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R Z544 u76 76),Z3691,Z7276,(R Z544 u76 76)⟩,⟨(R u121 Z1271 121),Z4703,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2047,Z5385,Z2047,Z2047⟩,⟨(R (R Z2717 u84 84) u100 100),Z6725,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R Z703 u94 94),Z3875,Z7515,(R Z703 u94 94)⟩,⟨Z1487,(R Z4828 u76 76),Z1487,Z1487⟩,⟨Z2223,Z5506,Z2223,Z2223⟩,⟨(R Z2900 u64 64),Z6814,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2936 57),Z6857,(R u65 Z23 65)⟩,⟨(R u71 Z748 71),(R (R Z4002 u76 76) u100 100),Z7582,(R u71 Z748 71)⟩,⟨Z1574,(R Z4855 u76 76),Z1574,Z1574⟩,⟨Z2248,(R Z5589 u100 100),Z2248,Z2248⟩⟩,⟨⟨Z270,(R u127 (R Z3263 u125 125) 127),Z6963,Z270⟩,⟨(R u20 Z971 20),Z4298,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1790,Z5197,Z1790,Z1790⟩,⟨Z2423,(R Z5702 u100 100),Z2423,Z2423⟩⟩,⟨⟨(R u65 Z424 65),Z3524,Z7156,(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),(R Z4500 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1950 u46 46),Z5318,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6245,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨Z568,Z3756,Z7326,Z568⟩,⟨Z1367,(R Z4749 u76 76),Z1367,Z1367⟩,⟨(R u57 Z2095 57),(R Z5431 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2771 u125 125),Z6748,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z2961 121),Z6877,(R u1 Z40 1)⟩,⟨Z788,Z4056,Z7618,Z788⟩,⟨(R u127 Z1597 127),(R Z4885 u76 76),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2271,Z5613,Z2271,Z2271⟩⟩,⟨⟨(R u7 Z312 7),Z3355,Z7032,(R u7 Z312 7)⟩,⟨(R u28 (R u20 Z987 20) 28),Z4334,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1825,Z5222,Z1825,Z1825⟩,⟨(R u127 Z2446 127),Z5744,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z466,Z3596,Z7185,Z466⟩,⟨(R u71 Z1174 71),Z4564,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1976,Z5348,Z1976,Z1976⟩,⟨Z2649,Z6469,Z2649,Z2649⟩⟩,⟨⟨Z647,Z3806,Z7421,Z647⟩,⟨(R u28 Z1397 28),(R Z4788 u76 76),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2163,(R Z5452 u100 100),Z2163,Z2163⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6773,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z3047 121),Z6896,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z840 65),Z4192,Z7669,(R u65 Z840 65)⟩,⟨Z1659,Z4939,Z1659,Z1659⟩,⟨Z2321,Z5647,Z2321,Z2321⟩⟩,⟨⟨(R u71 Z331 71),Z3422,Z7059,(R u71 Z331 71)⟩,⟨Z1062,(R Z4376 u100 100),Z1062,Z1062⟩,⟨Z1843,(R Z5250 u100 100),Z1843,Z1843⟩,⟨Z2491,Z5784,Z2491,Z2491⟩⟩,⟨⟨Z503,Z3653,Z7232,Z503⟩,⟨Z1232,Z4644,Z1232,Z1232⟩,⟨(R u71 Z2016 71),Z5369,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u20 Z2673 20),Z6699,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R Z678 u46 46),Z3840,Z7484,(R Z678 u46 46)⟩,⟨(R u28 Z1413 28),(R Z4806 u76 76),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2198,Z5481,Z2198,Z2198⟩,⟨(R u127 Z2859 127),Z6799,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩⟩,⟨⟨⟨Z194,(R u62 (R u57 Z3130 57) 62),Z6924,Z194⟩,⟨(R u114 Z908 114),Z4254,Z7799,(R u114 Z908 114)⟩,⟨Z1723,(R Z4992 u100 100),Z1723,Z1723⟩,⟨(R u126 Z2380 126),(R Z5673 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z365 71),Z3456,Z7078,(R u71 Z365 71)⟩,⟨Z1100,Z4456,Z1100,Z1100⟩,⟨Z1911,Z5275,Z1911,Z1911⟩,⟨(R u121 Z2547 121),Z5869,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u28 Z549 28),Z3710,Z7283,(R u28 Z549 28)⟩,⟨(R u121 Z1279 121),Z4716,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2058,Z5390,Z2058,Z2058⟩,⟨Z2740,Z6731,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z710 7),Z3879,Z7533,(R u7 Z710 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4833 u76 76),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2228,(R Z5522 u100 100),Z2228,Z2228⟩,⟨Z2905,Z6818,Z2905,Z2905⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38850 ok38850)
