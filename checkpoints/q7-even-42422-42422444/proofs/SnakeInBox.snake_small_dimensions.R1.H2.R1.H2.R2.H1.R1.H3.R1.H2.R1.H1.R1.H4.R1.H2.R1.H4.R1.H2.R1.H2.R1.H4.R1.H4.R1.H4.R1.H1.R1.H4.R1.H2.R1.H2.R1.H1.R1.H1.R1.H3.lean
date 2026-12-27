import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s38568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 1117021359509012586) (lf 15235080355) (lf 15235080355)) (node (lf 12819325103) (lf 1117009263874179136) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 792716003695263766) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017453136398098442) (lf 3211601) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1044936280432214152) (lf 810742495222071340) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 127008023060679) (lf 9150611997831264501844) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 828753596270444582) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5704491029) (lf 3539321) (lf 5704491029) (lf 5704491029)) (node (lf 12819226791) (lf 1008905279020466228) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 6789122469836043321352) (lf 6375989323) (lf 6375989323)) (lf 16040911055)) (node (node (lf 18143888236557) (lf 13422297099) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015777091735) (lf 8265105215404137693238) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 7231889365801174908940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1121531563521933496))) (node (node (node (lf 1597575) (lf 3457325) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 8264952078723155656732) (lf 15369347237) (lf 15369347237)) (node (lf 13624713411) (lf 1035953265466703936) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 7231889373497756303386) (lf 15369789603) (lf 15369789603))) (node (node (lf 253969) (lf 3391835) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 918828887084367916) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 127556839325832) (lf 8634103170363527299168) (lf 127556839325832) (lf 127556839325832)) (node (lf 16712016101) (lf 8191264189316566958122) (lf 16712016101) (lf 16712016101))) (node (node (lf 1237015) (lf 981870486713761803) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 8265096207105371308084) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (lf 15839592624)) (node (node (lf 88521223348365) (lf 128649974513675) (lf 88521223348365) (lf 88521223348365)) (node (lf 66524279136309) (lf 1008908577555349562) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224209946) (lf 7453376395475658784780) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 16510730430))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 918820090991345692) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565911115702276) (lf 1008923977697722454) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 128108474179749) (lf 765699903489130528) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 8412670155297269645356) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314800843) (lf 1103469879568367636) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962027) (lf 909835981749305414) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5972877321) (lf 1035922479140667403) (lf 5972877321) (lf 5972877321)) (node (lf 31339638464533) (lf 9150639001836842729524) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 6272568601973985820684) (lf 48933972254741) (lf 48933972254741)) (lf 1859763)) (node (node (lf 6375612447) (lf 1117004865827602443) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814629402) (lf 9150539925943575281722) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853205) (lf 7453223277486374420500) (lf 14832853205) (lf 14832853205)) (lf 3383707))) (node (node (node (lf 1368199) (lf 3211591) (lf 1368199) (lf 1368199)) (node (lf 15637733513) (lf 8486457122796149047324) (lf 15637733513) (lf 15637733513)) (node (lf 8412670172896167502018) (lf 8486529206778466173004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805324288199) (lf 792723700276658212) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 792721505079361672) (lf 3309935) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288719399) (lf 819754092523339828) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 5903588682303826657288) (lf 112713566560397) (lf 112713566560397)) (lf 15906676909)) (node (node (lf 50031738740763) (lf 1116991671687872523) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424645268) (lf 954873084379824182) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 6272613637970259607564) (lf 48934106488855) (lf 48934106488855)) (lf 16712130775)) (node (node (lf 123705863938193) (lf 1026940568519524363) (lf 123705863938193) (lf 123705863938193)) (node (lf 855786745484361882) (lf 128656283091008) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913148743045081579550) (lf 1044916484390453268) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3293455)))) (node (node (node (node (lf 548869) (lf 3227941) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 774704902110019612) (lf 1351717) (lf 1351717)) (node (lf 35738356162593) (lf 1035945568885194816) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101313244) (lf 882787996242837526) (lf 15101313244) (lf 15101313244))) (node (node (lf 112710479126669) (lf 3342673) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831877675) (lf 9150395803058917769260) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486430125394151096454) (lf 9150566962934502342742) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257893) (lf 8781478932684030279718) (lf 15638257893) (lf 15638257893))) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622125) (lf 1116991671687970868) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 738665111585325064) (lf 7449862223) (lf 7449862223)) (lf 16040943847)) (node (node (lf 1279039888305635348) (lf 116553870213131) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 135802505322663) (lf 9150566945342316298294) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769431) (lf 765688908372852748) (lf 66526963769431) (lf 66526963769431)) (lf 2007277))) (node (node (node (lf 873787397950718084) (lf 3211569) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499013) (lf 819740898383806492) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161600707) (lf 1117019159478976576) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 8560054946807259938842) (lf 15772442819) (lf 15772442819))) (node (node (lf 385031) (lf 3539291) (lf 385031) (lf 385031)) (node (lf 1053944579064422562) (lf 1008900880973955116) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 58829979639883) (lf 9150639026026098540640) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908937) (lf 7453367412465659838520) (lf 1908937) (lf 1908937))) (node (node (lf 100065692762246) (lf 810742494416699403) (lf 100065692762246) (lf 100065692762246)) (node (lf 3691405331) (lf 8043744285419708792884) (lf 3691405331) (lf 3691405331)) (node (lf 5839151123) (lf 7231790286609372577804) (lf 5839151123) (lf 5839151123)) (lf 811091)) (node (node (lf 121506840682637) (lf 112163608911948) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543157) (lf 1116994970222854202) (lf 4362543157) (lf 4362543157)) (node (lf 122610379350171) (lf 8560199054298754662412) (lf 122610379350171) (lf 122610379350171)) (lf 991329))) (node (node (node (lf 10000375941) (lf 3440955) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 1008892084880932892) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311491) (lf 1117012567778066522) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 828750298272432160) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5435957261) (lf 3228009) (lf 5435957261) (lf 5435957261)) (node (lf 103915460059277) (lf 8043744281021662281772) (lf 103915460059277) (lf 103915460059277)) (node (lf 1053962173398221003) (lf 1103489670777962516) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1071986469458690218) (lf 999910174259544138) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3825377289) (lf 98965106720820) (lf 3825377289) (lf 3825377289)) (node (lf 1387139475112755220) (lf 9150422830154240180278) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531270608053633044) (lf 7453160222693544607756) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007269)) (node (node (lf 4228112407) (lf 1026937269984591883) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559979) (lf 8634085135074296856634) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305037) (lf 7453313349478921994260) (lf 15101305037) (lf 15101305037)) (lf 3293449))) (node (node (node (lf 13490004101) (lf 3342663) (lf 13490004101) (lf 13490004101)) (node (lf 12416491657) (lf 8412679153700431380508) (lf 12416491657) (lf 12416491657)) (node (lf 8412670172895966150788) (lf 9150639015030982262860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 909817290051633188) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 8043600170231632674868) (lf 4228243499) (lf 4228243499)) (node (lf 1062970472097464516) (lf 5534689829625983565832) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 61030076833839)) (node (node (lf 85232590957989897410068490) (lf 981884780365135883) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 31339772698647) (lf 1026930678417883190) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 7453205258689818394636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2023607)) (node (node (lf 123156108116112) (lf 1117012563415990362) (lf 123156108116112) (lf 123156108116112)) (node (lf 12685058221) (lf 981896874993221696) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162959) (lf 720658409657204758) (lf 123710025162959) (lf 123710025162959)) (lf 3490073)))) (node (node (node (node (lf 286739) (lf 3260711) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 8264916049926136627228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362543137) (lf 1026940568519524416) (lf 4362543137) (lf 4362543137)) (node (lf 15101296800) (lf 720660608680460314) (lf 15101296800) (lf 15101296800))) (node (node (lf 112711552835717) (lf 3473749) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082665643) (lf 7896026213243641315372) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595147973) (lf 9150611998930776129622) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 792726998811541546) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136348821) (lf 810733703893778460) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369129474381430800) (lf 1008916279774150708) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14966972615) (lf 7453313342881852227592) (lf 14966972615) (lf 14966972615)) (lf 16040960233)) (node (node (lf 88521223397525) (lf 119852807749643) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361651925158) (lf 9150611981338590085174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 7453277316283856453644) (lf 6510288981) (lf 6510288981)) (lf 1941693))) (node (node (node (lf 2483101701) (lf 3375413) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 8412535038512355262492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 1035940077903855692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139264581) (lf 8560172040397571784730) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 81605370723245044590002182) (lf 3277151) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 1116987273641459756) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233316286277107722) (lf 1103469878763061256) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1630363545429098570) (lf 891813887195267128) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214780949) (lf 94562295316491) (lf 2214780949) (lf 2214780949)) (node (lf 12148170899) (lf 9150566944242804670516) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 666609716570521612) (lf 14295916691) (lf 14295916691)) (lf 2023669)) (node (node (lf 8117288054694580748428) (lf 128656283328618) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12416639157) (lf 1008916280176803898) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 6789077440436839301140) (lf 122610245001371) (lf 122610245001371)) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3244351) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 1116978477548437532) (lf 12416508069) (lf 12416508069)) (node (lf 112713432342661) (lf 1117019164847833190) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029942616135) (lf 909815091565248544) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5436088337) (lf 3391851) (lf 5436088337) (lf 5436088337)) (node (lf 6936768500368374268044) (lf 9150566939844758159404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921925) (lf 1103492970118201376) (lf 44535388921925) (lf 44535388921925)) (lf 1941739)) (node (node (lf 5972959241) (lf 918833285130780683) (lf 5972959241) (lf 5972959241)) (node (lf 99517816152213) (lf 963870381587300406) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364932) (lf 6125012663782550487052) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121147495)) (node (node (lf 2214846493) (lf 1117009264881107028) (lf 2214846493) (lf 2214846493)) (node (lf 105015911276715) (lf 9150639005135377612858) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832738461) (lf 882786896731209748) (lf 14832738461) (lf 14832738461)) (lf 3244301))) (node (node (node (lf 221195) (lf 3342667) (lf 221195) (lf 221195)) (node (lf 15637881009) (lf 8412724189696705167388) (lf 15637881009) (lf 15637881009)) (node (lf 12027664488512300269574) (lf 9150548947436481200212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805189808295) (lf 8781559996377811468324) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403111059) (lf 3539315) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 9150404814656219037748) (lf 7449600047) (lf 7449600047)) (node (lf 8707854107422429315212) (lf 8559955857719852957704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1648378493627121710)) (node (node (lf 120409073868947) (lf 102258876825611) (lf 120409073868947) (lf 120409073868947)) (node (lf 93694038668630720082395158) (lf 8633995060882726027318) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976533143) (lf 7231862344203410636812) (lf 122609976533143) (lf 122609976533143)) (lf 2039929)) (node (node (lf 2885984291) (lf 1053965465221333003) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 1053954470104891456) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 6493992586751244533782) (lf 14967070935) (lf 14967070935)) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 810733699129049116) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730115) (lf 1026943867054456896) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 6789149501329412243482) (lf 7181492323) (lf 7181492323))) (node (node (lf 918828891648401540) (lf 3408215) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129205167038635) (lf 9150404810258172526636) (lf 129205167038635) (lf 129205167038635)) (node (lf 127556839325892) (lf 9150612001129799385178) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638257865) (lf 7453367404769078444074) (lf 15638257865) (lf 15638257865))) (node (node (lf 954862087519248530) (lf 85770967187484) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1450157) (lf 8633995059783214399540) (lf 1450157) (lf 1450157)) (node (lf 1513254010252525584) (lf 5682263784414951669772) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 15973843176)) (node (node (lf 86322065875085) (lf 125353386082368) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653868811560468630) (lf 918836583665762362) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 828739302619283468) (lf 52232909840411) (lf 52232909840411)) (lf 16577847487))) (node (node (node (lf 4630618117) (lf 3506485) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 7527109337371195686940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042086981) (lf 981901280421822548) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 7453223284083444187168) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433735) (lf 3375461) (lf 1433735) (lf 1433735)) (node (lf 1351104630041640972) (lf 8265060173910305767468) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206509478091) (lf 1103492968507588616) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355938164155175485482) (lf 8560199078488010473528) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 2214780937) (lf 954857684640038923) (lf 2214780937) (lf 2214780937)) (node (lf 12550824099) (lf 8634103146174271488052) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 5682272791614206427148) (lf 14698569923) (lf 14698569923)) (lf 2023651)) (node (node (lf 8117414157133615890572) (lf 1026932871938015243) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1531963) (lf 1117002671233892410) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 693635712381304852) (lf 999920078253801626) (lf 999920078253801626)) (lf 3318163))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 11879637129) (lf 1117002669220626460) (lf 11879637129) (lf 11879637129)) (node (lf 125908377247941) (lf 9150548943038434689100) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798918) (lf 7453232293481722200100) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456909) (lf 3539307) (lf 11879456909) (lf 11879456909)) (node (lf 8707709974640019669132) (lf 9150611975841031946284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1495239061920104516) (lf 1103483074916057126) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1941733)) (node (node (lf 10330573028832359645192) (lf 1008905281637974068) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 9002857885867424759972) (lf 1035927976698970166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653250196) (lf 7453178237092054122508) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 7986798647)) (node (node (lf 53330676293661) (lf 1053959967663112203) (lf 53330676293661) (lf 53330676293661)) (node (lf 855787295844221098) (lf 119860189937728) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690034719) (lf 8560199058696801173524) (lf 53332690034719) (lf 53332690034719)) (lf 3162383))) (node (node (node (lf 42334217805837) (lf 3457357) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044936280432230564) (lf 9150611967044938924060) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 118210990497987) (lf 8634085149367948017748) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076843046387410583718) (lf 7010591501604692099110) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 918833285130879028) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 675614716802023432) (lf 5436465223) (lf 5436465223)) (lf 1958123)) (node (node (lf 981886983818403986) (lf 1026922976333217803) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93696104730989123407757334) (lf 8412670160794827784246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 6272640659568023879692) (lf 999917328870719638) (lf 999917328870719638)) (lf 8120901689)) (node (node (lf 12013838499) (lf 1053967664244621323) (lf 12013838499) (lf 12013838499)) (node (lf 11732417495893935505438) (lf 1008922871206674496) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 6789149499130388987926) (lf 1843297) (lf 1843297)) (lf 3375389))))) (node (node (node (node (node (lf 90117) (lf 3178785) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 1117021358502264843) (lf 12013887651) (lf 12013887651)) (node (lf 12819292335) (lf 981902372551442496) (lf 12819292335) (lf 12819292335)) (node (lf 6510288977) (lf 7453313350578433622038) (lf 6510288977) (lf 6510288977))) (node (node (lf 86321394720901) (lf 3244369) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400875) (lf 7822230229749414133804) (lf 1400875) (lf 1400875)) (node (lf 127007486173379) (lf 8634112170965712289876) (lf 127007486173379) (lf 127007486173379)) (node (lf 197919140266084) (lf 828753596807315494) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 5704687637) (lf 3187075) (lf 5704687637) (lf 5704687637)) (node (lf 16040452263) (lf 1026919677798383668) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 720650713075810312) (lf 7449731147) (lf 7449731147)) (lf 16040911023)) (node (node (lf 15944730714125) (lf 112159246352448) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717107859607) (lf 8486466144289054965814) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 7305676342096147333132) (lf 53332287348821) (lf 53332287348821)) (lf 136905708437688))) (node (node (node (lf 1335443) (lf 3506477) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 8412526031313100505116) (lf 12148056197) (lf 12148056197)) (node (lf 14161584323) (lf 1053967664244621376) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 7305676349792728727578) (lf 15772475619) (lf 15772475619))) (node (node (lf 253963) (lf 3440987) (lf 253963) (lf 253963)) (node (lf 1053937981860438178) (lf 954857684640202796) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 127556839309448) (lf 9150612004428334268512) (lf 127556839309448) (lf 127556839309448)) (node (lf 15638241481) (lf 8560199070791429079082) (lf 15638241481) (lf 15638241481))) (node (node (lf 5838921751) (lf 1008892084880637963) (lf 5838921751) (lf 5838921751)) (node (lf 3959857203) (lf 8412670159695316156468) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 6493920523659648335884) (lf 5839167571) (lf 5839167571)) (lf 974947)) (node (node (lf 103914654638229) (lf 136347495432199) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362543159) (lf 1026922976333267002) (lf 4362543159) (lf 4362543159)) (node (lf 1558295504352788506) (lf 8560181039900245147660) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 16510599358))) (node (node (node (lf 10000343173) (lf 3522871) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 954848888547180572) (lf 12282355879) (lf 12282355879)) (node (lf 117111478853827) (lf 1026938376207237206) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307497435301) (lf 792721501253402656) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1140957193) (lf 3539301) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577771) (lf 8486457131592242069548) (lf 130304007577771) (lf 130304007577771)) (node (lf 129207314768067) (lf 1103478675661520916) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 8191264204709729747014) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5973155863) (lf 1053936877918584843) (lf 5973155863) (lf 5973155863)) (node (lf 1387139475112869924) (lf 837769590544482358) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522516036) (lf 6493929530858903093260) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1728691)) (node (node (lf 2080595991) (lf 963886874261880843) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814563866) (lf 8265105217603160948794) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853197) (lf 6789149498030877360148) (lf 14832853197) (lf 14832853197)) (lf 3178761))) (node (node (node (lf 1630343) (lf 3227975) (lf 1630343) (lf 1630343)) (node (lf 12416589989) (lf 8634031075386093895708) (lf 12416589989) (lf 12416589989)) (node (lf 7822338331541218279556) (lf 9150611993433217990732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608413863) (lf 7010591500505180471332) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1204243) (lf 3342703) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 900819993112264756) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849485) (lf 6272523563778688778248) (lf 121509793849485) (lf 121509793849485)) (lf 15906480301)) (node (node (lf 85231410240267290920763402) (lf 100064618348598) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 963880283634581558) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 6789122472035066576908) (lf 52232641372183) (lf 52232641372183)) (lf 16712130743)) (node (node (lf 10805805200) (lf 1035947767908483083) (lf 10805805200) (lf 10805805200)) (node (lf 12685107381) (lf 136352864600128) (lf 12685107381) (lf 12685107381)) (node (lf 123710025195735) (lf 6272586621870053474326) (lf 123710025195735) (lf 123710025195735)) (lf 3326223)))) (node (node (node (node (lf 548871) (lf 3162407) (lf 548871) (lf 548871)) (node (lf 55528357404707) (lf 7527046286976412385308) (lf 55528357404707) (lf 55528357404707)) (node (lf 4362592305) (lf 1053959967663112256) (lf 4362592305) (lf 4362592305)) (node (lf 123709958095008) (lf 8781559988681230073878) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 112711552868493) (lf 3375445) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 819749694476828716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486466154191170060422) (lf 8412724221582542372950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 7453376409769309945894) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117110136283283) (lf 13422878731) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 918844287226576948) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 6789149491433807593480) (lf 13893198023) (lf 13893198023)) (lf 16040943823)) (node (node (lf 1279039888305635340) (lf 117656804573248) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 135802505322647) (lf 8412724203990356328502) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288983) (lf 8191120057635816423436) (lf 6510288983) (lf 6510288983)) (lf 2007261))) (node (node (node (lf 1089541) (lf 3244337) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 900819991501651996) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235342531) (lf 1117021358502264896) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 8781415875692177211418) (lf 15772442787) (lf 15772442787))) (node (node (lf 385055) (lf 3162463) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 1026915279751872556) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 9150621013826612281444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712016073) (lf 882806687403638840) (lf 16712016073) (lf 16712016073))) (node (node (lf 117657878806662) (lf 819749693805658123) (lf 117657878806662) (lf 117657878806662)) (node (lf 12282405043) (lf 8265105214304626065460) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 7305577262904345001996) (lf 14430150867) (lf 14430150867)) (lf 811059)) (node (node (lf 103914386137229) (lf 116561655423060) (lf 103914386137229) (lf 103914386137229)) (node (lf 66524816023605) (lf 954873084648259642) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439179) (lf 8781559983183671934988) (lf 121510733439179) (lf 121510733439179)) (lf 991297))) (node (node (node (lf 11074117765) (lf 3473723) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 1026906483658850332) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377182403) (lf 1117015866312949856) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 8560118000500578123808) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473609) (lf 3309929) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125901) (lf 8265105209906579554348) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053962173263995074) (lf 1103492969312894996) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1071986469458493610) (lf 8781695125257353756746) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5972860937) (lf 98960341893131) (lf 5972860937) (lf 5972860937)) (node (lf 101716973740197) (lf 109963377115190) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531272257522401300) (lf 675616915825278988) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2007253)) (node (node (lf 6375596055) (lf 1035944469373550603) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559963) (lf 9150593969139103825978) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101304989) (lf 8191183112428646236180) (lf 15101304989) (lf 15101304989)) (lf 3326217))) (node (node (node (lf 13490069641) (lf 3162443) (lf 13490069641) (lf 13490069641)) (node (lf 15637880997) (lf 8634040082585348653084) (lf 15637880997) (lf 15637880997)) (node (lf 8412670172896167501956) (lf 8265105231896812109908) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941383) (lf 909817290588504100) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403094675) (lf 3424627) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 8264961099116549947444) (lf 7449468971) (lf 7449468971)) (node (lf 990904631520952460) (lf 5682263782215928414216) (lf 990904631520952460) (lf 990904631520952460)) (lf 1648378493627318350)) (node (node (lf 102814874558611) (lf 1008906378532012043) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307680295) (lf 1053952276182155318) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631495) (lf 720652912099065868) (lf 122609976631495) (lf 122609976631495)) (lf 16577781975)) (node (node (lf 15033704592) (lf 1117012562409111563) (lf 15033704592) (lf 15033704592)) (node (lf 12685058205) (lf 1008918473160097856) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 8560009908611962896406) (lf 15101321431) (lf 15101321431)) (lf 3522841)))) (node (node (node (node (lf 548899) (lf 3309863) (lf 548899) (lf 548899)) (node (lf 10773348927598900822020) (lf 8486276978811053899804) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362477601) (lf 1035947767908483136) (lf 4362477601) (lf 4362477601)) (node (lf 1859683) (lf 6272631660065350516762) (lf 1859683) (lf 1859683))) (node (node (lf 112711552966797) (lf 3490133) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 8264961094718503436332) (lf 129204361732267) (lf 129204361732267)) (node (lf 110514274869385) (lf 9150621006130030886998) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908967) (lf 7305739408983605051434) (lf 1908967) (lf 1908967))) (node (node (lf 117110136283269) (lf 810733698323546123) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 1117002670831239220) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 828737104132898824) (lf 16040714439) (lf 16040714439)) (lf 16040960177)) (node (node (lf 88521223397517) (lf 123151745286151) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361651925142) (lf 9150620988537844842550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 792710506137124876) (lf 8120901717) (lf 8120901717)) (lf 1810621))) (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 8633895967397272535068) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1053954476413370444) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 7453376403172240179226) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187975) (lf 3318163) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 918844286689706028) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 1103478674856214536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098538) (lf 8781541992974418231352) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1543675913) (lf 109962706608172) (lf 1543675913) (lf 1543675913)) (node (lf 12550856883) (lf 8412724202890844700724) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 8191020978444014092300) (lf 14698602707) (lf 14698602707)) (lf 2007267)) (node (node (lf 8117414157133615939732) (lf 136352864723064) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711622839) (lf 1026930678686318650) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 675621313871790100) (lf 120410684874907) (lf 120410684874907)) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3277119) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 954873082634993692) (lf 11208532105) (lf 11208532105)) (node (lf 125908377215173) (lf 1117021363871088746) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616103) (lf 1044923081460219936) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5436219409) (lf 3441003) (lf 5436219409) (lf 5436219409)) (node (lf 8707709976289488486564) (lf 8634085127377715462188) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 134700912476192) (lf 44535388921869) (lf 44535388921869)) (lf 15906726117)) (node (node (lf 5973155873) (lf 954862086109429812) (lf 5973155873) (lf 5973155873)) (node (lf 103916265447573) (lf 981884780365217846) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364884) (lf 6272586616372495335436) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121147479)) (node (node (lf 2214830097) (lf 1117009263874179083) (lf 2214830097) (lf 2214830097)) (node (lf 105015911276699) (lf 112163608428608) (lf 105015911276699) (lf 105015911276699)) (node (lf 8265136760400524181660) (lf 8560172037099036901396) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260685))) (node (node (node (lf 352267) (lf 3375437) (lf 352267) (lf 352267)) (node (lf 15637815433) (lf 9150593952646429409308) (lf 15637815433) (lf 15637815433)) (node (lf 12027736546106338197510) (lf 9150566961834990714964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266394310) (lf 1044925280483475492) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 837768491032854580) (lf 11879702699) (lf 11879702699)) (node (lf 1062970472097415308) (lf 5903633718300100444168) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1648378493358686254)) (node (node (lf 102265051635858) (lf 109963645501451) (lf 102265051635858) (lf 102265051635858)) (node (lf 93696104730989123407855654) (lf 9150503894947532996662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068439) (lf 7453223273088327909388) (lf 135804653068439) (lf 135804653068439)) (lf 8121147481)) (node (node (lf 2886000675) (lf 1117015861950873696) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244535) (lf 1117004865827602496) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 6789140491931134230550) (lf 14967070927) (lf 14967070927)) (lf 3277083)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 900818891990007836) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570601027) (lf 1035951066443415616) (lf 5570601027) (lf 5570601027)) (node (lf 15504023779) (lf 7453232287984164061210) (lf 15504023779) (lf 15504023779))) (node (node (lf 918828892453732493) (lf 3424599) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102816082649251) (lf 837764092986343468) (lf 102816082649251) (lf 102816082649251)) (node (lf 110514207752328) (lf 9150621008329054142554) (lf 110514207752328) (lf 110514207752328)) (node (lf 16712016101) (lf 882798991359115306) (lf 16712016101) (lf 16712016101))) (node (node (lf 954862087049461892) (lf 85766202163211) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11879686289) (lf 9150503893848021368884) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 5903624713299868942348) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 130857723297968)) (node (node (lf 121506572230805) (lf 125351036977163) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515577) (lf 954865381221597242) (lf 1515577) (lf 1515577)) (node (lf 50033349713947) (lf 828739303156154380) (lf 50033349713947) (lf 50033349713947)) (lf 16577716415))) (node (node (node (lf 2483200005) (lf 3522869) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 7896044218846057807900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55530505150469) (lf 1008922878186094676) (lf 55530505150469) (lf 55530505150469)) (node (lf 1603338648727093284) (lf 738678305724858400) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1695879) (lf 3391845) (lf 1695879) (lf 1695879)) (node (lf 1351106279510409228) (lf 9150503889449974857772) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410282221763) (lf 134699301863432) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407546245323) (lf 101160975990840) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3825475607) (lf 981879285827190828) (lf 3825475607) (lf 3825475607)) (node (lf 12550824083) (lf 9150611980239078457396) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 5903633720499123699724) (lf 14698569875) (lf 14698569875)) (lf 2023635)) (node (node (lf 2214846491) (lf 1053954470104891403) (lf 2214846491) (lf 2214846491)) (node (lf 34638576050203) (lf 7822338323837052616762) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 6789122476433113088020) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326211))) (node (node (node (lf 581639) (lf 3195205) (lf 581639) (lf 581639)) (node (lf 15637815463) (lf 8633995046589074866204) (lf 15637815463) (lf 15637815463)) (node (lf 117111747289221) (lf 9150566957436944203852) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 765702101975515172) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805715081) (lf 3162479) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488437388) (lf 8634112148975479734316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495239061920104460) (lf 5460866824533992112136) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1941709)) (node (node (lf 10330573028833030750216) (lf 1026919677798285323) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 9002857885867424759956) (lf 1053942375476887606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 693631314334793740) (lf 1761367) (lf 1761367)) (lf 7986667575)) (node (node (lf 4362346513) (lf 1117010364392734806) (lf 4362346513) (lf 4362346513)) (node (lf 855787295844221082) (lf 123158724870208) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 81369766690836) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211535))) (node (node (node (lf 80999653353768227677749252) (lf 3490125) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044931881714614408) (lf 8634112140179386712092) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 127007083520195) (lf 9150593983432754987092) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266164902) (lf 7231952430489609371686) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 954862082686713908) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 8559964864919107715080) (lf 6376005711) (lf 6376005711)) (lf 16040943823)) (node (node (lf 119859250946194) (lf 1116994970222805003) (lf 119859250946194) (lf 119859250946194)) (node (lf 105015777091763) (lf 8634031089679745056822) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568553951382) (lf 6789149493632830849036) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 66527500640313)) (node (node (lf 15235063971) (lf 1117018059967332363) (lf 15235063971) (lf 15235063971)) (node (lf 11732417495893667069982) (lf 1026937269984591936) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018385) (lf 747680007421476886) (lf 53332690018385) (lf 53332690018385)) (lf 3440925))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 6641602571436743295004) (lf 15235113123) (lf 15235113123)) (node (lf 105015844192430) (lf 1008923970718318656) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332287299617) (lf 828744800714293270) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112709673787525) (lf 3260753) (lf 112709673787525) (lf 112709673787525)) (node (lf 58827026571307) (lf 8264952087519248678956) (lf 58827026571307) (lf 58827026571307)) (node (lf 127008023109831) (lf 9150621005030519259220) (lf 127008023109831) (lf 127008023109831)) (node (lf 197920146923622) (lf 8191183122324250886182) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 1035926877187342388) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 8560009900915381501960) (lf 6375989319) (lf 6375989319)) (lf 1958095)) (node (node (lf 18143888187405) (lf 116553870213127) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642841239) (lf 9150548930943806783542) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 7453250294686092181516) (lf 66526426882133) (lf 66526426882133)) (lf 1121531563521933496))) (node (node (node (lf 1597587) (lf 3522861) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 8633886960198017777692) (lf 15369412773) (lf 15369412773)) (node (lf 15235326147) (lf 1117018059967332416) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 7453250302382673575962) (lf 15504007363) (lf 15504007363))) (node (node (lf 385035) (lf 3473755) (lf 385035) (lf 385035)) (node (lf 1053944579064430763) (lf 963864884029161516) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1663051) (lf 8634112177562782056544) (lf 1663051) (lf 1663051)) (node (lf 16712016073) (lf 1044928579018358826) (lf 16712016073) (lf 16712016073))) (node (node (lf 84023517546408279781031942) (lf 1026906483658555403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 8634031088580233429044) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 6789068428839538032652) (lf 6107603027) (lf 6107603027)) (lf 974931)) (node (node (lf 121506840682645) (lf 136348502523968) (lf 121506840682645) (lf 121506840682645)) (node (lf 66524816023607) (lf 1035930175722225722) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765570287405265141786) (lf 909804095912099852) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 15973728446))) (node (node (node (lf 11074084997) (lf 3359035) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 963856087936139292) (lf 15503581351) (lf 15503581351)) (node (lf 125907571876035) (lf 1117010368754810966) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229124) (lf 7305739403486046912544) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 2214731789) (lf 3457383) (lf 2214731789) (lf 2214731789)) (node (lf 103915460059301) (lf 8634031084182186917932) (lf 103915460059301) (lf 103915460059301)) (node (lf 981897982156300482) (lf 1103483073708097556) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 129207851638955) (lf 8560199086184591867974) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214764553) (lf 1116987274648551468) (lf 2214764553) (lf 2214764553)) (node (lf 1387139475112869908) (lf 7527109351664846848054) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522515988) (lf 6789077436038792790028) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1108019663920054450)) (node (node (lf 4228112411) (lf 981901273039798283) (lf 4228112411) (lf 4228112411)) (node (lf 1414162721943142426) (lf 9150548933142830039098) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853149) (lf 7453250299084138692628) (lf 14832853149) (lf 14832853149)) (lf 3211529))) (node (node (node (lf 1188959098322862084) (lf 3260743) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879620745) (lf 9150539909450900865052) (lf 11879620745) (lf 11879620745)) (node (lf 8412634141899923931268) (lf 8634112166567665778764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 828752497295687716) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 7822239241346715402292) (lf 7449485359) (lf 7449485359)) (node (lf 130305886871693) (lf 7453115184498247565320) (lf 130305886871693) (lf 130305886871693)) (lf 1957999)) (node (node (lf 85232590831888008332066826) (lf 100059853537291) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638441930791) (lf 981894682144096310) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151126) (lf 7231844329804901122060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023655)) (node (node (lf 123156108116112) (lf 1053962168632688730) (lf 123156108116112) (lf 123156108116112)) (node (lf 12685107373) (lf 954875276826345536) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195727) (lf 6789122477532624715798) (lf 123710025195727) (lf 123710025195727)) (lf 3277079)))) (node (node (node (node (lf 286731) (lf 3211559) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 7822194192156302082076) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592289) (lf 1117010363385823296) (lf 4362592289) (lf 4362592289)) (node (lf 123709958095008) (lf 1044917583902081046) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 95118293049477) (lf 3391829) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 900819992575393836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466157489772093574) (lf 8634085150467459645526) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257893) (lf 8560199068592405823526) (lf 15638257893) (lf 15638257893))) (node (node (lf 99516339626117) (lf 126452897726475) (lf 99516339626117) (lf 99516339626117)) (node (lf 1369121227842879504) (lf 954873084245606452) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966972619) (lf 7453250292487068925960) (lf 14966972619) (lf 14966972619)) (lf 16040911055)) (node (node (lf 1279038238836817932) (lf 117653516058635) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 135801968320663) (lf 8634085132875273601078) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 8560054939110678544396) (lf 8120901719) (lf 8120901719)) (lf 2007229))) (node (node (node (lf 872488965) (lf 3309873) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 7527091322972686172188) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 954875284611039308) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 7453313352777456877594) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647199) (lf 3211615) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 1035922479140831276) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 9150639028225121796196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 882806687940509752) (lf 1925227) (lf 1925227))) (node (node (lf 963870385950048390) (lf 837764092583575563) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550840499) (lf 9150548929844295155764) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 7453151215494289850380) (lf 14698586323) (lf 14698586323)) (lf 679987)) (node (node (lf 121506572181645) (lf 123158724870151) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120639541) (lf 963880283903017018) (lf 8120639541) (lf 8120639541)) (node (lf 122610245066955) (lf 1044912086343942156) (lf 122610245066955) (lf 122610245066955)) (lf 794689))) (node (node (node (lf 13221601413) (lf 3506491) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1035913683047809052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 1117018065336205412) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 882793493800976416) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5435957257) (lf 3342697) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 9150548925446248644652) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173398212802) (lf 134700107169812) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1062978719843958954)) (node (node (lf 5973155861) (lf 109963243479092) (lf 5973155861) (lf 5973155861)) (node (lf 101716973740181) (lf 918834384642506806) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 8559964867118130970636) (lf 117112149942421) (lf 117112149942421)) (lf 2007221)) (node (node (lf 6375858207) (lf 1053958870097805396) (lf 6375858207) (lf 6375858207)) (node (lf 103916399648939) (lf 9150611983537613340730) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832804045) (lf 7453367392674450538516) (lf 14832804045) (lf 14832804045)) (lf 3178765))) (node (node (node (lf 900799099506311300) (lf 3195211) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15637717129) (lf 9150548916650155622428) (lf 15637717129) (lf 15637717129)) (node (lf 1630279) (lf 8412679184486756958292) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 8191264186018032074788) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013707411) (lf 3473779) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 8412535051706494795828) (lf 4228243495) (lf 4228243495)) (node (lf 1062962225558880396) (lf 5903624711100845686792) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1648378493627318318)) (node (node (lf 120407060603027) (lf 1026920777309929483) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 1117002670965456950) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 8560009903114404757516) (lf 122609976631447) (lf 122609976631447)) (lf 16577781943)) (node (node (lf 1335331) (lf 1026943867054456843) (lf 1335331) (lf 1335331)) (node (lf 12684992669) (lf 1026932871938015296) (lf 12684992669) (lf 12684992669)) (node (lf 15101321423) (lf 6125057705276382412822) (lf 15101321423) (lf 15101321423)) (lf 3162395)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 8633850931400998748188) (lf 12148056227) (lf 12148056227)) (node (lf 1597507) (lf 1053962166686400576) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 7453223280784909303834) (lf 6913040483) (lf 6913040483))) (node (node (lf 774704907479523460) (lf 3539285) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102815948431523) (lf 8412535047308448284716) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595147913) (lf 9150639020528540401750) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 7453313361573549899818) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 810733704834072708) (lf 819740897712504843) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1450159) (lf 8043699249423435006004) (lf 1450159) (lf 1450159)) (node (lf 16040845519) (lf 1044909887320686600) (lf 16040845519) (lf 16040845519)) (lf 16040927409)) (node (node (lf 103914654638235) (lf 123154362794048) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076626847213796245654) (lf 9150639002936354357302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 7231952416195958210572) (lf 8120967257) (lf 8120967257)) (lf 134156258083004))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 9150404801462079504412) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412128323) (lf 1117004871196672076) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603338648727339076) (lf 8781559990880253329434) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1433745) (lf 3342687) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458404) (lf 1008916279237279788) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 113813212455107) (lf 1103486371437723656) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630363545428901930) (lf 909828285167910968) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3825393685) (lf 109962705862667) (lf 3825393685) (lf 3825393685)) (node (lf 12282388643) (lf 8634085131775761973300) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 8559955859918876213260) (lf 14430134467) (lf 14430134467)) (lf 2007251)) (node (node (lf 8117414157133615939724) (lf 136352864600075) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711622837) (lf 1035937877941076026) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253867210) (lf 8559964871516177481748) (lf 999920078253867210) (lf 999920078253867210)) (lf 3252619))) (node (node (node (lf 73735) (lf 3309887) (lf 73735) (lf 73735)) (node (lf 15637733541) (lf 1008916278163537948) (lf 15637733541) (lf 15637733541)) (node (lf 117111478853765) (lf 8634031101774372962380) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 6789149506826970382372) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731940489) (lf 3457387) (lf 9731940489) (lf 9731940489)) (node (lf 8707655931444491223180) (lf 9150593961442522431532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 1103483074781839396) (lf 42336231399437) (lf 42336231399437)) (lf 15906726093)) (node (node (lf 5973155849) (lf 954862082686615563) (lf 5973155849) (lf 5973155849)) (node (lf 101716973625493) (lf 1008906378532094006) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098995421161226388) (lf 6789095450437302304780) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121147447)) (node (node (lf 4362346525) (lf 1008923970718318603) (lf 4362346525) (lf 4362346525)) (node (lf 105015911211163) (lf 116561655005248) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 909808493958610964) (lf 1826911) (lf 1826911)) (lf 3293453))) (node (node (node (lf 614411) (lf 3391821) (lf 614411) (lf 614411)) (node (lf 15637880969) (lf 8486529180390187106332) (lf 15637880969) (lf 15637880969)) (node (lf 12027736550504854511622) (lf 8412724220483030745172) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870068535266394278) (lf 6789167522324991524902) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 3375481) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 9150422829054728552500) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 6493929528659879837704) (lf 1695823) (lf 1695823)) (lf 13503516619794991923246)) (node (node (lf 119857237680274) (lf 954865381221548043) (lf 119857237680274) (lf 119857237680274)) (node (lf 93696104730989123407855638) (lf 7896161326730020814902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 738667310608580620) (lf 135804116066455) (lf 135804116066455)) (lf 8121032793)) (node (node (lf 11208532131) (lf 1117015860944044043) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148527) (lf 963886874261880896) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967038159) (lf 7010501420816051503126) (lf 14967038159) (lf 14967038159)) (lf 3293467)))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 7822230220953321111580) (lf 12148121765) (lf 12148121765)) (node (lf 5033746499) (lf 1053965465221333056) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 6494019610548032061466) (lf 15772459235) (lf 15772459235))) (node (node (lf 918828892453707908) (lf 3490135) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 129204361715875) (lf 9150422824656682041388) (lf 129204361715875) (lf 129204361715875)) (node (lf 1044945627757707400) (lf 9150639022727563657306) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241481) (lf 909820588586516522) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822230220957683957892) (lf 954848888546885643) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450129) (lf 7896161325630509187124) (lf 1450129) (lf 1450129)) (node (lf 1513262256791076880) (lf 6051198665889813790732) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 15973843120)) (node (node (lf 103914386186381) (lf 126450682822667) (lf 103914386186381) (lf 103914386186381)) (node (lf 35737953558581) (lf 963872580610555962) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224275530) (lf 7453340366678639755276) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 16040845503))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 9150422815860589019164) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953868503918561476612) (lf 1117009269243183188) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 128108474425541) (lf 6789149504627947126816) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695919) (lf 3424613) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 7896161321232462676012) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206375243971) (lf 1103463281961631756) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407546245291) (lf 1044936275599753272) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5972959255) (lf 1008900883591462956) (lf 5972959255) (lf 5972959255)) (node (lf 6863008549520194945170) (lf 8634112153373526245428) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8043744303020015894674) (lf 6051207673089068548108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023603)) (node (node (lf 2214846487) (lf 1117004865827602439) (lf 2214846487) (lf 2214846487)) (node (lf 32439015923739) (lf 9150503897146556252218) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 720657310145576980) (lf 999919527894007962) (lf 999919527894007962)) (lf 3514795))) (node (node (node (lf 1122439) (lf 3227973) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 9150503880653881835548) (lf 12416508041) (lf 12416508041)) (node (lf 125907840311429) (lf 8634085144969901506636) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608643271) (lf 765702102512386084) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879456905) (lf 3244399) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 9150620983040286703660) (lf 1433647) (lf 1433647)) (node (lf 1495237412451287052) (lf 5534653800828964536328) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1941677)) (node (node (lf 1269787) (lf 1053941275965161483) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 1116992771199598646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775721031) (lf 8781343810401557757964) (lf 52232775721031) (lf 52232775721031)) (lf 2040055)) (node (node (lf 6510092321) (lf 1117010363385823243) (lf 6510092321) (lf 6510092321)) (node (lf 855787295844155546) (lf 125357748158528) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913153249393756454942) (lf 1044916484390387732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244303))) (node (node (node (lf 81000833945388945089052676) (lf 3539277) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044936279761125512) (lf 9150620974244193681436) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 118211393167559) (lf 8486529211176512684116) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 7305739406784581795878) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 963869282075672628) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 5903651732698609958920) (lf 7449747535) (lf 7449747535)) (lf 16040943791)) (node (node (lf 1286173) (lf 13422297095) (lf 1286173) (lf 1286173)) (node (lf 101717107957911) (lf 9150539923744552026166) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 7453232280287582666764) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 13872496543862660726840)) (node (node (lf 11476983971) (lf 1053968763756265483) (lf 11476983971) (lf 11476983971)) (node (lf 11732412989545260630046) (lf 1035944469373550656) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338137) (lf 6494019608349008805910) (lf 6510338137) (lf 6510338137)) (lf 3473693))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 6715389547731715719196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356228145) (lf 1026938369496236096) (lf 35738356228145) (lf 35738356228145)) (node (lf 123710025212065) (lf 8560117995003019984918) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 95118293082253) (lf 3293521) (lf 95118293082253) (lf 95118293082253)) (node (lf 58826892337187) (lf 8633886968994110799916) (lf 58826892337187) (lf 58826892337187)) (node (lf 7896134315035445444742) (lf 9150639019429028773972) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 197920146923620) (lf 8560118003799113007142) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 1053941275965259828) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 7453223270889304653832) (lf 7449731143) (lf 7449731143)) (lf 1958063)) (node (node (lf 10477894764999764770828) (lf 116557292929088) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015642742935) (lf 8634058111277509328950) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 765688907835981836) (lf 5973401685) (lf 5973401685)) (lf 136905574121656))) (node (node (node (lf 1597603) (lf 3178801) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 9150395794262824747036) (lf 15369281669) (lf 15369281669)) (node (lf 13624729795) (lf 1053968763756265536) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 765696604954247194) (lf 15504007331) (lf 15504007331))) (node (node (lf 647179) (lf 3490139) (lf 647179) (lf 647179)) (node (lf 1053944578930204834) (lf 981879282807078956) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 58829979623499) (lf 9150621011627589025888) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040041) (lf 1044931877553242160) (lf 2040041) (lf 2040041))) (node (node (lf 118209782145171) (lf 1116978477548142603) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405347) (lf 9150539922645040398388) (lf 3691405347) (lf 3691405347)) (node (lf 6107619411) (lf 7010429357724455305228) (lf 6107619411) (lf 6107619411)) (lf 974899)) (node (node (lf 103914654638221) (lf 136347495432203) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639543) (lf 1053944574500143162) (lf 8120639543) (lf 8120639543)) (node (lf 122610379350219) (lf 909804096448970764) (lf 122610379350219) (lf 122610379350219)) (lf 135255903944894))) (node (node (node (lf 13221568645) (lf 3391803) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 981870486714056732) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289283) (lf 1008926176720978010) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074085041039229092) (lf 7453313356075991760928) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3288473613) (lf 3178857) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 9150539918246993887276) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053955576194228418) (lf 1103486372243030036) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1071986469458690250) (lf 8781560015069509140550) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5972959253) (lf 1116987273641295883) (lf 5972959253) (lf 5972959253)) (node (lf 1387137825643986964) (lf 8486340043499488362550) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12544182333624451366932) (lf 7305586270103599759372) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2040053)) (node (node (lf 6375596059) (lf 1008922871206674443) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559987) (lf 9150566947541339553850) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305045) (lf 7231952420594004721684) (lf 15101305045) (lf 15101305045)) (lf 3227913))) (node (node (node (lf 9731907717) (lf 3293511) (lf 9731907717) (lf 9731907717)) (node (lf 15637815461) (lf 8265105201110486532124) (lf 15637815461) (lf 15637815461)) (node (lf 8412670170696942895236) (lf 9150621000632472748108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 8191183121224739258404) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5570224147) (lf 3359091) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 7896026217641687826484) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 630578720528236552) (lf 130305886822541) (lf 130305886822541)) (lf 61030076833871)) (node (node (lf 85232590957988797898440714) (lf 954863182198259723) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 34638441930775) (lf 1008916279908368438) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511405016791359471638) (lf 7305631306099873546252) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2023639)) (node (node (lf 15033704604) (lf 1053962166686400523) (lf 15033704604) (lf 15033704604)) (node (lf 12685107357) (lf 963882476215304256) (lf 12685107357) (lf 12685107357)) (node (lf 15101321435) (lf 7453205264187376533526) (lf 15101321435) (lf 15101321435)) (lf 3408153)))) (node (node (node (node (lf 548875) (lf 3227943) (lf 548875) (lf 548875)) (node (lf 55528357404677) (lf 7895981168451274506268) (lf 55528357404677) (lf 55528357404677)) (node (lf 35737953509409) (lf 1008926169741606976) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101313184) (lf 6272613645666841002010) (lf 15101313184) (lf 15101313184))) (node (node (lf 112710479093893) (lf 3424597) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267569981440010) (lf 7822239236948668891180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486466157489704943750) (lf 9150593984532266614870) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 8781559997477323096102) (lf 16712016103) (lf 16712016103))) (node (node (lf 117108525670533) (lf 774704900767711243) (lf 117108525670533) (lf 117108525670533)) (node (lf 11215908654132681342992) (lf 963880283500363828) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 792708307113869320) (lf 16040714443) (lf 16040714443)) (lf 16040911023)) (node (node (lf 1279039888305586188) (lf 119855827861568) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7010591510958326464662) (lf 9150593966940080570422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 8781415867995595816972) (lf 66526963769429) (lf 66526963769429)) (lf 1941725))) (node (node (node (lf 1409359877) (lf 3326257) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 7822239228152575868956) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 981896882375311436) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 828746999737548826) (lf 1876069) (lf 1876069))) (node (node (lf 647215) (lf 3244383) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 1053936877918748716) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385855918090) (lf 9150639029324633423974) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 7453376419664914595896) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117659959222406) (lf 94567060209708) (lf 117659959222406) (lf 117659959222406)) (node (lf 12148170915) (lf 8634058110177997701172) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 666609716033650700) (lf 14295916739) (lf 14295916739)) (lf 1666396739890462770)) (node (node (lf 6936696433977169445004) (lf 125357748158475) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8120705081) (lf 981894682412531770) (lf 8120705081) (lf 8120705081)) (node (lf 122610245066907) (lf 5903633724897170210836) (lf 122610245066907) (lf 122610245066907)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3522875) (lf 11074183301) (lf 11074183301)) (node (lf 11879637157) (lf 1053928081825726492) (lf 11879637157) (lf 11879637157)) (node (lf 125907840344261) (lf 1053968770064531558) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 8560172043696106668064) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 3359083) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577741) (lf 8634058105779951190060) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 134700107235348) (lf 1679437) (lf 1679437)) (lf 1071985919098699946)) (node (node (lf 3825475593) (lf 109963242799115) (lf 3825475593) (lf 3825475593)) (node (lf 103915996995733) (lf 954863182198341686) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510330671253) (lf 5903651734897633214476) (lf 121510330671253) (lf 121510330671253)) (lf 2023543)) (node (node (lf 1318945) (lf 1053958868151468043) (lf 1318945) (lf 1318945)) (node (lf 103916399583387) (lf 9150620990736868098106) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832803997) (lf 882786896194338836) (lf 14832803997) (lf 14832803997)) (lf 3195149))) (node (node (node (lf 106507) (lf 3244363) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 9150566931048665137180) (lf 12416589961) (lf 12416589961)) (node (lf 56630687948871) (lf 8486466160781729382484) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 8560199067492894195748) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3506547) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 8486322028001467220020) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097464460) (lf 666607517547266056) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 13503516619794991923246)) (node (node (lf 120409073885339) (lf 1116992772206690358) (lf 120409073885339) (lf 120409073885339)) (node (lf 65425170161703) (lf 8412634131997808754742) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068487) (lf 6272631652368769122316) (lf 135804653068487) (lf 135804653068487)) (lf 16577650871)) (node (node (lf 2617548835) (lf 1035951066443415563) (lf 2617548835) (lf 2617548835)) (node (lf 851282596235411612) (lf 1035940071326974016) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 122610245099727) (lf 6272631657866327261206) (lf 122610245099727) (lf 122610245099727)) (lf 3195163)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 9150359765465805717532) (lf 15369281699) (lf 15369281699)) (node (lf 4765294659) (lf 1117012562409111616) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 6272640667264605274138) (lf 7181475939) (lf 7181475939))) (node (node (lf 918820095555379332) (lf 3359063) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129204227498147) (lf 8633895976193365557292) (lf 129204227498147) (lf 129204227498147)) (node (lf 128106595131529) (lf 9150593986731289870426) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016103) (lf 828755795830571050) (lf 16712016103) (lf 16712016103))) (node (node (lf 954848892909928580) (lf 837755296490422283) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11879686289) (lf 8265060178308352278580) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 5534689831825006821388) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 15906709681)) (node (node (lf 121506840682651) (lf 123151745286155) (lf 121506840682651) (lf 121506840682651)) (node (lf 9076653869361651826838) (lf 109963645550650) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 7453313345080875483148) (lf 1794139) (lf 1794139)) (lf 16577847519))) (node (node (node (lf 2483134469) (lf 3473717) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 837755296893321244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530505150531) (lf 963886881912307796) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603338648727339044) (lf 6272631663363885400096) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1695889) (lf 3514795) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458380) (lf 1117002670294368300) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410416455883) (lf 1103490769484300296) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630361895557480490) (lf 909828285704781880) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5972877333) (lf 918828887084204043) (lf 5972877333) (lf 5972877333)) (node (lf 12282388627) (lf 9150593965840568942644) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 8781316788803793485836) (lf 14430134419) (lf 14430134419)) (lf 2007219)) (node (node (lf 8117414155484147122316) (lf 954875280248963148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 136351858475188) (lf 1053952276450590778) (lf 136351858475188) (lf 136351858475188)) (node (lf 999920078253867162) (lf 6272586620770541846548) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260675))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 1053952274437324828) (lf 12416589991) (lf 12416589991)) (node (lf 125907571875973) (lf 9150539935839179931724) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 7010510435711887654948) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 3506539) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486540) (lf 8486529189186280128556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 134701180977188) (lf 44535388872717) (lf 44535388872717)) (lf 15906726061)) (node (node (lf 10330573028833030750228) (lf 981883680853491723) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 103915996881045) (lf 1026920777310011446) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 7305604284502109274124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986798679)) (node (node (lf 6509830173) (lf 1035945568885194763) (lf 6509830173) (lf 6509830173)) (node (lf 102816351084699) (lf 117661166649408) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 909808494495481876) (lf 53332690034775) (lf 53332690034775)) (lf 3326221))) (node (node (node (lf 1155085) (lf 3440973) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 8634103132980131954716) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821735768159698950) (lf 8486511196778003169364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8781695141208057757862) (lf 6789194543922755797030) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013756563) (lf 3408249) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 109963242897460) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 6789077433839769534472) (lf 5436465227) (lf 5436465227)) (lf 16040943847)) (node (node (lf 119859250954395) (lf 981886979388424203) (lf 119859250954395) (lf 119859250954395)) (node (lf 93696104703966975552176150) (lf 8265096208204882935862) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568553951430) (lf 8560027917512914272268) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121032761)) (node (node (lf 11476967587) (lf 1035953265466703883) (lf 11476967587) (lf 11476967587)) (node (lf 96111964126363120197550110) (lf 981901273039798336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708973774) (lf 738672808166719510) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3326235)))) (node (node (node (node (lf 1335431) (lf 3440941) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 7896017197248293535772) (lf 11611185285) (lf 11611185285)) (node (lf 13356277955) (lf 1117015860944044096) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 6789167515727921758234) (lf 15369789635) (lf 15369789635))) (node (node (lf 139275) (lf 3359067) (lf 139275) (lf 139275)) (node (lf 129205167022243) (lf 109962706026540) (lf 129205167022243) (lf 129205167022243)) (node (lf 1044945627757707400) (lf 8486529217773582450784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908965) (lf 909820589123387434) (lf 1908965) (lf 1908965))) (node (node (lf 954862087519248516) (lf 963856087935844363) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466419) (lf 8043735278220454035508) (lf 1466419) (lf 1466419)) (node (lf 1513262256791060496) (lf 6124985642184786214924) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 15973810352)) (node (node (lf 121506572230797) (lf 128651921014848) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825655861) (lf 981886979388473402) (lf 3825655861) (lf 3825655861)) (node (lf 1558297154224275482) (lf 7453367388276404027404) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 16510730462))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 109961632284700) (lf 12282290339) (lf 12282290339)) (node (lf 11953940561512599404548) (lf 981902379933450326) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 125909316706469) (lf 7453250305681208459296) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 113261375783046) (lf 3457381) (lf 113261375783046) (lf 113261375783046)) (node (lf 103915728511147) (lf 8265096202707324796972) (lf 103915728511147) (lf 103915728511147)) (node (lf 129207314784459) (lf 1103475376589717516) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962059) (lf 1071957873766629432) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3825393673) (lf 1008900880973791243) (lf 3825393673) (lf 3825393673)) (node (lf 1482805) (lf 9150620987438333214772) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 6124994649384040972300) (lf 1744981) (lf 1744981)) (lf 1859795)) (node (node (lf 4228128799) (lf 1117004866834595916) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629418) (lf 8265096210403906191418) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305051) (lf 8560009907512451268628) (lf 15101305051) (lf 15101305051)) (lf 3547567))) (node (node (node (lf 1237127) (lf 3162439) (lf 1237127) (lf 1237127)) (node (lf 15637880999) (lf 8412670146501176623132) (lf 15637880999) (lf 15637880999)) (node (lf 125908377182341) (lf 9150593979034708475980) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777095) (lf 8191120070829955956772) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879587985) (lf 3285391) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 9150638997438796218412) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849541) (lf 5682227753418909384712) (lf 121509793849541) (lf 121509793849541)) (lf 15906676941)) (node (node (lf 50031738724379) (lf 1116991672695062580) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857884217955877012) (lf 918844287360794678) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775720983) (lf 6051252709085342334988) (lf 52232775720983) (lf 52232775720983)) (lf 16712130791)) (node (node (lf 87046201075363972919820304) (lf 1008926169741606923) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 846779546229620890) (lf 126457259802688) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913153249393488019486) (lf 999880487445659668) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260687))) (node (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044936280432230536) (lf 9150638988642703196188) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 127007486189767) (lf 8634103163766457532500) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 7453313359374526644262) (lf 1908841) (lf 1908841))) (node (node (lf 3557007381) (lf 3506553) (lf 3557007381) (lf 3557007381)) (node (lf 16040452267) (lf 981883680853590068) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 6272586614173472079880) (lf 5302214727) (lf 5302214727)) (lf 1958119)) (node (node (lf 18143888236565) (lf 13422878784) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015777091751) (lf 8043744286519220420662) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553853078) (lf 6789167508031340363788) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136905708437736)) (node (node (lf 12013854883) (lf 1117019159478976523) (lf 12013854883) (lf 12013854883)) (node (lf 12819325111) (lf 1053958868151468096) (lf 12819325111) (lf 12819325111)) (node (lf 6510338129) (lf 6789194535126662774806) (lf 6510338129) (lf 6510338129)) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p38568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbe478872e91db23bc39748e791da1cba3ddc8e70e5d00563dd80148f6f1edc00a47b38f6600523d8c7b10029400e1dd81c505d20fda7f2c0591fc93dde3af8f768f071d843c14f25809e3c92323c7490c8d0d763a6835c86bf1d341af424d80c209323bfc7470efd154e3a585528913018c244412f80be04ba036c05d00d904b602f812c8257017c09546458e921912326c7490c9919263a486488c971d2432545598e9615622aac74b0aa915463a585508aaf1d2c2ab435b8e9a0d6a1b0c74d06c10d663a683588f0b1d1c3c2448b80c6122a246c0630919121e03184869e931d7c7a44f138e9a3c4a786c4271e193b460308ed09f030b7c0398f80a00318a40144fff81d204a27fec6d50f293fee15c8ff9906e208647288209fef18743664ff58da21c827e1c5710c1106c606b81e28253017c09441af83621e4c0d74fa98f221c827cdc7610efd205e7cd88168a3721fc28d448f80c6123a7c0cfa90519215637c87a490a322cc42a48139f86204a407c2ed038a0eec7c083fd101e23cc428487190ae21c23f6c9030fd93fce01284689fe303ac0144faf890215f23efcfaf051d08e602c823881631f7c0584fef862a02fa7f6c6a90e413fae42f87c29fd31fbc4304fe78bfe14727cccf9901613f961738f8090db24144364fe385e602fa3ecc05501621f6448187c300ca001c7c24fe1863602fa7edc0df03c9218e2ff85dc8fbb02c43ec87dd120623cc3e188631fb611c27efc06105ea02fa7eec0551fb700240324fd981be18427e7cfcf09993f5e016807e9fab13dc02a841d08e53f4e02a84729fa321fc28c4fcf804202fa3f1c7e301613f3605887d912061f0c0324eeb8c023baa7e5c7c711051ed602a87b49f931f640584f859f0a08e2474c90711d21cba7e3c40906213f16300851c9f333e6411e485391be214a7c7c01501623e3c3d8481b9166206a42ec8f310b921a642b88689f8722cc3fa4f6f9ede3eca3e6c7cd01611f6e3ed80b09f230eec0588f9102c53bae058851d1dd61f627e0c2f90e313efe3e387d085170eec1454fbd8a4e175c2cf4fbb80e60a2a423c907108d3dc61918f709f73222442b87d68fab206c45987d49f4f293c3d58a7e859b03641668fa68f7b1ef444948a1920e228247cc8fb11f11f863f080b0911b241c4464fb786460d127dac32307813ece19183429ef7035c7bd47b981aa1ee27d8c05f070204a27d7c0b11f1e205a7d6c8f3101d1f1e47987c69f57209c1884845921221127d4c8171f360c3278bc0431e2d1f3e48287ce9efb3df41864f8b8c6e1cbc7c588b89f4f012c04a4f9f920a205a7cccf99101d3e5e02c8f9e901702c403e87cd8fb2240c3e647b9808202523d7c80b10261ebc3dc87c310ce3e5a7d2c7dd01611ed605887d90fba1ebc3da87c310c63e5e7cb80649f4723cc4314fa1902622cc4334f9f83e608e27cec41d0ac611da7cdc90510513e6647987dc861f0c3c416c7b910593e5e00484729ef706847bd47f391be1fca7c6cf8d10153e56481880a8fdf24143f7485f9206217a7c9c0b11f231fbc7c7c9050fb53e260588f890fc13e3648187c29f1724244734f89846e3e1e3dc881291a3241c4684f85902602c43dc87e09f070bf41524f8183e608da7bfc0f102f53df6058882712061f627bdc04901293de637f87a090871d2c22685cd0aa11efe3df88429ed33da442247838e961e0a0ffc1ff04021d127bbc7470d2a1dfa3dec7bd11fd3dd604484f29ee7057c0c44f71868a3dbe47b8833920e20ca7b6c74d06560d6a7b5cf0f005120f6484883c9ed324244184f678a4a15127b2c12306e93d463a3875d1ea123ae475872e9ec71fec447c8fb111d227e44f89090ff13d863ae87a08f031d1c35387808fd31ef43f447c18f82227c2ce4f5f8b3e0f047aec8a7116e21327adc6a70e313d662a1859d1eaf222c7aac909113d3d263a38f489ea71d1c7a8c6a70efd3d3e3a386a50efd3d3639788a311f623aa7a5c88b112f242444b4f498d1e1dfa7a3c3db07ba0ce41514f459e821d127a1c7fb106b23ec41a4f41804600943164f3f8ba202240f081b49e7b081417f82a29e771d6c2c581230ac93ce617e82a09e6f0bec1514f358a46150a799c017004a118a798c3db07be07dc797c2fd05453cb60fb82c505413cae2b8856b01f53ca62e381e49e4f17240f24f2586a203b408a4eed89f23bb22bfc4270afd3c8e285842709993c8607481149e3f0c3478ec80b1206209a78dc3e507bd3c6603184890ed6121a78bc05d01b601b23f2c86511be1f9278ac4890cc3197433087449e270f8c19683589e2302ec0144f0f83f207ec3a24f0d80c6142c2434f0b8a1a1332784c0db03c53c1e38c872105f23c1628a80be9e0703bc29e4f018b9213ba77fc7390e7e15ea776c009000211c477685189dfb1d9c6474efb89ee146a77cc0db03c922ae48188aa9def03a408b4ef58b9213ca779cab107ca2ea23c3c7470f0d3bc63a3875d0f053bbe28b8eed90be3bae481887e8aff142c26245798afe1cec2bc4ee98e9a0894326421b845e086c0144ee78dc61cd4772c5d107da1e52771c5d10f293b8635e8edf85fe0a9276ec1fd054122ee48388ba9db717243ca4ed9894e168a76bc0f902e93b56297853100513b4e19283f3077d3b460fe82fb04993b3e2eb85270b393b365eb858917b5) (ReplayFast.packedGroup 6 0x44b62e5860aa257171c3ca51298b8e1542893c5330b6d047e07581728233047c00b8118a24b1cfc32251238a5a210a890c5e5098d447e2968550a23b1b443ca511b884e122288cc6a10efd445e31a9115917a234a889c3470e5618e27f0c6d90e4111ae7f084dc88c3118400d846aa2231dfc39c8646a21f20ec1a1510d8e82192a885c5c10a5a154a884c72b0c69441e44688bb0c6a1ca42a151058a5a155a881c69d0c8944063b78392a1ff14ac2aa50fd88a6156287dc52b0aa543e6195835ca1ef233c40e50f588b2192a879cf691f6d43c614c8f1aa1db187436350e98b8612fc2da50d18b8a3e627f0c8cf10e53e660b785b693ff188401449fd80e201d4860852513ef228c447854493df216c440499d821e155a4a0c6211f31243629685b4856f27f415b45a586263f8215bc9ff21a227bc2f685a5114a23544fb8821121a01bc039871d060e267487487a105ee02fc18d82b7128143a63ae90ec93ff27f43cf875d21d227fa4fec5a5114a23544fe50ef87ca1e524e5c7070e0a43ac30645a5a1a227bc2d289cb0c1143b63d589fea1d7078405f50e98f562672873c0df03c54396400818b13c7073c30649d782220d7a2d2c07100ea17542f385eb13c6275c29385a4a1c742e430650e1820a063286fc825057143761e58794939701c403a85bf0b8e278c86089caa1b71ccc36350d9908a1fe286bc2990d91435614c83d8a1a721e445250d18f5a2672867c323078943360fb82a2a19701d403990c891f323e446950c78f360f6a4fec07500e6431a4fbc07500e61b6436889f713fa432630b86b6a18f1b9435a86f913f943160e78610a18704442a950c18a4a168a85fc7670f4d42f602c88671f463e1c7d2800d047142ee03a8503116d42e606b80bea16f1e443c984e8a16b170c2dd50b387760ff2858c4c9099a108477a50af8f9e2182856c41d215711cc7f5cfeb00c942a601990a781960192852c6230d8d428e2e581b8a14336ac32b8da0a13f010404b509d81e204a22f7c5ef213714cc2da509981e205ca278c6e309e1425e2d78ed6a12b1d9c3d0509381ee0cb40b950918e8a3c3c014861f0461178e29985bf0bc616d2847c0eb032205ca800c77b0d093fde3698ff69f1305cc0bb80f90b693b26038805905da07147c44ec38c564002760cec309f614147604ec39d9213e4761508d804a03b4077848f0cd719943358744a11718b43a250898f221c62843c5cf0f2942163b4879ea10710ac2148744a10321a42384f9180e60ba47c8507f87d60d623efc07305d20eec3ef507d8b9213a27c6cf8d047141ee81a83bea0f317ac30450778a56154283ac8db11461672839c5ed20dd41c61b18128a0df1c143cf4e3586560d62719ce350cae38ca836c511091d41ae2488488a0d313ec45b506785ee1012832c7670bd61e8a831c6d50d994186385879ea0bf1874322505d8da21be4365500b85ce07cc03980592015416e02f80bea0b3185431c50578b2e05a282ac117023e03b41ac50538a56210a828c6050a2d413e20b8470a09b1bec05f504b9fa6119a824c239002611ca823c2e10ca61bba782c3051e09411619183bea087135c03e4da7828e369a820c5cd0aa540fe2919020a07b1c1c05f46438c861e5281dc02708c940e63a387949e3f0b843298f1f047140de2b181249fa322dc7e85035909e1cba819c0230461402e3f08f871036402a818c063017d40be1b18404a03f407c202502d883e123a805c237051e0d8c805502b8b9a1e52814cf0f0461409e3e38064a04b144c20f8488a047190413f50218f7620c280fc3050f3d40763b3879ea0371b5c1695019860a0b5628980be85a30b543c882d0a02f03bc4215015834e0252809c6db0f2940461368720a01f0c1405f500d913a23b2805c3b9080940263df872ea00f107c23350058dae0b5a7ebc1a703521e527e9c42508461d127e4c1c7116d3f1e27e85189f8b10141828fa18ece17ac3cf4f9d872e04aa7cdcf870f9201927ccc61f00513e160d081b0872f1dbc1c8438f871e1cf41cb4f299f4211ca793c0591f093c5602c8f989ddb018c78a490981a614623d7c05b0f5d203e02c880e851701cc1454907819a145a482c4fb1f89240e1718fc691f714242f048f38a023e72478c0d31dd923be2e88f2691d7173c79448e59d9a2f8a471c4f91fa523860378fd680cb0154032416380e2058a11bc059046d01fe037807e851b01cc146416580e205920b4c07102d111ce02d847280f701bc03d44ad80ea12b2238c05b08e111de02d847688eb016c23a423b80b208ea11ec0590479049602b8124895701d425544af80ea12ba258c075096101f6037807c810301bc040428f80e60a3a259c0750965059e038816691bf1d1c7cd48db91f623aa44dc8fb1135210647d8840917b23ec45e4875920e21d23d9c8f30f65232647988c8901323cc40448b792063f22435c90311b52166481886a909f2164427483b90b220ea412c8591049200642c88008fd721643f548a7916e229a44ec8b71139224e45b889290f722dc43d47ff916e1ffa46ac8e511a9231647288c490f3239443c48bf91ca22fa3ddc9090f75233e48488ce90af215c47148cd90ae233245ac8571169222642b8888916722cc47048cb9166232a458c8df1161201646f88048f6324143d8485b920a216a403c905100d)) (q (ReplayFast.packedGroup 6 0x5266ad91891c2104d60a48d1319f204d46774d018b8e154a0a6c1491a0233dc0a68ce89a0305240a1813d1a014ab606f860ea5570f7c15e8f30a5530ebc1d68af6a54f1dbc2b8839482c703e40b152a58c0a1472951c1ef05da08da84fc0d5213d3bde0218ef6a54314b42db529f8c4e00a294ec41909a212aa32fc65f0fa54a6e361917ea53343ac2f4812a9e6f07f479b529785da0d9478a52958ece15da949c03f0c6610fa842d08508094a460788fb0a21b0fa488644bd8daa18a425e86c6a51f172c1f6925aa51b03a41be8128a5174a2c5fc8585183d4a2e2c1858918014a2614c82d293df013404a485b89ae00e406484f9082e27bc82788611f46216c441843d0b22145a4f7c4d7007203242c3858b087a27bc28b52878b0e162c2c68c7aa50b011c24b806ca447195c91152838fa2202410852818b9a155a93fc5eb23fd49f62928542a4f7203411c52798b6205d2796c3c91e5949de03780751af949d629e87449ab706140bf8d5aa4e71cfc2a952718b8613ba92bd257132903160c280c48f6301cc0f987b0818b031403e526f8e7e155a936c2b300fd49ae1b18f14a4d307bc11b526785123b4a932c3e702e9498e44a883b069149860f98f26a4bf08341a4925da37e18ea7cbc2e71f2d20a638490a4900f201c414525b8dba1e5292cc75d0efd48ce3b49232a4af1eac4f947bd8f7a1df292ac73f0e7215f2771c74d1dc519ee33d87390ced494e2e690faa38b1d248e24db3827236ca928c4bf0d8d493e371809309e549360f7922ca49702ec010923ca49310742554cfd84e21c72675c7a90f5a269266fccdf19da336c0c08cea99bf337c670818319f9337e0c2817f19bd491e106863aa47b1b6c36884c6a3b30ecc91e45478eb6148c8ec8546a157004c00390aaa48b185431a52438f86217c23850afa15e01f2920c6e10f2948fe81083429bef443c8984d099bee342409c8e3a9b6333cc0a18d00829305240a78139028a36c20a4c1491b7604fc6d74149826605246f2523d8ec61e1291dc833068948e61f187949dc70fac77152378b8a1e5291ad19f1f6d48ce030805f07fe0ccc1cc510d8dc208ac8868358a463186c33c522f820644ba916c2e11e4d1ebe3d78238a4571cfc3a18206a4530aa41518333244f0f941ed522583de488e1778238a443145c813d0271105487e02080d500d91fd600d8021004e3b542aa47d59e2212223e9c513091116be21084c485171da43d041638b5e05ea008c3bb055e0a2c0b1800500221f52145c7f50fe6206c3e9828b000e01ea90ec4070621486e1f38ee2a43316640b443fd839a0bc41fe47d585be1f5290bc05703961f8290ac535242710bc3a25211a41a1d12851c3ed036a428c907c0eb02f5483628786bf085e131a896d0eb2259482e46a86b0a41323544525207a1623c02902c8cf10612c8e25286b08c6320c441d87bb120218c43be4a23944603fc0818a5e9447288c0808b2298c3185c30c8c60a407167c900c89f0315478e03c91e2a3ff1bfc8fec7650f3d47ee29591f98ede1d128fbc52f08c947d63b183b30f0147ce30b8634a3e31dbc2bd47258e4a1c9c8d1468b8c361a2a8f7c87b118147b63b78576a21320d445e91090689445e30b91170d6147ae30b91e99172233c35851e787da1b8c04982d6a3cb111422b8028a3c7063c7b185489fe7005c7f951e1809a02728efc61723bb18dc887d10f1185476e21985549caf3e34032436786ce395a8ecc88b112e15928ebc10123591a2e34586449ef31d947bc51d587e21e828e9c0fd0a89474642483c0a39f10747c751cd8872472e47691c99126150a8e3c89311d9471636c8794a387174427751c18c6e46fe45f8836a37b0c8407f8344a3770c841a24faf8ed63eba8dcc5c721f546de28190bb8de622cc3f04faba1763eaa8dac6170c6d46ce25386b0a363185c14486b2a35f129c2ce4f658eb63d928d6c5230b0e15128d5c75b0246161c08085651e973d2c2a251a98c2e0a248d3c4a70d6d469629285910206468e2a291a1868a467e41d8894a33b149c76c519b8baa1e8a8ccc5d50b3d465e14483c50d66465646a884aa32722fc31a51918512057c714518f91aa1aca856c4ff21594636423883e8c1717ac305518b8df21c728c4c1831ad5461e3b08780a30b013404c5183840608143a251818e8a08141ef506b883e41aa8bfc4c7099a45f62e19126a2f70bb40e68fa4a2f317ec2ef517787aa05ca8bac0df017d45ce17982bd22e307dc150516f808a01b28b6c1eb1f42078c0f5916b8b961e7430451698a663e62861c52b2185459e30b8638a2cb134c2688d28a2c72ffc3d58c86a2c3223c469515f9a62050468b515d8d9e1b54262515b8a261e7a7f5c0d71a5d0de627c8feb08e90dc61b8872706f145662cc84aa8fab0abc3ea4fbb809e046a3eac07b0faa3eea8abc4a71ab14556337824ca2a7070c07281629f973f2c28c51518af615f40318511017d453e36c8644a29b1abc378514b85fa02fa8a4c6d50d91451e07b817aa28b014c01451438c4a1db43a2514181160b5a40bc2df0616205c7dd513f85be07c4156828ca27b141c3288472a27703c4096448d8a22123288dc50b223544e619583eb06b544de1ea82fd080944d61ea8f38859f0b3c06c8098a267171c30851318c2a18da897c5230b0615127c5c6151f15) (q (ReplayFast.packedGroup 6 0x363c6c183411ade371467180650f86217c7ca913d2446363412a8d78868301bc0398d8f1b0e01c46a98d8b1c36338c6c08d7f068234840c88d610c1a180449f820d13d9386e04f800f000601bc0398065126a1f0c354885f227a363270ac08300e601bc3c78951126e133c16786dd135e288c92586d9098e009c00d80bf046235bc18a89350d521c1c38f4a2380e201bc79b89d9017a143c28582a3054a009c10284cb02de16dc6a88d5d1aae1cec96049d98992131c013842d1f320a9a4d7c9d912a2020c167806f00e6362c49b84cf135e006c263850f0a16360c5118ce3008a010c6b78d21068236046bf49af810601bc0398951059e1b740388d531b1624dc26789af0a1e142c6c18a2319c637146b78d811afe0d046908e1381d604526e2c26d04ca1c7a6c0c26f04ea1c7a511c09f0006371403249af80de01cc0388d530db225443c784c9098e16cc0138025084208c46c08d6f126a1aa46c681150c6634842ab8a22926b26bc10689349b8b003c053806f00e61f0c42f84710aba36226e0c01900360a8c05e84c693b3254416786dd13b224dc26782a3054a009c26584c71b3f143c686c78f0f3e1e9439d8d0787aa16da4ecc2fd125b0bfc3d246778cae1eba041c951059e24b44ec878f01ae183406a80d9016a208c36e8937099e01d403780730db2341c04186771d423a7471f8601127e26ec4f646778db202d4411878f1e6e0a8c152802703ee279c4f085ff80ea01bc49b887309b6207436c80730cee17fc49f92b913d92786038807500e63d5446790cb0d6e278439485a29a0f027c001807500e6027400c82a31d42343474e8e3f204e24124ecc8230dba24dc3c8878f0db2133c04c80490082026c038807500e627647128d0d1b8a064c0a28e3e93b3133c04c80191e6e0a8c15380bd05fa0bfc17984cf01360264020804b0092341c00d918500ea01bc039871f13b2155c3498743056e0f6c30c81931c3a1adc30688d710f6229c26d85ff21bd341e03880751c2a341c6e08193028a38e24ecc07500de01cc34986a9056e122430c89d908d61ada4f3c16f0b7124b64a882cf126e133c3c789e7016e035426484c7004e006c210842d084e16dc36e848d013a06642ab8951126e133c04e86d9046224b24f3c937099e1e3c36e91850136026400c801b0082012c4f384cb098e02f428582a3125927e63c8878f13e305bc4e3c5b70e860f7a496c9370f1e01c403986d9125a27647098e5f1cb6064c3068e370c0227b421c89c693b3250c4d7820d257d250e354849c925b01c403a806f00e61374710887310fa05bc42288251b2224b2411c9370f1e01d4037807312861b644fc820d057220744118f5510f613742198439139e1c5c4f885510a5614b44ec4d9180e201cc86749e78036012488284ca8e2f1e3c304448d816a02dc1518027098d0b3e4a889370f1e01c403a806f00e6175416789430db227e410682b9103a208c7aa887b0b4213744f384330872447c4e742cf92a20b3c24686dd00ea01cc0378d850e2e035c06a8e3f1a1a054474f471780e601d40378d8500e2389449b84cf013602640c98199008238fc6e281451a19123616789510baa1b7479b848d016a0a8c1528019004e07dc18e8677816e1b64038807500de19dc93b8d591ae60f542b780db04f61a4c3548711056e12248504677816e1b6449b84cf00e201d406a809d1c3a386c13d86930d521c4415b84891c6512364a886dd1e6e0b3c36c800d014a01d403792bd24ee19dc6c892c303ee123411882a31b52011402982ff19ca367c6d590a90ca63e3233bc06f00ea3cdc93b87170e260bcc6d48dab0546194c00f8205056e3f8c2888676a58749dc246827b00ba1c7c95dc5151b3b0bfc05f456f80ea01bc6ce8d911ad2102495d8930891b01bc03a86930d521c4415b90a100c61234288856f22961e8295ecf370db2175449b84cf0f22026c04c80190082012c15382a305fa0bfc1798e1d07b61cf43d04e1d82de01c403a807304f61a4c35382b70c321adc46c88d7104a229c95e85a10f5627aa167c951126e1b742678791013e000c052807100de01cc28684c70992009c00d842f084e16c49618d5301320b3c06b80d51c3a383c67f80650f9220b42098310a58701c40378f37054e0a8c05a82fd05fe02641ed8d5d1aae354439e92c18cae19f415b49438dba250a95fc43912714af6037807312624ae44cd52bb841a266a4ecc07513b23b3c4f349798e7a0f62496c06f00e625e449692b9841a0ae24f8c9370f1e01d4037807313e21b5c369893f13da083415c881d10463d5443d84dd086610e44e3855121bf01c403a85210a5a168c4ef49b982de4a8249bc6d9126e1b6c4dc49378db624da4ddd0cb041a437c46c49378dba01bc03989370da208344dd82b921ee432a95bc333072147b608191ac92bb1a5c3c3495ba3da3ffa4a8c6d112ba1b644ad90cb11ae21ec03a806f0db6254426e86dd125201cc46c8825256e18cc15c52b78db2256c368895d2196234c45e86170db6254431a88d7114e1e3c0388075086610e44aa85510a4214b42d18956a56b0fc414552b387b60f841f28f3ca02b035c80a52b18c3a1b4c323515da2ba1b22855c32d07c60f6a3d7d0ab0f5d4abe3b385330be215da8c4c5f1224d3d2e2918d5b0b0a3d2a708c43922cd356e2c285230acd) (ReplayFast.packedGroup 6 0x173422d899c9d4305c414a85cd1d4200a4045845b09e502e605c90cf25954ba67ae83c4a19f4ba41f290cf25da1cc476d92f1a2aa4862974c3e505224bc497452f58b921822979c7611ea54bc61f28283094a433c8ff92ed0e621d3c3b387691db64bc43d487ab16aa301460e8c1b0642148c30c907aa5e34bac95f87ad192e329c5c785250c320c8483d52bf982e30a460f8c0d16ba149495f52ef86423d32976c291017641bc3d184cd07a210b421784210e8a02fc3c5808b09e54bae61587ad19514ba605d90cf25ca172430682c9217242c2972d2e525cf1ea43d58b00a5cb2cdc3d68b08a5c72d043d58b06a5c3009400d811aa5bf235486452dda33e150a96dc3ab07422d5a96cc0fd068902ee01080baa5af14d401440bb8176133296ac42f09994b461ff92d0a5a7169438e52d18ed21e9a967c549259b224c46052cba58e1e9417e9084a58f143c17f92c6a5931d9433e50df85e6437a963c2a9004e1332962c73f0e7215da961c393258303c40ba52bf9d9e0c8430c8f4ca57b23dc419888d068a1cb42a252b3a2c2151294ed21509994a6e110864ca19f1d1c3ae879f0a1e1334216842f219d16262c48c36a5133c0c3a2526d80520cec897c5370e89449e3ae906e9eaf14948608f570a850b26164906ea19f1d743a283d10f453cb60698fd09dcf239409a4c778d4e1c8244fc83511451ad644f90e085931cc43ca42c58a1e1c7205cc2c50172170c16440b9897612dc35a809307da05b463b82a901720bcc7964e9fa19e3da47d94c77803e07dc2d282da8d6b170c0b782c99dce16da162ce9f058a170c2db873b24da170c25282830f461e7c1f886e50c120b2435a9126977f1eb463b46b58d6a23644279045177e1eb45cd512795f61eb459042c998f21eb45ff42c59d3e0b24162507b91b6234c35b458383ee192a164d26d059212942e191270b6e1cd439d82830f2a1e8c3cf82bf07e21b9430486b511a62364447884f208a160c83d87ab0f5a2f2c59a8bb0a0f72e8451b8105225d160e5ce87ad17850b2625285c3224e16dc29087350e761e543cf82bf05921b9430482830d6a160c3d587ad166e2c4459ac6a513c1160e469888f16022bf42c18543086613ca162ce9f24da170c2db912705891a5633e86750d2a121a05cc2a9017200a2162cb350e7e1cec39a85210b8618241624bc987361e02162c5c305061e543d1879f058a0fc437f8bc90c96191c227869b17c232963d687ab19512f2694487ad191a2f24652907b19414a265d38c0b1846309c83dc3230eae185483d5277889e192a59ac5c30c122c1c3d68b34a4db170c927c5b70e6a43ba910c39d237548761d091baa1471a74227849c9e7b236c4694e9f896e3cf48518e9f096e1e9417f82a9003e02fa90ccc7b0f562fe28fdc7ab183946ae42783c4a2f70e845ad5179a4c6152a8b4c1d9031145563d687a9180143b634f864ca1bf0bfc38d50b383fa0bec15450a3816a0aa40118172a11b1d743d1504381d604727ccc58f0b0631127c8c69f0c8d3e362338f4b8d52278279ec5c307ca0f5472f4f2d843e0b6a76ec31705b53a8614880be9d3f0bf48bb801d017d3a763a487949cbf1e5439887a29cb703349104e398b96428a008c2e3002138de0e28f908fbf07143ef4e338ea63d2a710c50f25353876171921c9c37034c1884e1580b245ea6e2c4fb22f10de606683789b830ba48594da58a2642326c7c4fd1211362e3a092b29ab71d4c6ad4d878dae4a226c1c0df03d535e601b926c8f6301643d84d6f838e4862671c74b23f5288e064904293db0bdc8ba49e78a4646aa4f0c6db0e41241606889049207033c48148fb839a23ea479c05b11e526e62e289e6935f17044dc493589ee4a72062c035018924b62e8924e91c30c0c8aa48238b8a45a2388c0c311c117fe32b82b68adf1b4c876442985fa3cb21a0c6c11e790b3e17d8edc814f1b7436886db014e0b3c05b809b013227e400d84ca859f1b7436886db014e132426389f900360272053c48d1b820262041c6d10105027e39d87a08107020c038806f00ea0d046ac80731b0a0b3c36e8f3724ee027c05e82a507aa1e9403a806f0e221c042898da9056e19546d0409f859e020c1a0842912a2208c04f80a700de01cc03a8d850dba3cdc36c80711ab21e3c05980b505460a9400c81f707aa279c6b989e1063a15bc87585fe88531b74038806f00ea35640398d85004e0a8c89a892c813f020c1a082cf013e01bc041807300ea0d046c286dd00e23564167878f016a0a8c152802307aa05d42da873b0f45027e03a806f1b4a01c46ac878f013e36840538025085216d40ba40a780de01d46d2809f014e3682471c2a305fe0bcc38f40a780c601bc03980751b0a26bc0518fe30e3d028e34986a90911027e037807300ea361436e8f3724ee1b644a8809f001e029c05180a508da24d46b981f7054608c417f80452142339485e88e2926b11b493b86d90dba01d4037893519ca01744d790a1056e1a4c33d49af80de01d40398d9d1b0924d604f80a7014a01d403787af126a19543548da8926f1324263852d0842155a1a0c9510dba020c49b84cf00de01cc36c8341016e123426380270036108421382311ade24d449fc06b12850d0636c8951059e1b740418937099e1e3c04f800f001a000c0378073135e288c70a850f0a16)))) (q (q (ReplayFast.packedGroup 6 0x27c416489d890ef47fc11684a5150a2a4443b8bf1155e308c6138439041a01e430a8ad389ba47bc31c4877894a4c0c54a81050f5a4d4c5b8843915a601e499e84dd0b7e21dc5c6883524412b4e56f931b15a52dc698191ff16e231946348c5d064248843ac8615211a16fc41d872f207231862908c60a6a732b498d8ca0952b1dc454a87ab23f62fc455785bf167310e403c933c952b1eac6114a91845a2a1408293031332129459c8a951522482c21c934f106e22442a4872d0a464abc1a3820d1549482e30b8bf3169a2a843ae8321041a1e7c1a386e51573482c41b4a91a60626642528ab908724d3c41b88910a921cb429192af068a0d1c1ce820d15214d3e30b88bf11aa4d3a55cc7ad0c2e4c0c8ff84a51572083499d8747262e1d74263879f085a10bc37287450d620c7c4699351906a0d1a99dcb732622319c190839d0eb20d0c41b883111aa1eec35885230dca3e8462c4ab995762ae498dd317211a16fc2639039085a31861e585b6952b12941169303150a2ce48ff8a95184a30843ae86190f3e1b9435888d3106a4cea54ac4a523fe4c0c1168a85020a2ce459e8a9500f205f456b931b262e42342638401004e0084012801b017e08c404e811d1a3a34841568b17863a348a56bc105267232ac5c893210c321d6419091bb0b7e2c5a54acad915ae2a543ae861926992cf66308c63167a1d749a6d34d106d4cee082933b184a2d5c5ee91bb0d4a0e6c3c3533ba4422da65c88b6916df1d747a74a95952a48845554b3d96de48845f64b39820a47fc3d5931f0b7e2c6430b8b3308724cf403c8aad15161a0490e91bf23e52cce5f78b4d15421a0490e820d23812c660828b5715562fb461083210eaa487403c8619162f20c441c87bb0ffe4cea542d1ff094a2a14543cb19150e2ce459e843900f2185426e8877117a18d433f868124b22d02542d1ff094a4d245998617162e10e4542807909ba21dc43988bd119e4d3e8f992eba5d61ac2542ca8915024c5c84687ad098e4d3c5424b1796362be498b908d0f5a131c58b934f885a16fc2db83cb20712cce5818b3b0f5a1d1c98b875d211a2ccc26385bf085a10bc81c83c70e894d3646a934b8f3e1b9435853498f562be45818a81160a01e421c868109ba47bc8f953478dca1c729a2c04b01394d0e106832126830e848878e10a67f0c841d0834293e317141f389f0a42710b4909533d820a137443b887d111e20042a4933ba1c214840ae85b6a6732e441ce8c24a66f438c26393358a1e4cce34f8718a66301e426e532f8b6e4cb639a8794964316fc590532b860e1c82994c20d06420d1a235ca89167611ac58d53278eda4ada235c079087211ac864531ba62e131c01382a305e60bfc38e53178a1e3d6a871c42f084231de34f86449233192c323869d08c516ce0258096845b16cc1169127098e00842d28c76845b0f942d98919045a4c6c98b915521c6486298bc3e50b662464116931b262e438c8fd531787ca246498d84a52606438c9729317264b4c6498ec7a90f56292298bd1ff020a4c7c988932116ba0c8498e931718494c7698e8e11264746fc1a35321820a1eb46538b8f0c321d64190839d237620dc41888d50f761ac429186e51dfa1e7a98fc1050f521eac5aa8c1b06421d5490e8619106e20c446a87bb0d62148c372901d18094c1e46088c31076224c9838346a63b082418c82d2a2f70eac8bd50e38b7e0b2426380210b4a438c16b531b816a02f418984c705ae006c04b53178632088416953078e5a1522975c6e51a0f19fc38c45ab9126152a116c5b307ca08b42d58d0725e108b62d983e50b5608b2884c42f0c5908b68848749260e47ec8848749260e16cc14a822d1232129414192e526063b449759319020a4c6c3d68ca7171e1864190839d262e1ada98dcc2916ba186419086b711a620d48dd83470736082418c869f04f14bae3d487ab183629245aa8619020a487490286b6a2130a0c2d98919094a47fc9818d07221247ee97587a923f54426972910926224c54082931994e61eb45285315a62a307c5c78ca306420e748649317a40a0d1298ac7ad184a432421c88d311ae223c43d854b2627180c26c531197e6397e3d68c5e9a0f0f942df93071cbe1cd468351098f561ea49728c1914922d5460d8beb219210e408283a10d024424469530f8ca60dca986c2812617427c16d422d845a4c2401282bd058a131a116c61b0d12191c322822d08423c4426353098c361a2432353078b7e43ba908c53b02e216da2d5c7470eba423481c879f07a216ac908530387fe4c063b487a2a49f0c64390514188723cd24d2c76b0ce52666213850b098d24662e2816f249d16ce1f285c3017227c4271c0b90b6602ec27183e526024be2271c3e507b21cdc87784e3260516ce05c85c321de1d241f2873707b21cc44e385b302ba40e425b840107fe450402f806319d64c0c2c08077260a24643d5860913e524664cc89a51232267c4b189871316185c87083210eaa148c3ff88eca60b25243d5895ea603143c182914092f325e43d142198b4a4c0410c82d2a6070c6416b53018b4a00a404882d6a28316948a080bea5ff438486c8d908d6b1ad4860495b92b615e297ec7670e894bee3b5867ca5f30c6438e52f783ae292a7f8c5510aa610847f852ed82ea02dc965c0250999433e2108550933b) (q (ReplayFast.packedGroup 6 0x21f63d58a330a664a52235d1ff0db61b6436e87910f1e26ac9a492e516362cec235807908720a0c26e89c710fa0574872448d8db6492c36e87910f4a25e42878707091a02fa4d5d3491511254e3ae908d224e1e7c263920d085a16dc1e9874492230a0c864469ba342152a2d5c105260e459a1e3c5ab118108b611683c7097612dc2e1921123d21b94383891112a6295c62a89ab139a2ffc05f87ab190e1a6c39080df0c1a27fe3d68c7893572f548ff930316c226ac05f89ff14f61a6c39080df0c1a2efa53dc7ab190927fe4d584a50c321ac4469883514b6082434f89fe94af0f1c2e18953122247a4372822d094a295c5fd8bff14ee2a8a52bc3c70b86254c48891e90e0e4c0c8ff84b7045a295c56289cd18fe320c5bd80bf041a185452d8837117e18dc33f8b3494af170c8f486e5260647fc2528a57211a40e41e585b70a4229ec1908a9714ee31f430c8a8e952f2b045618617151f1d6464f4a7b894a2a3c53b8b7894af129452b8a770f56320253bc617041a1ac488a8a8494af1eac56349598f562df24a9c911078e170c8f48707096e2bec4a987ab25d62c9a488c3c70b864844116891118aa25645188a2197c228563d58c5292b3170c3a4879512b247a43728a91260647fc2528a21142a29dc5228a4d14ae28a253bc7490f2a25648f486e5260647fc0828a3114c22f7c53ac321020a18643ac86b111a620d446d921d0a463032530cb5d16b22d4430c85230b0a4cba519c10515622ab45458aa5243a1d5430c8321207d28562e187490f2a25648f486e515224c0c8ff84a5146628543d58a7d146a29b452bc6190eb20c842918c9e9467170c98191ff094a28c43d58609264128c634d92589443170c3a48795221e285634d908d0f0e0f2c2db873f0c8e2846131872092b31d9c8c483cb0f4524461e385c315224c0c8ff822d12b224445128a1514ee293c53d8a33041a185452d8837117e208431b86390d0210cc52b8b7714fd24462e191e90dca2a4425b84a51222288430b86b111a622f4508932b141128463d6932b0c122842510d1e90dca2a4498191ff14ea28c452586190eb20c843d586b114f2234c846903918c2236a488c91114321eac3d68a2714424234353860d13da1c824acc3c70b864c0c8ff822d094a25640828a6115b62a5c5578c2716b6083430a875906420d1c41b8831117e1eec89885230cfe1a0460588df18552a5e082930323fe170c3d68ca10eba423481c83cb0b6e148454b820d171a488441b88bf24b23d3c33f9131189d2e363048b8c994318248fd4adb98461eb43048ca0952f2b6c54b86150eb22da619090212441298608285c323d21b9498191ff26361d748469039079616dc2908b691e7a185c35888d3106a29841068f4f153d3cf66108b570c321d641908c9f9e7a1ac25b4c75d0ee2041498187ad16d2185c35888d3106a2984910820d1e9e2a325b4c10523fe2da4910883711aa1ac430c8609193d4cbe95986b0a6530c843ac87baa63704148ff931b265e185c35888d3106a22f499c8ab126522d7299cc105243a4cac545532f984a30845ab861915732ae490e531b820a47fc3d5931b0c2e1ac44698835117a488454c932b841a2a1298dccab26722e4430c8ab9237547a63d2879f0e761cc486e85b692b3170c25b91e9211a1004304895912924bae05f91ef8d4e2cd618e872092b31eb44ac80bf16220c7459a51e98b86443e30492e493ff1934323845d13fd428e1908342a12346fc1a44fc19f821c827f7c69f0e4131562e1844f0d3a3154322864d07ce05bc63ac7411e6131963b6839498bb1a6c8ec4c55889e1a7427986450f721d0485180630e92113c34e84f30c8a193439f8739009642425bbcb3509e60c1c03b82ba96432e3c5078ad4957f0c7405f4a9187ce05bc9974a858c2e459c31b84330cfe13cc38c872100ee1b9418386b121ee0aea531c089023606da530cbc90691297e8d091ec8eef1ddc31b468f8d1e1e12517c123112a1fac0ab4a2d863a3fba509c2b1219121de3488718878f08b425291ff26062a1499b8877078e28345318a61145e290c52f8a1d041a186452d8837117e235431b86b10d021b945328a078eba1e7a1e3c22d266e21dc98191ff140e0f1c5628c5519062dec63f8bff041a01e430a8a5b106e22fc4108637057619fc99543c7a60612941e38bfb15462d3c1068321145a20dc1a1839b07423bc460043c7a60612943d583c70f5a284c1068a2d106e296c5be931b16ed296e190839d068528b630b88bf11aa4bac31b4a13958e4c6c55f4a0f86420e741068342878f32043a393170eba4234263842d085e1d141e390390b7e1eb463a4a07a66e21dc57d87ab164e1d1c98b875d211a131c216842f0e8a0f1c3d68b21207121de1168a85260647fc43b8a91140e296c50a8a7b146629dc5278439041a1854190839d1417443c31c4a07950a4c0c2528c5d140e292c5288a091482185c3ae820d0f3e384437291e8940f12949818a8523fe31744cc87ad145a185c5058439269e281c1068e111172233c35886e50f3e1d3c3ae8767146a29b4190852311cd281e5098a070eb20c8447392af0a46283a516ca8514f24c6c5384a0b8c2e282c5168a5d041a0c841ce875d269a0d0a62ec7ab149628245b8ca41268628a2548ca8514321eac3d68a2726362882542c5c507ce) (ReplayFast.packedGroup 6 0x10446cfc7ad14e534362e086d908b214b42ab80fd167a16dc3a58c290c3247a464f93030dca1ce45ae86b121ea0c84469820926a110462e086d908b214b42ab8c8301fa16dc0ae84a50f5a2cf436c8ca11a1a234c46c883510020d2420881889a1b329c30c8ab995721ac2650c6d9041243b255cc6e523d1276631082170c8d138e4ac86d9014e170429684a513b212ec25b84590aae03f459e87ab1942138c64187a92606306c8f48b550c321b9455c44e38db2138a650c4590a5a17042ab85b70db248444a4821919064b9210cc6d907ca3a8410c4c9fa1ba1e8a641c60d1ef63bd259ec6d90c361a2432249d994c2256605389590b8227648878b3d190617046508c9f156132862e086090f5a2b5464fc6db094a47a43728a769907029c4d785c113b2182498c80a70a5a170459e861712b2276488784a5193e2fcc6418ab0993f029c29685c10c122cf430b895913b2443c25287ad15aa317c641c20d00f22b4c63fc4330aa12cf605385c113b2182453a4b338ed61d1258cd09122cd2a563048ada93b3029c2e0860912b22a543d58adb0f5247fc9818aa9183627645aa4a95814e17048874a8580f213740c689ff886603f42ab49598dba138e05385c10e9643ba116c0fd221505362e0852d0173014c0278556814f256436d814d0172029c54287472436138c5ff822d13fd2a160a680b922c525660a680b9014e13244ac9127190d256605c814d01771eac5ff40b9950a256405c80a70db64c5c05d8a950e0e2c6254ac6db262e2cca542c9590db602e43a38a9521dd256605384c9224e02e22c1c583054502e60a680a7167a25646008a33029a4c0c5a7832123fe2ff430c83a1014e2fec3408a8501722892542c75517ee1294264850f20de1e943b383f117ea149c476872f0f76229c3df88f50b3a0dd42af877c92b3029c5198b3d2606053405384a518fe1b6c05c89590f561eb46408ac718f608342e489f993f22a1263fd303094a1324837873d0e9e1d9c3d58c7319022df4638861706420e7429388ed0e5e236c453883b11a6168c1a190c902ba08341418f1b158d31f63d68c7a98f30ccc1f04c6186320b6a59ec9ab029b029c05d814d211a449c2008b190991053659e92f502992cf605384c9099602f48378027004a1cf459e82a318c205325b8c321247d05368fd814d25ea2dc25bbd1f3239223025b8c0a7029a132426580bd004e00945b882a316ed31863048c558f26172c0ba83de986710e42d54bbf8a4a2e362918c8896ef1c5c837873d16ee05d41ef8b798f2618225bbc3e70b960b225b8c0a7167b132450ec6dd14390536053814d14671b645194a618db24cda0a6c0a701760534530908d224e100458ccb19017d2ce61cd867f0f0d2c6636d91ee94c3029c7918a610ece41bc266842d0aed29d665187ad1849298697280a7029a02e498191ff0176129459e84cd16661084372870716722c6430b86b111ae229c5b88a6114da29cc7678a6e94c304149908a6114ea30a25b8d31f26392c6656d8b1919561d645c84b3d8db64c0c8ff84a5016e143c83782c50e321cc490d86a904e209cc0f4812f02323b9c3d587ad264229ca59cc6db164a02fa599c4cd0842009c36d80bb0f4a1e7c200873d0e620a8c05f921b25da1c741ef80d90f2613ca592c5d11ee902e636d80a701760f9454a80b9059216920a6d30323fe029c25284c9099602f48379127004e1cf43a7876725ca05343c886dd05460f7c0ae8b190c2e2c9459992bf0f5a325c5c7852525de4302599c7a90f5616146024b25964a4afc98887ad08723d5c64b4b258f521eac6078ad717d52c6656d8ca30f5a4afa56dc7a90f56306256bc4391ead053605384c90a1e132c012801b058a2b5c38c4135829a04d256bd30320de1d9c09680b704e209cc08d8ad703d6053256bc1eb0269284e43c88d51c22284c26e4ac38d2619ca560c43918652a5e08185448b0718842c14a958ba2138a547c05308cd2a1e0ae828307bd29ee21c910694af091c99340b989c602e48f3422da62e08b42644a33a1c64cd4266422d8b9208b43064a1d86320b12116c5c9262e40e4266822d216111ae2878718845b006c80a40a7894a08b43c4878f0dba1b6436d80a723fe4c0c4a9848d146611ac50e8a2514c928ce5928a25190d11ae8ff89ab144a32145be8c57158e32046008619041a01e452d8837117e11ac33f9130944b1eac5518bfb17fa2d3c4ecc20d0d020c841d08df693572c9c3d58afa88d7208446a82bb0d620c1c372871e814f08b436d86d90dba1e3c3c484a523fe254c24680a708d63e9c54a8c69195a2ce456f446b950e2892053c22d0dba1b6c246878f0f12254c98186d908d626ac05389d914f2297451a8a51041a38444fcd1bf14b527663d58b71149512363c789f91b3e2762053d3030db61b64053924b0dba1e443c784a514662aec50b89f902de06dc246828301fa4c52519c6dd0f561ea4504848d155126ae3c787890db6254c92592e5091a21f651387ab143112363c789f913963432235c22d0f1e12341f887890db6254c98191ff13321b6436e84a508d6041443e89ab1466185c1068b392676482a519c105167a309403c8ad6935704143d58b190c2e2ce4599487d820a21f456c8abb15322b74558861708720c849108759073a20dc41888bf11aa20f48f9930f0d61))) (q (ReplayFast.packedGroup 6 0x161c62053558b8a05bc24685b88b071b642c1869d26a94d9e07a812ca6c71d943d0535d8a6a4bf29a5c50d09914cf629a8744a6273d542cf422f821a08bc1af50e3a6c201340db4f3b8a4e175c79d4a5f8206297a530c3e706660ffc8b18f7526063d8453083410ada4bf2222c4450b8a32861f391c498eb1434263458387be0f6c17e8582888b111497249f38baa4d2a4cac6e50f3d1dce36c9102888b111468687a908af1eac6074445a19e4d94222935d0ee61eb498d83e722aa4c448fd8ceb16ba149434e8457094e0c840ae8ed9114a21e44ca843326263d5a4cac6d9167a4dd43ac8c288ee74d745c7832113e64c6c1f391c90db21a7422b815d02d64d8c45188350686082465086470c42479222bc69d0db24d5463a833906764792222d0e30ef21dcc9b287a923f64d7486793770a4a1eac1f38b55132a2aa45f586d90d3a0c8425393750866115c222936725da085c3098646a1c74d948fd935d219e4ddc29287ab0f520f9c5aa90e317d61b6434e83210eaa129c9ba843326794de63828718a6ef1eac3d4931b17f14dd663a864502ba184c9b9cf4d1db14dc630d8648a6df466c2cf53698eda4da29b6c6d926114dae36c864ca6d3120433c5365a6ca1eb43d48be2a6cb4d9462553678f76236c418887311a60d0c26e82b10d6d4d963d58bdaa67b0f9c93e8f5711222254449815d10f220ec47f933d09ba0d141a1877d00ee03f4104867f036e1e3c32347b78fe61eda9b1cc5f2676325c76c8ca8a6c306cc0db80d701314d7e2928ed88b07160c1518019004e118a9aec3e70e924d6e8b18f7526b31da41ff833326060a2c38283410bee15b43a25357808e09ea9aad33d1e62191a9a9c69f26a3089c32648238be2208a9a7c3ab169d4d3658083a515d54d262279102a6871644625437386421d541b9533d8e82188446c533b992e149463d53398a9231ea99bd2a916264cbe1d48be295cb2c9c57d83a515c93e6687191c88b134cbc7cc858918794cd600f8207053602fa997cc3b1896161462051e9875a0ea48f440a7814e13a2995c16b1e614c9e26493218a1a143c503531f844a0d7a98dc3e70b9e4712595c5950b1a2caa98cc3e723b94c5e90883daa62b162c566530f8a2a17da977c52b25f94bb61f3921100524bae0b588d8a57f0f9c81f816b257d4b662c68c40a57f0f9c0959162a49702dc2fb521186720cec014520b8eaa1d4c5a851ef9e46254a8f4c39f16b947760d981b701ae07aa8e4cb8f073a307a8d0c2ff0f412e063a987551701458e19983ff0ed225641cc51278bee447e28a87a0a22b02f42fb510f87b20d043a24c778db231da883c4590842131a876c5210e5a4b642ab50e582ba3b6263ac64518ea1932871c3a107562d5286ec6790cea144c24350cf8e921b7c90d509182ba168a530c76306660f9c1ec83db1e6e05ac530503f86660ffc1ed4fa785063dd619983ff07b13d6e3dc849c9e7b228c44d8f3a9e5f10842654f1b9136228a779c19102e90f2e0538a850795254e094858087970f2c4a982190992449c8fd4953879608640538f1b23f50f2e05385c10c12029c2e0874b1de6254c77980a70b8214b42db86db20720f2c8464ef3843247ea773c6dd21dd086610c80a71dce3c6c264850f1de61e3c7ad4ef39dce029c10c8f1b1de6132a78dc6db0b9a4c5c2668ef3885a433a773c219014e1d2c29685c10b6e1d744a986db193d399e0918d3a952b170488f4a6182560e624fcc20d16310b2622c85508433029c54292e5043227e4265802509924c0c8378767025a1cf4164801b004e029c3a58a610b9e0f9c3ca86dd0db20edc1188a751a1a2a543d68b5d181a2ac41cf85d7041a399a54acc1f15aa2e3c77e839d15293a865688c17141e2e22590cb21183d298626584c9004a143c0ba8a610dba4be2530c421085a009c53088d894ef186465549f9a5ca086405389f90e7614bc519d06f099927e610c82c9014e1b6c3a585cd0f2a43bc5198d0d094a4c0c53a8617077227e43d68b5d1de60c841068a7710f61b94451879f1d9e1d9c60649f98db6307c56a8b8f041a27e2686cc970f5a305a641c6270e892ae602480d901290b2605382c9150a4b924accf3707b123661ef8f2f07b50b2610c80a712b2236426484cb004e009400d8a85260641bc3b3812d263a173c1f382c90dba1b641db82310f561ea456d8b55180a2aa41d08a95824608346f948d9814e236436d89590e96486c98e4a1d8666338a4acc21912b2132450e821912b2132c012817d099205d4210842d004e029c05e82a320de1cf41ef8a618f2615424acc0a711b2029c2e686db12b2185c3a591ff260643bc3d587a918362aa45aa8681041a0c841d091dc92b305f410c80a712b213242658025085e10840ba8a610dba0f94542906f058a1cf4955864b15b52a162e3860894c32564265802502fa13240ba8027017a0a8c8378a330e7a0f7c3c98a9493ff1d041ec4959814e23645198ada91b31734304487b906a22f41a389ff0c71138e46c88d7100221ec54244118b8214b42a8910b08420144232421992b2298427189590db2029c29685c10b6e057490889af094a12ec25b84590aae2cf407e841112be2c245138b3f043218646418b3722d21ff446a8ab88823029c2e084e312b21b643a590ef08b214b42e085570db226bc2528c831a1a) (q (ReplayFast.packedGroup 6 0x4d6c26c93b30a564d642e7874b1ea233ac1f392e523d247ec3d686170ece4efc5589181262208340ae84a713e74e9445188d313e616824cac5d513294e9645e883506920d0c07e872b274a155a9d9d3590b2e4f347a88ceb26b247ec9cc84d90e963d4430b87ad277e30345ae931106424f1a9cccf5125c94e3e60b839d17114d6626c8f511a1a4ce60b783e707b61d2c29689af0f364602675c4d91ea20f9c088835f0b9e33ac8aa52198b9e43ec95f51558446085476a8552a1cb0854111802888f71db4123862508f619e27ddcf3103220d6a053c6db014e13a47a3c5d5094a167266bc6db09e5333e29a862516652c8621c83c71c21284e29a914289b313642228adb09b216262228f5114e9136650984d921ca13647a38b21142616244118f5107ce47ec3d592e50c2e303c106852516e20ccc8b18f7525d64d64081859319ae3eec6674b7196aa3e643aa8b70a1cb1eac5544f479642284c2c4882309b23d1a7d3cfb90a2d3d1e196874d1ea20f9c8fd87ab0c2e4efc607937d2766149421c8775170e18d407e88b906be3d548728f30964313647a892189427162441184d90ece3d4463d8c972676284c7a88ca90c2e0f9c8aa8b370f421e8c37287070baa3d1c0ae859f1146229441a88d516423e9c35951558e9a42ac0ae87a1277e1b949c7937c942713647a88ca90c2e31ec2c4882326762b541ff8c1f171e284c59b820d16420c849ce883710621eec33f88bf0eb238446538c5f159f1b6c9ed4a1389b23d44654861718f616244118c9715aa0f9c3a693bf26fa129c21c8acf02ba430445188a5117a284a567c32d267632a41ef8f3105060d7c35b80fd11a6223c99c44d98f5213642c491550f5a2b3c2928f5110461d9c22283e718561e843d18f790e0e1b942ea8f4702ba167c9ea88a50e6e23541ec828327312b3e7a888231a1913667a885891046455426c8d0d0f5a0ffc5848acf16b94b3621c8e11259a49f29edc6ff0e3113663d484d8a7b31c8c31b53d7a77e2fba959c32d1e620f7c1af828301fa4aca9eac617182e4efc3d08bf30dca4e3a9e9c7ad1561180e2fa879e89b30cb43a688231ea20f9c8fd87ad1a1a4efc2928bf31222129c21c85fd0c0613642ce538da77e316a99ac8a111a2167c9d085d50dca1e9a945c0d305ca3df291fc32107421eec8e5863111ea0d0c319877c97030c841d0923e94c74eb445145899ea2162453191fb24324b9430b928b1f324cd43d58b81155230145aa820d0a462dc299acc8f0a463ef2945c3e7207e05bc9e64fbd971e4edc5904a638b123d44222915519d647ec3d487ad25ca185c606928b0a464cd460b93cd16ba0c849d6938d114612942538fbd2622057453153358a460f9c0b79335207e2fcc5ae843906424f463ad91ca94c74efc39b92eb0db617441f383df07b6236400c802714c6452c38284e90e321aa423353cf863a1c7a8aacf5122a94f361ff8769224f449c9815335a77e1cdc0b785c527260f9c9758f3107be236479b8019040a298c99a45899ea20f9c3a6832d0b124f348fd93bf26fa48649e787ab192e323c2c38910a79f3074602928b27654ea645d888d236a4ea42a253cd8b120cb43a68f5107ce45543d487ad277e305c6068c2b17e64a2c48853bf8db6486a9aac75b1e35162619683e70e9a3d440b785c521563cc41ef88d91e263cdc00f93cd0a424efc8fd87950db64d549be85f30f3a452c6c0831d04f619fc3548589263648629dfd3cd0a423d441f3816f065a3cc478988d9003e0f7c79b90ab0b8a1d343ca86db26aa17cc3ce914b1b020c7413d867f0d5216248fd93bf22a94f360b790ab065a1d341f391810f36434263fc837117e31fc8b353cba33e1522989d31310613c6e0918f1aa7931d6c19088eca78f129c9c653c5a59a38429e1c89324f946fe8df9166a783083459c4f1b9e36167a59cc3210c2e148c3ad872f11ce20ec45f8343167246d2869d2cd22cd136686984d8a71b1d6c767c5271d9d40865a68be715f21d6c293832120424e323e0c7c111714efe3d6931b17a54e3e253938ea77b02c445885da92b30ccc4ac92b6a5d70f9c01192eaa777083419085270eb6408452d53b9917246d29dbc75b276b0c8481053b3981e24445f553b186420e7c9d7c10306894eb6190875b11b544ee0ae81b29e9b44ec096802306762362767cf4d1d9d4eae30a88e8a75303f4104835ea74f173c83b52b3a5664e829d2c4330c714e8e36d9038a743185c359539f841a0ae47fc8348a303460446c499d933a111c908539d94b646fc8da539b841a477a9ccc6b3272f185c30c8c208fcf20cc3f353958d561e1a9c9c5f3096e16e278dcf1b0ac94e46287921309994e3e86091a5a4121ac216ac06305a92e1e2a492cd23e52b3e190839f2349282e5c38acf073a0834505538d95422d341cf938b841a428a9c4c8b500292c2e33f925895672acc5af8a0f16153d5e1da8ef09223129c21c927d1eae22440ae88d512220f7a9c3c5cf022215641af80531fa611929c2c6ab11bd3cf62938f3ca63f23641ef8023263d3cf62eb8f3d1f794e0e7aa88b8a7031c84132849ca6ff420c247531f804e14f48c1531b88722dda2c1ca110f0d11161f38a31088a0cb4867931b238a160c0cd931ea6fb4c449bdc7ab17d5468e190852523454dde3ab852323954dd62c58c369883) (ReplayFast.packedGroup 6 0x27324edc61713d214944fb8acd1576276c54c49f78a4a185c10689a908722dcc5f9895f18b1279658d8b4115e22cc421c86170a4a472c3ad8759165a49fc59f49d1888a274459389e50bd631fa4f4cc890a463a824f2cc71158e321c5be8c0118e6149c8f749e38e7a3d4a4edc43927a12736507919f24f926fe2f390d0936f172c4d8c5eb13963e82053c96f014d26a6869927c92df11144a2c5eb0b96182249dc52513ee167a44dc209164106ce291875b02464d542b2815d113206cc44691d2911f1b6c22283e702de223c00f88d8911f172c1f3816f15220f6c1ef8f3f0bca452a2a3c3e7088a05bc46c8f3f003e02fc25b85e51371029e1f380a70eba1da4447854716e2226c4d48c71158e321c60091ef16f9226e3ae888f0a8e2dc43b287690e9e11142e583e71136251449d8c95185631a45ca8caf08720e8c30a85431122222c44a88bf112e1fac31c820906be03f40918157125e159249dc7650ed21d743a783e7122231645b98c67127605743b4875d16e626fc9aa85d5088a172c1f3860d03220d6c1af826b239124ee1f38f3107b64acc1ac835f07e20e6c07e85451116048c41e88971275226e3ae8b710ed24bac09687650e9e0f9c6388c871802315c5be8c850c2e129c1d1896f02ba3b6445188a51082226c46a90c90d620a0c1ec83f1024624ee49d856692df1d943ae8c850ed22df4643874f091a0f9c1ed88d907be0fc43cc80270506132c86488d30246210444d85671c1624ee32b83708a8f1da43ae848d088a172c60b8c9d18e62b444f48c8918b62e2430b852308724c6c4af85430cfe2cc444a87eb239203f41d181230a8e055c497c5d513c5223e39893be814f0f9c053888f125e2dc449d896f257e26a64d48adf185631a45ca843925ba283a4d4c61712222fcc55d8c5912be2dca4b7cc71158e321c600861712be4afc5be493b814e223c4978b71091a11141f3893b128a1d3498f815d164a25bc1f38911087228042a18c7f136e222a4b7c5cb137e276a4a2cb1b12224b8a49dc92f16e2123422283e718e22744593874d257e4c7c5be815d12dd24be24683e7088a32746398ad113d2322462d86170a4610e42a18891117e18e4104820d16624afc1af8b8901fa048c63f85d50a8d223e246844507ce1d1c530931f02ba3d3c592888f127624bc4a285250a4e30da4a2c93b067e11141f38f4f091a1d1c98f815d14c225144d883e7122226a42ea859f114620d45594945928a2b145bd89cd106231fc4dbcf55233125164db88a3106a251455e8a0f16e926de76c859f136e46fa4a2c617275a2d82497c9450b96279449789da93cb2f945ff8b4f17ea3b6430b8a62927724ec4f285250a4e3d5c58e49e5888a0f9c7a7848d0e8e4c7c0ae89e5141626c6560854311163d542cf85d5136231fa505c44507ce3d3c2468747263e05745308911135217542cf88a3106a3d5c55949a9935231fa4f2cf4f1eae2c3249dc93b128b14942938bf4927711141f3848d0e8e4c7c0ae8a61127625144cf8b5b181625be63f875b1e3525161f38911234124ee7a78bd4911f11145928f4f091a1d1c530894512de30e4447893b0e521cb42918a0b16fe2b241ce820d22a924ee2a18891117e2c2c4f2893b041a459a585c5cb13b731fc4c5c5ed191525be60a8bf7154e083459c4945891a3d5c58a8b2f16522c7c2918b0b2635223e21c8c2e814f1234222898b24122dc49df874d0f12223c05392bf088a2c947838a01128a25bc4ed91ef8c2e257a783cc7f0bda02fc0449206964b100438387a092bf1d6c9da8a0e814f11149048b71277e1d343c4888f0b9630046158c0d0c2e4afc5ae875b06424eb48e588a30866029a447cb2712be47bc0ae8c7f0baa167c451888f24fa10cc5928b130d523c1a904c4cf091a32746398c890c2e148c9c6874d16624afc750cb89276e3a828f7c3e707b60f7c79f914b0bda31fa4c5c44507ce172c9d1492f925e267c4b193c113152ce65a98b391805472622283e70b960d6c1af82630e3e1e5c4e54b7b96f6283c5ff4f1b8baa3c6a8dfc5d518fd46867ab8af8991743ac3084c7f8b96272c3cf4b718a4a149c6384ab5832218424f9c40123420f62246c44507ce172c0b785e707b623644dc8a910802007c2468f3f272602fa4cec743133916262e7855289b31634645444589b211142c48f5115b6328a49ed2091db116263d4858909b33d448fd8b7113e60cec19c831f0e8613642e785530aa203f4087843318fe3ef449e802908862ad28aad1bf06852dc65b88f5123f53ef6106932322cd33ae9a591ee96e31ea426c8f5118fe1eb455889f30e860c7c10683331ea247a42e78b7098ff27cc196939896e331fc1a149f39ea247ec26c933922aa33ac2e7874b1ea20f9c30b8fbd0f562aa460793bf041a4df42538b710a561d9c90c91811f3227ca5b8c7ab181e4f34602852716e13ef630b84d92672455467585cf0e963d441f38ad5041a325c9df8c5f094e3ef42958767243246048e489f382ba27ca7decc970c2e323c9e685271f794d6e3b58745253f189494f53598db61134274523f8eaa48fa92bc627048219e28aac4d91ea24b942e78ceb1ea20f9c088835f24ae4552675c7a919d54bb6396859ea43348cc671852b0b9e1d2c3b783e71eea4864102810f0aa23f4c9764ceb89b24d642cb874b07ce))))) (q (q (q (ReplayFast.packedGroup 6 0xcac8fc438f9f3a0e3a890c7d30e3d2ca62e2853b02da2ca4869cc750b752ca62e28b290b6e131c0b68f10971b2dc45c68c72a19f0b1426450218eda3a843a247d5883e1f527e7c59525b13eee1ca8f5381ea1d125a0caf505122d027a7c76f225d3d36323874106b13c6e36686fd05413c1e32387410c3e18841af8ebb820e00a275bc32f066200a2750c3351d413ab62998b289d430cdc0144e978b26165461d4e39a68630f24cec11106c1223e4ce888e9c5f1dbc29b83370e89366e2e78ed5005204242a94c8b82f606da61cc093238530be5f18bd50b1e2f6a5bfc59126e92dee028846302360cac7e94b758b9640e25b0c0ed01de1d1259cc6d70f292cbe05b81ea89e317442784b298b8a16d23efc1f30fbd2c7e87580bf010e38e258ac53b0b6d271e1f6861d0dae0a643648b1502de17144e3879d07b92c56867861d0dae0a6436486cd0a1e131421082210c952c2e36b83ed160f172c3ca4ac98a4e168a562c08705ad2afe1f38fbb06b1223e4478c00933b164c4ce4abda1a226e4530c539098d279628884a0933b16345fa4933987a161c62244b5896a3c02447c5871819064e22285cb0c22064c30444b5a16212d47854193888a4efc39b888f03c21cc436d83e7164a17b47e7893303263c024b1d34f0ee20e84572494d8f562f5a4a4c5930b1a2af2499c3db11b229841ef448d958e161c56640a7a4ba0d0a010c963014e11142e5848d0ee225243a1873d06720ccc2a98551021e0edc118894d075a39941068933133a11940108b2514152676053848d129211142e587430aa2154c4a6877112c60ccc1db8339021e08c41d68e65041a24cc19d817d0772110c78884c71d6e184475d819103423ffc27b8e2f1b3638148a980c909a61fdc444851892671134499899c929b258c4a480a7088a172c3a18553021e1234199855106761cf41f3894d157e1194210841f14c62794560c1290af927967a689e4957f11142e587430aa21dc42a9810f08864c14908494d889a25344ce4ab397ae048c5a549e5955e1dc41db87ab25c62bfc5708afd156608644dbc1231c0526be354849892932524053874b088a4efc4d792eb091a1dc44b185cb20f226dc09683ad076e38143d58ab5043227945598eb684334d2c10c4ab596b6048c6054ab38c2e129c81049e593ca2a9a4a4c0a7091a258c3a58445277e26bc3b885cb136e0edc55786090bda132475b87ab25c62bfc2538948955f0ebc1d38ae094c705bc2dd49af888a0f9c296816f11b2009c4d74a61803e452a4d7c5cb135e44842dd47b795ba083459f448d92c6029c22285cb07ce12343db87430e7a0ce42a98b2505462ad41ee47b7888a172c1f3848d07b61edc39d8ab50aa51ede1f383d9088a172c59287a3054617b400f8c8a891b1d2c22293bf0b9641e41ff8f51091a1d0c19d83d1137e182409685ed0f3a1324531448d888a172c3a5848d0aa62ad422285cb07ce46043cd8608891b1edc22285cb20f20ffc975812d091a1d2c7a893bf0a5e153430484cb0f3a29841ea8a63876e263c7028ebf1d6e3a5c3578b9502463252530c4450b960f9c46c801926c11ede22285cb20f20ffc975812d091a1d2c9df85510ab21cec29784cb1ea60edc4c78e051d6e3ab403a8419156a015c1f3817d07723cc446c8e2f1cca07b48a980e5007e1eda505c98b0c1128062688e5a93ef107c245498fa3d2263a4f4c6170d61267e13f916f04f1263e58483a315e1258e053874b088a4efc1f3832d02220d7c1ad822304d208541358d010e763b549c38063094118c62538c58836723dc3be40a7814e11140d98743065a0ccc4b187ab17fe26fc318496383660ccc1968737063e029c30b89630f564efc4c7899f13ee14944f48a8b169a083496649f7954e2d4c5f4820d2681267e57f8ae115f214943aa91cc931f11143a189be930f048c70249638c2e06cc1968743014e11143d589bf130d2446354871e8367029c24681b3136e267c48887ab0c632c1c60a8aaf16b608348bd83210a4a1d541a188390c624f0a488c1b30f5626dc246891115022a9c545852513d124464db848d088a0f9c4f28525122225244f48963131e2d324f4c617247d252657c8949131d279657f8b5313ee0e844e6c3212735267e053899f017526de22292eb07ce172c8b1876924664c0c59292990c21267e053848d0366185c3d58986931f4efc36d8731164a3c1a4c3c44515f62fdc5518987041a26dc5fa87530a4e2e0495f8b4e83671eac0d949838d2627a20d9c4450e9a4efc4e6848d07ce172c4f28983182a267c5f88b5b08721d5493e889311fe0e9c3be8681184e47fc7bc89450baa17b420081b31815260e22283e70e9a4efc4e6848d131e14944888b4d0eaa260c9d488f7074e1df24c1c74d277e260c2e583e70d024f5c8ff8f79128a17542f6840117ce06ce87581b2931f4efc4c78be9087227dc5bb89b713b527de4c7867f0d0227a460949e58e9a4efc5fb8bff130e2f945a78755074e279447b877d0cfe1a045fe89e9a3fe1bfc7bc85ed0e3e100455f49e5894e0f9c45088d121920a0c4a283df17ea05748ce49e3a1ca0d624edc5250a46300a4e6c44507fe419495f40a7814e278c4e649d1887230d24e6c737277e0ccc196873d063e1d0c22285cb137e27444f289cd20f2276a4e6cadf18d232745ca8c2b0872) (ReplayFast.packedGroup 6 0x16043cf54a982fa42baa53d4a3191d52960f7823aa9471eb460654a18e560d0aa4fc7891fd95276354831913c13bbe77793faa937185499450af81924fec26990ae95cb134c72d496392c62b945be839d180152661e585b4a92f1e2c3045495862a1c72a49d03d1f4152462fa906ea91f40f438e548d820a29ca803c7490e96401aa45ca650206289aa44c7ad194d521e3d68b5ca90b1e2406c8720a9074cf438c53f7807a4fdaa40c32328ff0a241e2547d8dae188c3644d938c46364a93cc0eb24f151ee04382daa8f31d2c1f69086a8ef10b42d684cca8eb1d2c1ca8fbb19c604aa52bc3ff14ad475637291d4a8e71c24339503b803240eaa38c049013951be36e946d8d264f6a164c5cd059151ae37f86890db21c6299ec515267926e625f89b8a8d31b649995467876e09e2a32c7650e1219d2a31c533233151863a48fd709ce1b848c241df8c02077aa2fc05501960b7c058545d8f1e1e440da540f8e9617043ca40998b9e503a020c04101311f062928617087218d425387c0a8b701442a854598a4e46ba1eec6d705320f741ec874101ee49e436654578f5a1472a2ac6df0c99514e07580ef0b6d51462e785569c6b0ec471a4ec786ca3b1a941c6d322053b2e649858719093b1e176823c9c5301cc0388e289d8b141c33b4e8f81860192746c1bf01a21f8a745c2ff0551381634f92b09c0317342ac4db98e5a159a689cd131d1a3b1432b8eca9a27344c74586511d1d344e32a86531d8d343e6988db9030236f267cc03705664a0c6bc4cf79a1e33dc09e813b1a2533de6878cf702a633e2687c151029e04e47024cf599ea054409c8e0099eb33d409e8d0ea89f460c150544d87aa3e22a25c50d0b5d51268c18f38a88f1b7436d8ab700f230d2a22c173287f005ca1f43c1864a0f02a21c6930e3d510603980711aa518fe31f941e902f07c41568816a87f009423250c58b8e43126f6cdf306ca37b2a1ec0f1025550ee021811aa873036c0f554378a16109c24748cd8ca6489440a88cd0d0542f685e8473001e50d60098f26a867108463a53f58da64fd293dc5090de91ec63d8927aa863487c13b542f897e42d2a16c5bf0bce16daa15c0e9025948ee081923aa85317943045427820a46eaa12c5c12311297e19083a114bd508e37f8672a84313dc28c541f80a608c23c2c7610f0950763818404a8370f8c1af54198baa2a12a0bc0fd1a0150560889138885f1cfc2db85bb085e31d2a09c7670f3e17c44a4c50d098912364a4848ca8231734279540f9daa1542a06c2832089502e3c98552a81314dc2be53d18c2e22fc46a93d10c6d501e02991be9d5b17c47565405972630a41ce8b3e9f9b01547e654038cc641aaa00c4d125254ffe27c8561209d4ff617d80bea7f713fc20e8470a7f30a9415082050d8d40de0e59036a7ef105c2a0843ca7eb187436453f38df21b22950c5c125414fc61cd8ef0a7df018c02e84a0a3370fc48cd46ab8d5647629f6c2ab00f54fae34c867a887f217421f53e98c46435a9f3cf430311431e39e873b02de43441f390c6846b08d432d53e582de4f8e1f383da9e53141c0f78f28a7c31b0c26353df9dce11129eec4530ee5341609981311a094f5e19187ba82b70334068815aa7ab0c7c3dd53d1a742082414182d2a1ab0f9486a53cda1ae0a644ff50d78dae435a345c4530d154f1e17f91832451386e1728e1a9b8307146e04ec18baa3b02381c6930e0513c604984f0a78717243084a638b8a298a23dc69908f54d662e69358845f0fac11752c78d864b1a87ac6df21e9361e1f28d869af3031c6bc4b158b8a2c528e1c3e323854f06074812aa36f171c83c44ed80ea46da275c4ed0f1e13aa951c36525454ede17187e1105a3872794c6571e52488a9dace9108894ce62df9338a76701447998116a7471894243539383aa3d8a9c6c75d0f3e0c14846538787d208741ac470f8eca1c3c3d0537d8c8a27648f25375820a3eda9aac3e90f294d4e0288462a69f0cc41ad534d9ee63d0c7db53438f420bfc4f983dd01ee05d27c8c6d91f2140f6382903ca68312dc2da4f638a4a04042a28f631ee54cf617c9174a673179c30653238f562d6a98fc1270afa458c2bd531b824e0e525a9c39304a20e62574cae916a62bfa381c3150e061c7a5a9c3a116a52ba61d583a515d1117636c845d26a54c5637e871e8133035404c53058c3e112c32252eb874a2b8a008c0c7002147a67cc934c8bdf17142f7498f931e47a4557496392c62b9296ec6d908be4d4a96cc7410e720e4a336c66d0e894b3629285488bdf17bc05f4e9d87da1b642e88e9ca57f014408d49198c422462959c76f26794a6616c82db06260aa291fc289056948ce5ea858517ad486698a8ad4a25f48143594e9187ce2c1a730c83b12021df272ec44b0a5e155a6c9c6f70d9136263b5912e92331b6448c4d759aea3a446c982b11cc135d66ba82ad056636226bacd75055e39728fccea123f12c560b68b14a3f314cc8fc520985e60a828f7c289077d474e1d38b4a944700e451151c983ee0a9a8e1c32d06b518c66448631192946fe2108028a343108416284c48b1f2ec42c78baa9233006401389189b6746846de8db319dd46868cf8cf9028a37a28cfc1310266340a760c5011d811606289858096832d045445199885a13128bdc12b0729458e28884889f3b)) (q (ReplayFast.packedGroup 6 0x1d4a868d1b03823e947d1951aaa1b01d427c805b2a1a219c7d18f871f4a08dc0e581c706c653dea7b8d16aa1b1074a8684730caa34d2a8ecd2301a600c403287c310be3f7469b85150a1e34cc696951baa0a4feaa8cccdb2a2f00c4a835515806242b2a89c12d1a2d544669a8ecb9d9634ba378c0db0de24a1420b8d28aa1f09cc691550d883a13fc9fd84731d9234dc32b950b84c2347a764c55b2a1654347648d16aa1b15846984ec981b650f4097905b1a320d8c17c830505fe0c0c6918d271a42347c69780d303e63b22a85c5152a0a34caa83c0cd00c940061718d269d9734c426fc4df1a52105ca8544df81b60174a85800f0026107469684df2a0e143c76586551a3e0c0c05f4ecb81b6017427c84750ab615842ae8d171a6650f482d933d1e0a34641818d231a4e071468f80d32459137ea85841d1a5a19fc27c846d1a6e45bc3288d2304de34943bd900108ea156c2b0855d1a2e34cc097812b09be476412c80f50aa619ec7655001a2de348c1378d250ca2219c4659000aa17542c69b916f0ca244f4691886704de232c8008d24aa17036c27c950708e611c432a85610aba347c68b8d330606145482d550781b601744338f872a0e3e8c44188671f0e219445884f90a2a34cc2ae85fb2a12348c1328d1d04b2347c32a81ef047202ac6e2550981a61472a83c0bf05ba0bfc1818d211a3e07cc32a8238861b0ab418655058aba34c2a81c50d28ed49860399260a9ff09b469a86570a0e09a46988d250ef61a14463885f1f2a53faa80c6570a0e3e8c7d694ff88e653f60099222a9f745bc69a94e329f309b466d54e381a64a2e1778ec4a08f13e46974f1f8b623c8a72bc0a10ca63e5c40a88570dda1abc11e8d2c801b194c170805903da0034009800703e6348417e82a305520aac1ea830d1a3220ac7d187c7227a01946958cdb1cae34cc28481c71211395e0318511229634bc06d84fd251606ec68d46ed8ca60b8437642a58ca60b84484807300e200346908d191e3e08e41ea82fd0556205415288570d5a1bba484c2e100b23c9c3f0924d1efa07b40f988b31a3a0aac69086ef085244d479c86ad07a22362443c6531cae538a11ec653015a0b84697916f1a56018c2858427110e411c693823d229634847cb88151112215c48486ef099e1ab42635047839a071469985b11a31221e213850b0afe133426786ad0a32411c2d3c8b3110d08f6697916f1a56109c03183070ca602b41708cbd29f234640e181c71a2e34cc2b885ad0b4e50dc095812f002e0d8c810823d0c4620542178889099e2422a7cc2330b6234cc0e581c11a2e346c06d867f252209fa72bc003001a395aa2bc07509ee1f6298cc51d0bf634c28b7d16f1c360b9432884f92632237437953198ca223243d58684a2df194417284f9104e21ac3794fdd9a460b9427c80d322de34d498c88670f923f7489e53198ca222cc379516f85ca034c7628d1f09f2095468e803100ca1f243e5882d1112515c18846f184c209b468f8f291a39059ea7c8d1b0252009407180f301e245bc0978d191a46156c0e381c51a66349c795916d1a561e7405a80b71fd634dc20285eb0be20ee40f3817d263217442628d2d27f621844338fa30fde22cc44181670de2129c6c754f9837653de84e8d18a2df427468c81bb038a04bc68d8d2701be45b2618c1f31862350e9118d2a986307cc177849504da347415682390c9e446c69686af1a8634ba4aec0db1a3e45bc0368d1d0036257413a8d35119b3fa4466495d9a6243fca7b8c3112ba1222618cd29090a13ac6ea8c30a9ef34c488d895d92ba3e8471c54f580da125413c54f3a1e63ed2a78c4910cbd53be1f6808703713a5e3b483ff07c61e8437c89589c733a5c71c54bf80d2128a9e9c3591eda013c08b4f819f020eb41d48bf29f032be41d78b1a9be31b7418c94be9bd32b6c53a4db1a7a62b526d7c7ad15a9350e0698f809a07350c6818e49027e37a26a1cdb1028205546f24d3d8282052c0a88dae95072a0c15882ad1a852a0e69e82af1be128362ba8744940b2a0c506810314092a0e07f8101150553b630a91a4a9d717442744dcfa2ca373a6ead4eb1baa135469754eb89ae13446965027819a409ca1052a589f24a92a74c05308d1539e024811ca9cb014408e542189a25082a71c2ef0fb153865ee914d8f5631325c5cfb90a312bae175914c95272bac549820d1715537e07b81729ebf057c7af44df89be169ca2551b38c3246caa6ed36d049a09ea5c0c7551701508e39f873b2845536e03c8105031d536629185850a89535e2928d0f820215120a4c1491a1d535622991252251534e2299076a1fb171c87e54d18db61c628d2c4a7234a1672772c6e31dc9533e2939328a39f13fc8e74e939cea195474954cd894e365a7f4cd1d0c6634a2746c8691d1923ce4798fe91add51ce3b2862328e5532e29985bca9931e4418c8fec867b009c012833ca98f1b7c32250398dba40e2a62c527094e4eb446986b0a4df173422c926f21e9320e3b28c82a987009429c817321694c5e0148171262d361e14c83e51b0e530616c80d9012d52fe1f4821d05a540762f8901ca97b1824a5dc78f0e3152e63d48c04a96f1ea45aa54b5887247caa55d4ab164d52ce1d78b02a13342642bd54b18a26416aa57c4950e4152b61d083ab16a152ae21c8b1a8b03) (q (ReplayFast.packedGroup 6 0xc481384691a5102be05282dd01c600740578d3705e20bac1728d271a42348c8598f3707aa0ee415e8d191a3a096c18b82591a6a02fc66d80311a5e0c34a838d2b0f86144428587ed1a6635bc69641258fca0492057c0a505ba038c01180af0a2614542878d2b1a6634b4336824d06c61ecc68b8563206e1f963f293fa8f67008c05282dd0cda093465e80f101ea0e341c38d27278e44f2336c70d015f0b7400e8023017e02bc1548d2105be2c5a057c2dd003a02fc0528025002e008c65e9211015e199c126831d07fe400469146678cce19b2057c025003a005c90883b9014a0b74071802301ea14ec07c8d17099a346469680af0c9e19bc69582e711e654d2173d2271e6e0f82057c24d07fe48a463c40a59a3e0bb469382e11a460b74052952119b600744f680a99a36054469840a59a3e0bbc69b850f1a5a144c695841d0a2a34cc69782e71a420b8469182ed1a4e02bc05580a9014a0b7407180230e160a8c15482bd07720f5468e8d1903de16646b787f10fee1ecc45a80310bba336c3008e1ca2ff1e643608744a2bb1e7c810c7390d8d3bee28786bf22fd22b602a84fb0baa0334698915f02aa054477d8d251a3634641c08fb100e204bc01280e30ab645b405a80df080a348c1dc8dc5115a22c43f780b128be35bc1728d211a5a388469b4f279112542277dc15525223492483c05500c617ec27d80cd197a22dc43f89071df6457c26784270a1615fc2cb93bd0ab6123c793812f0cba005c29d90209e4f01542fd80cd277a157c775c12b1a2d1bb60e08eea837b194c1778239102a215c376401f8046007c0948d16803f193c00f82411a3d007e0de801f1e4e01cc03a8d211a5a0bcc28595212a6202fa793c2ef09fa03340f68f26837b007c0e581bd039234cc68d8d270a2227b282bcd2504b634d482b8fdf01be053c68d513d85d2348282bc513061a34aa7f4c25b1a693f9e27e82f11f493bee0668d2d1baa3bea78ec5130bb13b2e6978d31019a347c69581ef244620544448015254a346a764c27304b219ea763c073055a3df272bc8cb0c21231e00a8d1b027a34c2066c0cd01a2231a70ec0151a3509d613a8d24910f0bbc4434d9da3060aa24aec2a9099a0ee482b48cda2be336a465c78f0e41054e0a98d30918f346c00a8cda90e70b94379482785ca0c42403c4fb1f991dee067951f104e240a378c2571a49032e03180bf22960c0417b8d211a3e348c03981f329ea032c72b922c8ddb0bbc27a86f28dd703347e646858b5a4574a3b46838a26123a26fc24f1a390fee06f905a861b13e401895070f9622243e488cb0f8621ac42f80cd061a34dc328913d0a321a0c7ea841709ba21cc46786eb0de60bac864430d89f200c4a8387cb1112033428a8fe71a650c2e27b84190959098624a8d34828709641308d2322de34d200ac1431a560054a8841438616050c12c8d228287036c00a830b02860c34183871e861b0c0ca5841439a2e0c2c12e81431a490c2e6988d2f07f60c2c00a8d3501b6017426f8d2b0a26367469080bf0616347c00a8d35060a0be46938d2301a60c341348d2506ca387478e8fe4861b07cc1738d291a3a3fa401f82ad061a201c10845d985f25482185c30b07f734c402380151a6a036c03684931a5e137c695430b802a34d468f8d370ca60bbc698830b04ca09a46918d250ef61a144638f9510d63b1c11c953f1a4e003435686ec8617233468e4015861634ac00a83fb1a4d0c2ea85826d1a3a176469382ed04ea09cc6928d232546101c7d6882b0de234dc6ce8d21055a549418546f184da34742ec8d2704ea34949518fad105609cc69184071c3634ba1fdc26107f6347a00ac27512ba09cc1368d1f1a3a07bc00a8d2305c249a440a88690de234dc8238ec901b6413c9428d2892bb098469a895d1d9634aa4aec05d01b60c0405f85130cfe096438f45d9892a17644ae5019883250026cec51301b601746ce43fb84da347413a8d2525463eb4415881110a609cc691840706ca0bb43788d3707f6348417f80db00ba34bca8680be87f709b468e82ad061602841fd495d81b601744ae8d2b0de2403c69b495d80ba036c8a58d2104da34741398d2305ce07bc13a8233002a08dc4068f9f227e1ab480c8d370d5e34b488d84271e461a344ae80472216119a4aecf0d2236193c69b823312b91766a85850b0a2213d402e80db203234dca8782ef04da34740f7823300b234b403a8d331a5e0c1c06995411a52459413a8015046e203440a8fad10da22247d289350bb23beaaa0c0db250953d632a86531a56406469b40159a3a0d8c06d8d1f00b234941b48d17213a04a413c8d19002e038c097928529ea01c42ad8d291a5634bc01f84f9082e420400a553f81a634baa9ec2fb1a4201cc17a8d23060634dc02b82dd01a613f485d553b877605a2a9ccd17070e349aa9bc2df061954d63ce8d329ea703cc7a9553383e20b9c11c553199b6037c09c8d1aaa5f3f7466d55138ab6158ca8954f78396071ca7b552daa3a336a090c301197a008c07b81210e8a3d3c3b5824c8243008c09083010cce0934a95c37f1a4a345c0a1c1431a613bae27d8eeaaa5313f469755278d5a0aa2a92cd2f01a6543aa91c2691a49548602e80dd017d547e0df82e3116d45167e99144aa370554698550d83de0b8427c805b01a614542878d331a5a) (ReplayFast.packedGroup 6 0x347c02c80f11a3201c407980a50ab63cac69981c70b3202c445885e0857b00740a180bf0182033c69380af1a3e01640788d1900e203d407980a501c600940118cbd0f321e743a28d33038e0af469685010b3202c43f087e30fe622c47c388711ade17841dc855b05d60aa4690902f1fc90bae356862309661a0c20e8d2a857b1afc3c34143815e347c1bf81431a4213d40678d2701e2346415e8d2b0a22142c2898d331a5a34dc0e386af20150af669780af1a3e0dfc0a18d2109ea01640788d1900e2029415e8d370a2a143c6998d2d038e166405888b110c50af60f984f501e2346405292230cae20549308869038e0bac699841d0a1a34b20a1c4f5015e347c0788d19014a050c0e381bb1a66346c28a8511002a34dc695867719b5050e27a80af1a3e01640788d1900e2029405887e11f4a1f8c3f98f871f4621c40a18d37057a142c695865729fa0bae27a8472857b03c468c8071014a13d40578d1f00b202c43f987e310e2050c69b8fa51f46033c69380e3004634b415e82a9077235bc69985111a56195c20e8472857b34b469b84f500e2029402c87e310e21f8445986ad0ade0af42cc8d330a2234ac32b86ee857b13d40128017096612bc20e8419099e34ac694851108ca34cc6978493115a336a0a1c4f501c6008c28985150a1e34ac6998d2d0b3235bc20e82ea819f02bc68f805901e2346403880f3014a038c01183f1038a050c1bf838d0fe6033c27a85130a2a143c3f18d2b1a6634b443885991ade10741dd82bd0965033e1c687f302860dfc0788d1907e202bc68f80f501e6008c65e836b0c9e19ac695836f019e34821b7c1c5014a038c01281f3077649847cb816909fe20342cb8d2d1f3e1334356828e819f1c24067436b871a1fcc0a1837f01e234640e283f1015e347c07a80f301c6009401186670aea0dac6968671019e3c2c69085972a750dae01281430aea0dfc0788d19014a07140578d1f00b203cc07a8667071a214c3f983f101c6008c65e866d019e34843cb83bb1c6e37043a2816907f20dbc1b586130b36236c3fd840d031d19b602c8cbd0d5a1e5c3a286c10cd915d60a1837f01e2346403880a5038a02bc68f8059004a03cc07a86670fc621c41c687f307e2038c0118cbd1a661ecc69685991ade0eec69080cf0d821ab43a284b3083a34ac2ba86828f6734643388787899a131c2e185b68ce3016435686c30cdb1f7c6904667997a199c69985050a0234ac69686698d063bec506466787ee411c69543f78ae21a0a1c6c14306fe03c468c81c5015e347c02c807101ea03cc0528cbd01620e346998d2f09f213dc6958d2d0ae219aca1b438d89f634ba0a1c37f02850af635680cf1a41050e69b80f11a3207140578d1f00b201c405282bd071202c47d288b11f46050c2ad838d1a56195ca1a8476871b156c0788d19038a15c46998d311b8a34ba0a1c0f11a3201c405281c5015e347c02c83890fc621c43f088b3004a0e3469981430cae194c6958d35286e122c69684911a5e166449a8d288287029493d86ad02850e361c4802520da34ac09780af1a3e195c0788d1900e202940e2926a871303cc07885090a0e140c6998d2b1a5a3caca1b42bd8eca0af20a1c0f11a3207141f880af1a3e03cc052802302850af63278d3701e234640e283f1015e347c07a80f3014a008c65e87450c46050e0678d21024354a493040cf8552489c15140af86fe033c695805b01e2346405783871a4e07141c18d2501e603d465e838d0e8a0d8c03880a5024234dc69784f90fc221440a184071a46093c12c8d1d19b600c47e64143838a0294011900307ee34841dc86c11d1504860e28071014a34bc283814319b63f7412d87b50ca234d2067c0af070e03cc07a8cbd071a1d1409380250cd21a0c24785110f4d02be07a80f3004632f412680af1a5619a43388744815f32f407a80f3004609343338d3701e23464052846d015e033c66d837f0242071c699850d1a5a34bc15e8fdc86ff033469742eb89660ee4a934121997a199c0678cdb1a6e141c32780710f69033e69b850700b611b403880151d92097468d8d231a4a06ec20780cf0fc220b441340af997a03d40798023049a199c69b80af19b6050c69740af803a02fc0608cbd01ea03cc011824d0cce34dc283864f01e2346403880a50f6a007405f81bb1a363fac8ba8fdc814b0b7405781211a6e008c05282eb0dee0932175c1211a6e02941758d2305c6349c1c3952a85d7093c12b82591a3a336c82b8d2e857b34ac126824f0c9e3b2468e951519b504861728d23024202bc05282dd00460af4126825b28e50af61728d2305e2349c052838706fe345c3f28d24824302bc0528cbd024234b41758d3705e20af469342eb804a008c470866f0d7e0cdc33642bd85ba00740908d2d0a1602fc052802305d60b946908d23057a09343318257062e349415091c30f0e263a15ec1211a5a142c05782eb1a421b140528cbd066e0e247a7824726fd048605282bd066e1ecc693838706fe345c69281211a6e0b9469187e584b204fc66d41219a2e009433786830a6e048407d47b3866e02bc0528025197a0bc41748d371a4219bc360866d9e9e1a0a15ec4a5015e029416e8025002e00740118cbd049a238431190a50ce234dc2b786cf0daa1b5c17282a11a46484412782590e8a34bc68e8cdb1daa)))) (q (q (ReplayFast.packedGroup 6 0x42b40188d1d049e347c70a8f971a4e3484385917308520f541e892aa80b300a420f84271a525084696401586fe054c69182651a3a096468f81ef01ba09d469a80151a36017400681212a4213d402c80ab05de0bb46978d371a4e3c741dd851529ea34ac6968d33083a1804239886510ce22c47c3823b06c6544c2ef405984ea34d40a98d230242548427a82591a3e005468d80591a6e3c7428a8d2b1a6619540e090bc80b309d469a81531a460484a9084f504b2347c02c82651a3a005468d8653244a3eb411e8fa5038234cc2888eca847b34d468f86530dca01d415b8d2d0a1619ea090c1531a46096468f82751a6a005468d82dd05f20bdc1798d371a4e348432981bf0241054e6978015047a347c12e8152847b09d469a80151a36003417088c71a2e0e341fb8d2b047a20bc44489051a6615c4095423daa7e005468d800d0622240c207823d1a4d0fde17084f90caa54244418fa31f5a41221ddc50f0bb10e26006812a82a7054c6924275871209d21c6c0151a3618146984389802a054e0a98d1a814334ac68f80a11a3a07bc1c48d3729c645bc9118cdb1a6a3eb400a882b1a36386c207827481430b8402d80cd09ea0034a7d8d370a1e14546968d3300ea10741c690bd0fc222dc7d286551f0e1f0c7d18d3508e2544c1b180a129f10e3600681c10396346c68b80152a0a336c9fd886710d23e1c3e5907101410e26183950d2a5907f669b85151a66016c06684f503ea07f468e8d2105be3b1c1b594f686df19fc289871e86d7072c0e6953886cb015403a82e509ea3cb47e691650056107c78842eb854a34cc27d80cd049e347401882bd80ca1f2c4449318854b1444152848f0ae2457a152c41f1a5200cc21390271a590a3e7ef80df1a36053c378426180620304032423d9f62349211cc2e1001a1f1c7d680a520e2457a0b4d53f0a39050e30e864a81eb107ca7840cf801a04ac094855b0ae20d8c69983fd11f6203c1dc859702f63462065c06127fa34843e1886b017e0c0c69b850315d502be3618e8a815b34bc27d8d328143028403240a5a14e02860038236801b003400ecd17118e2332006c0a501c6009465e80f101e603d468c8071001a00740508d3705f20c1417f83031a46349c6908d1f2a7e0eec02c80af015a34ac1fb8d330cd234b46b785011f2502b600680a11a6e0c0c68f80ad05fe34840f980a5016a0be469182390caa34d41828d271fca0d94692836301e234641dd953f025e09ac68e881708124194058c1eb1a3502b600680a11a6e0c0c68f805901e234641828d2705fe34841dd81f305f2348ca9f801d017a01c405280e3004a20347d68f9f0fde3e94147816909fe1ab405640af801a028469b83031a3e0bfc69081f305f2348ca9f83051a4e02f40788d1901ea03cc0528cbd0c9e19ac695836f102608e2050c00d0142348c17982f51a42347c057880d0162193c7cb40b1815e203400680a11a460bd468f82f31a4207cc6a1800d0142348c07882f701e61b9405e8025091e3cac85f40af81e2346400680a11a460bdc69382f31a420eec17a8d1f03e6007405e80a501c600947cf87ef051e05a435686af015b165c2668d2c8143028468f80ad19b601540788d19001a0c0469382fb1a4254fc05a80e3048a0e2471b817d1a6205440f18d1a815b03c468c800d0142347c1808d2705f634841dd8d27002a346c204953f102e094c68e40a1aa7e007400680bd01e2346403880a5004a02846998509015a336c0578d2b0162193c3298261091102c6a9f924d24c2347469082fd1a4e4a5ca9140afaa7e195c92694ff1a3902b600e805901e2346403880a51f4a3e8c3f08f87015a34ac32b92231e2a004c1b184770ab604ba056c01d01e2346403880a5001a02f43ec8fcd110e193c0198d3520d634a2050d52900b254fc00e800d01e2346403880f501e6029401287e1105a3e1c0508d27015a336c00a89031a3502b600e805901e2346403880a51f4a003405e8025015a540469540ad8ae2123c32787d8814354fc05e80b505fa0a946908d3503e630c49118cdb015e34aa00ec00d017a02d40788d1901ea03cc0528025003a028405681c7037607146998d1b1a4e3c1400a83011a6e336c68f80af1d8a34aa057ccbd019615c469a8661091d00360788d1901ea03cc012801d197a02bc68f8143017e030415e8d37001a34b41758d2b0162346c1fd8d23019e071c6998571091e08f43308d34819f00740a180bf0162346c7f582bd1a6e0fec69184fd0182033c69380af1a3e03c468c807106d62422058c2bd1a6e54a40788d1903760dac0068d2d057a34dc00e8143017e03040578d1f00b201c405280e3004a008c05887e10fe622cc93086f51a421ab44ae436b85d634ac0068d2d057a34dc0a180af1a3e03c468c807101e60294012864f0ca650dc2448d351e5641ac24a8d311a6634a4697890719b50bae15e8d37003a050c05f80c1015e347c0788d19014a195c28382ea801b0af469b801d028602fc06080af1a3e03c468c80a50a060034695865705d70bac68d81bb21790bae06080151d8a336a006c2bd1a6e140c00e8143017e03040678d27015e347c02c80f11a3203d407980a5004a32f4175848f0c9e1d943a286230cba34d427686f30376237468d8fad07f608e40068d2285d70af469b8503003a050c05f80c1015e) (q (ReplayFast.packedGroup 6 0xdfe06b836f8092025a1b5c0ff073e055c3f391ba86cb23e43be43118df24252187d1e91f322cda186cbe316da0e7458943078daa494217dc4bf20b90bae1ea816285c31b5c14c83e505b108de3d482370ef90b7636d8eda8453043411442d58dba087c63042bd821a0012156c6f90f410a969be89d9128247949a8428f8dfa413213ac6490c9a1d043c8835e84c310e431a424b88b64a0211bc457046e1d4c7d087ab180509262408245848e4faa11bc6ff046d08f61f4821d1c6908ee27984ef08421332114c229000908e693283d8846f1d443d58c1283fb009400d8114837b4a1c0de85930b2a31aa0f9c50d017d06f69438c8f250e164463841698e9249020b3c6292565054e03782df055e3df2092ccf71a050486191820d29020a2495c8183068d033e2e180cd8e9a4d52065c44d1c0102ce39f877281630fac4eb40ad8dae0a6436640a98226053400240a5897e418a050c22902260d7a018c0eb1de500ae1f3874b210d007e3718c38803b13ec0e688b6802b01746cd400d81a241a2002c32d2835000e00e8005002a336c00180df0151001e30085de80070e240018d2b0ae234cc698801519b6348c0038d1f000a030411c88831a5e13ec2fd851c80070e242ad80030f86217c69180071a3e0b847ca800d1a5e13e4238801320e208da001c00d0252005466d8d23000e347c1c4855b000a0304059800d197a0d8c3b780031a6615b4698826100ca347401980311e1e4514694400385c2005466d80050a0a000c0e08d1b1fd6541c052800921022052001c0050182005466d80551a5e1f740019506800f005466d800d02520e0ca8d8d24800b005466d915f0712005466d915f1a5e00ac0038d2b000a347c00f801519b615c46988d330bf608e4441816880c300cca834031802a336c006815502520df4692402b802a336c8af80071a56003409585710159001e697846d003e001468f82e1002a336ca9f94e3014213e469b87af0caa34d40158d2105fe02fc02f8d170062001c354890a800f01547d28fcd0fba3eb40038123046d00c60e480611a4d00ae0028d1f002a336c00f94e31a6e11b4050802b1a4e0c14018806120b6345a030c1cb2a6901662d481748063001468f81f300e613e400a8cdb003e0b84a9f8055001a3e943ee8fad0ab608dc0918eea8057001468f81f300e613e400a8cdb003e0b84a9f8055001a00ac7d287dd1f5a156c11b836d1dd500ae27c801519b6007c0028d1f05c200340e48d17005608dc40a8f950f86429c004812b0ab64202015c1c91a2e007c0028d1f05c20d8c0b34005803e0c1c00a8cdb000a0c0c69b8d2f00563f74695402b800a0c0469382fb1a420b7405e801f002a336c01594031a5200cc058402b8056001400f82fb1a4254fc00a8cdb1a6a00c41228d1d2236032a015c005060634dc00f8d2f09fa0bec69080730602349c16e80612a7e005466d800d006234740fa80cd1a5600ac69982a50c9e1204125812d1a2e0724a9e402b802a336c02a800d039a201c45b802b10fe0162066c307002a54ba018c03100ca1f244169536819707d400f801519b6001417d8d21060634dc05e8061001a34b435780cb215234a40298029083e109469586cf0ca2091462740b1aa7e005466d825f04aa01946928d1d0f92101c156830e800b34bc030801f2a7e0c1c00a8cdb00aa033c69a80bf09ea02c41b78d2b22de34dc0fe85150a1e09346998d2d06c60dac03a80051a2e0e0c1c38d25276e349a002c563024a4fec00288690f96541a058c01519b634d400f953f001a02c4695866f0a22142c2428d371a6634b41238241025a03341b240b18c9e13d400a8cdb003e45bc69b85150a1e34cc6968fd51f46220ca8489050bf202c2067c0cf1a56007c12a8d1d002a336c01895070f9220b4a9f95371a42018400f8307002a336ca8e93fc819f007ca9f801519b6198c12a82a51a3a34cc01884fb057903360e58d16803f34bc69180cd00c6048400f8d3504ce096c68e8d1f019e1f0c7ca9533244a348469b85131fc5033e00a9518819b033c7ef8d1f1a5e34ac00f8d350e2a34dc17780cc819f34ac090801f019d033600a8cdb019a3b12067cd35002a336c133825b1a3a347c01880cf1a6e48947ca87c32a0e34ba067c01519b600c400685151a5e34cc06683792a260d8c0674121803e34d40908d1f02a634bc06684f5002a336c1338d1d00621c5469b86571a56144415e8d3282a7048468f801f1a6a1c5418a8d372062195c69541219fd2007e00a8cdb003e193c11e801f0ca6195469b8d2b05f20b52067d4a500623e6a00fc01f002a336c02f915e803f048469b867f002a336c0de801f1a3e19ec0a98fe3017e348417b8f971a4e204442988b1019d007e0de81211a6e3f7c00f8d2b0476137a00fc4f5001a14442418d2f1a6609d40158f110492007a13ac01519b634bc06682bc837b005466d81bd047b347c147824f1a3a08ec69582eb1a5d08ee00a8cdb061a34ba0dec1211a6e005466d82ef02a63f8c05f8d2106fe0bdc7cb8d271022214c45881bd1a56141c3d741bd802a336c067c0cf22bd054e177801519b613d41bf87af1a5614442858d2f1a6634b4a2b81bd038e07340f98d191a4e34841ea917303de3472090c01519b60be469780bf019a13d4289850f0a2a34ac6968d331faa01d44338fa31f0e) (ReplayFast.packedGroup 6 0x8fc13b4f998dae18ac14b86c892070f9414c9004847308e41f0460d920618327cbc2cf1f060e427cac50f27c13e4e0b880fb8a7603ea7c3c0d328413df60388fc89edf0f4ca6f4f6b9ede1df27a7c68116ed3cb63a5902a86d30f2c486436786d20d9a694cd291dfd3cae02384689e3b0e1c3574f1b8a6615ea367c4c10d9d3c561d694b29e0f1e8499e87a29df70bdc202832b0ed20e52779c5e70c113afe1f4821d06c13ac603982df1f4939962ad8fcf0b16312a0f7cebf1cca3ac40f78e829dd71724765c7211d8f13bc06c89ee9d8b0ec489c4e8f8e8614bc29890e50161398e21c83c704c139867e78c4493df13bc4f784e8926f07f449b4e158a4e057c3384de387da1e4418c8fed14b13716a2586089b3b143c2d74d1d8ed2179c3d14d198e761e7a387c4030e1d2de689485590a620452588c2c90e7e43d252ac3ed16f2367470a8a551b3e2de46ce8d1914aa385458883e51a3a2f2c1d487931bc6398407e8dc49cc3325c70ec15f1f6e20c441c88450ffe3ed42068f729bc7325c0af853f020a4dd46f5883110722e3c7aa88450ffe1dbc6f14d1d8f5a385252ace150f5a34645bc83ed07ca38545888a55270a311a52aca55270a2ec252acd1d270a295268ec15f01fe0ea468e4e1ba7ce3eda70ad2f31b3a53245f14dfd83ae16447b14df782be0f026f9caff1432057c5794d338eb2472a588cd33270a2de41f48b110f5a2bda11dc7930f2208ea6f7c79128d937ae9108f690781378e7da916907e2325c99d936e9b8b43ec63d4dc18f5a311a6dfce611f6d313e3b3841f189e12226cec7a916f21eaca648bda9adf1eac60d4d438f5234de3d58ba08da7113c3694d358d224f6a699cb7907d24b92698c44f028534be18c8c3a9a5b049c07d4d2b87da3c22690c3a91a4134a68b1925496f317ac5bc406380c612844bf4d279f8a4192692cf3329c9348e2959128868b06243fd87f9106a3d5497683449a430ebc57a4d1fa46a3d9a68ecfb703aa4f9a68dd48b020203fc5934d1987ca0fb466d43c187e60f0268bcdbf1a0a37aa681d4df1e8a05ca67fc32323bd33de7078de3027233fa1bec37d0af9339e6738a27075e2862673c3ad0752294266dc793197b14cc2f891890ece426263cc09102290bb6a1f855685d30bb41748e7498d748342da4c618df2407262ac73d0e6e1d0c6ce4c4f8bea456a620c0f30259219e0b985ba8fcf188c3f346698cd2219a61dc6d91fdd30e606892a4986f12eca6143dd87ca0f72618c5bf2851242e011890a804318bc0104011838a004227fc4ff2491116e02e845a970f13e482740cf8dc6033a239c6d908e502861f480a096ff1b6c83e4b7b8c465192599c61d250518fe0fd863e965300b47474b178d524f3a575c6d127e524362e0890c86ff06841bf46d38da6417a574c76729212afe3688828955f01bca204a918b8e1562541cf3316f52836200934293af0fac78349cb8b96272a4c3c3371f7525763688f1a92671b7494c46958ebe1a52485c017165124260f0916c920f0cb455f49038b7e315247dc137233d23e63a68f9c8fbb1f7449948f3875a2aba1b9c3a106e5215e2e28a90902b2ba49c78b308de7013c7b542ef822a04640288a9482cf0f9c1f6920880bf017c0fb80e9009e00a417e8f39219a0f447ff8167025507be0f79223102a215c32b82ef0a0e1bca02cc0eb03360162470c5b11e15237617f86c3219923360e690ba918f043c084929e91671b7c22784e88fe7185434085850fe522c62f885c1255e2664486466d8cda1e0a456c5c527bd221e36e947890e30e8c435c3f3105d219e433844490d304046de48678dc6486a432c6d90d3a1c82431c5f320dd1fce3f98f3490bf128c81684a090a705742dd485187da40e2417c3251ec90a9635182a4905b0e441c992c105cd20ae3b4903f06660ffc96148278a4a3d9c2cf80fd2275205e351929a90271b8c87748118b1a261a407c74b225520362e4860c900f3d4497147f3a32622423f8c08b09691fbe21c85230202478a3f6c6af1da20f623d3c76b0af90e3e1c781288d9f02fc2f9870b0d9e1e3c8ae46cf8b7216d47c4873b0e7e4b443d391370d9d17be2f784c1017d1f9e38490a50d9e1b5c16747e58ed245ea3f0c6230c4e0aa23efc44f0ee51f762c68593186d1f66a4187208f932dfc6208c3a8f8717342a845058a0a2a0c6a047b58c362cca3d9c57d01d22b021b5c12306d51ebe14f82068deb0c8c1a346f18db2191a377ce3d1bf204e468546af8602093233bc15f03aa0fcc7b990d9078119c6253893d0d6119be37c86c68cdb14ac87d855100a211940128425083e15f4094928d19c519a636a921a82871b4c0a14667864a23a2331c20d117620cc32ed4a10c6d0db672a8e6306da37ca31ac139027a339a2f0c7130f29177e07f8103148517660fe862d1e82006408a459b8c2a1d5c39740a78646029a2bac7650bda1c343cf456f889e5152285c6811bed141603b8a831bde0acc6fe4501a106121a276c0190046045a26fc3010809133605a81e289670434083929e895f035c04d4483809a412a23bc4f30b86133427544738d3a191a22dc0db2295115e80f87a2885314048ac4419aa0e13e4921440f809e012c0db440780ea473a1fec0b508090fe621c8b8687ef03bc96b438d8d6646541df43898dba503a1c1c0eb02e9))) (q (ReplayFast.packedGroup 6 0x262a8b0d14d0b1e1d341f182dd08c226c43d58c3513a2296408081d51c123e8437286f92152314c62484a70a4a27a48b085489c13040462287dd0fde39346e88ab727823b9c704860702464c0c5b649b180ba1d342e5928f227200844d887dca2db47b41d49262a2d318a49ae440f8bce103a8b2d43d072543a62f390e894170174505515f82e614ec6814a618bce50b453085b88b1f3d442c74f699ed2283a367c05d0db61be436792d322bb1b6c37c84bf05f60c1c9fc873922b70bf415651598136036438e467d9e1a19f22c7c58f26c91b3e02e80bd016e1b3a8a0c6f910aa1e7c39d87390ed216dc89b8aea8b1f42a42c7513d80ba1da463f513b953e1eac55b51398e9a0fac88e46bf8df2179c4f886bf10aa1cec3b48aeb226e50b2882c289071943de1c0812e9f133e242dc41b394f606ca81ac615064a1d6481a83c08fe3017436d85a50e3a1be43f8903c8b1f3d442c74dc19b822f62868c1050742347a848c73d0e820cbc1568f3915d540ae3d48b668eef08340828f671122225445f883b068e0d2439587769ee71e7438e458f9766163c9b24c478f52311a77acee50e620c6481591e703ee441450ac2a91d160bf43d044f187da024c27881b7094a4242497c7ab0f522f6a2c7cf470b1e24bc85f913929c23dcc77a8a149ee7172436d83ef05ba525c30884b501ae27bc86880949deb17247b986db21ee1eac57b8be11dea2a7a87bcb13156e314c77ac20d051226a42198ef529d601dc25292b921ee432289cd0bf0db61d34771911785ba40562e486db25ea184425a80d7202a27bc868c01b1e1542fe02e86db0df21c7486886f910aa1e7c3b49066925f163c2e48f4700c6007c85f892f1429441636d90d98df24be285fc5c91ee741e43ee492f8a4a3d3c858815f020a3d9c44588951eaa20042cf892f1ee542c685d8a589e9f2c4c162c7ab15ed007e36d8093003e0c64162918b21613d1e86b8bb89ccb0c9430b8289232e0f1437288491f42236c3ad8bd685b31b8c04982d8985f091c5bd4bb780ba41cc9694bb585fa4fe483094488b1f3d442c74bab81b206d2561d05d1cca2baa2c7c58f17a61eac61a4abf8c462afc2bf8ac28b1f163c50acc490b3b1eac5ec458f8b1e53845d58bb30a4a2ed48ff85d5142a2f8425387c10b3a19fc45293db11aa1b748d48a9e942b47fc2ea8525142a129c3d587c10b3a19fc45293db11aa1b748d48ab6976b149421c8bb717c62f845ef8f4f0d0230bc91990bf17692ede02e8bb70cfe1eac6298f470f5a312ca5e871f21a317b45164f598c2e129c292843915ae45048e58891077a4b7a7a3c05d0c2e149437287050e0e469433885d502be1eb452c912d18952ede2928439142a129c30b87c123e62ed42ea88b9117e1b943cf8f55119e1d3c9af86b7077a239a5dac4a7222d2eae5d58bb3987a2ec63d58bd497572eac3f3c6930fcd2eaea7084390df22eac5f18bdf0fe62f5c3d48fa117b52eae36886f91a0e2eaa5d7c6d1175b1be438c4bab88721be43d687ab189631447d092451182224c3ee927c8b1f2ecc5d58baf177210e42928bb1176e129c5d68bb50dfe47fc2c785d51eb12eb621c87f30d022eb43b390d097632eac29286f90b1e49f44458f550f522ec47d08bad0fe62ed48ff8f47157d435e3d58b96a1a3129c21c87c1132a445a85fc6e51f41163e5d5858f0b0a3e845d647e7a8e62dec2bf87e6a0c31cec8cc85a720c142f63ab8615206942ee3d58a3e93ff0a644ff80aca16742cc1ea942ea1671b5425f879d0d95029687489b90e7e0292207c5c500ba0f8c0b7840f21a2043441250ad87ce48da052c5c3097e0294a2685b893a330f44e88c4c881f001419683e302de26e420790f126c11afe2df85e70e7e1ce42da86bf13e142a62df8ef2a14f3b0c3a2509986760cb408a4ec380ba3b0a843c5c11de542163e3886ea1031c249f449f18bce1e7a114c22913e1278e02e89e2a0fb10e45ea507180ba085487286291f89399631489489cc33994730506b8df21b4438e50698be215ea4f8c05d13e2434414a8fbaa0bf1c248fe50578db63bd280bc5e717b50dfe1bf81a1022a405c08c4f5387aa05da75dc05d021a3aea6fac3af07462db26f6d2eb16250db67a9812a86cf0db41b38ded1be910f620b843ca09f1b6c79640b1822202c43a18552a09b44742225037a06e0d7a825c5930202398a824c0790575411e37291a4a073161c79a50378e863402818c5c1220926ce3bf873b1a0101768189259206201749f789b2a0631aa402e86a7136540be0888fe8a0570fb4815502d917e0982815c0930dc60b6a813c103244125fe08883eb28a21d0c1ad40cd81fa536202ec7ab00b9018e36e80cc80bb25fc02e86a900c5407e2298b32a0170f8c16e48258e863eec14f83de824322e44618845104a20ec09050058a5a3b5a7afc5271ebd400e287879ea0031b1c36682ff289d3fbe17e8c549fd703e49b04fe98b9e15627f2c10129b13f8e3b38e4f989e15f2718c3ff0559374e26987109ab3393c718817f1ba521ce03780751ab1169e2d6850d2331141e7d685a710e511d6283847490e713f44394fdf87ca0f6256bc4a715ad3ee627b84d30a2e3ee403f4fdd8dba1c827eaced50aad3f262938bf69f8b1d147ddc53b0a7200a27d6c4fd0a393e96056850f21ad3e7684287a49f37) (q (ReplayFast.packedGroup 6 0x185c3a9858d0d021df447b88ff117621d445088d111d21fa48da924509b63b64a2c86b713d20c9c194820f086e056c27e81c7050a3e3a09dc7a502fa538400f91b70e9604ec5f18ab7177231140ea91fd06ca37d43b49243078214b4a1685e707850f06629876920e605f46248527127a30d41e282dc86cb007c3d28bb923fa46dc6228ab702fa1d2c1b286bf0a5a50b42f383c123fe2db43b4915e86cb007c3d28bb923fa2f8c0ea91b7188a2adc0be874b1892149c1b28c53078224f45b68c350ed20b7483983c5847601dc1e285d524050d9600f91b7188a31242938bb917c61d2c85f92430fce1da4628903516d904eea7087a502fa007c8db85f90e9644ec1b283a7244a0ebc3b48bd7172e490c2c68753027614b480b942d078747fc8af413b97c20a243b4907302fa2f640af8527127a0f0c5e9889905ba08ec03b83c50baa159409d9202878b06c44064365803e46dca70913b0bf21eac5eb8b970b1a1d4c1e286bf202e2f848ff890d0c2e0a245ef84a50d020d9435b43c5803e46dc3d294e10f562f5c3a9858d172e44ec5ec815f0a4e283c1e28be10b160a243b4893d17a61b6c1e188f70efa2c3e33f868127b62f7a1e1c847266a0fc41e1493d927a46a2507c01f236e2f5c5ec8527172e1d2c37c86d1217e490c3f387390ed22f7c3648b4b0c2a0a0c19291ab0e5d26fe3b385f10f4525361f3904c8f4b1e949b2486b82f6438a3d2cb631fd242c400f91b70e9653847a3874b251e1e948db8b0f064225342c68be3156e283c418883d10d63d945dc83f1137e3de461f922d18a13d1e94787a5068a3d1c4a68f4f22764e2c1068831107a21ac4178be307e23de49284e6582223a3c68047a5874e0e8c5f143c5a2760f061e083250bf22f8430b8e650512465c29383c50dca2f64424901710821e941f8882e96c73fa4858801f236e1d2ca709249068a2d8c3b4924d964a467a5b1cb6d0b1a2d8a924c58b29c2007c3a5928f0ed2490c9268f791e8e492499b913b1e9e08347d98837104249445f18c53081648fa928c3230f56142c5ef524d87e249267a3933722763d3c191820d1f6620c442283bf05122882921c6f90da21afc85f82ad0f3e2ed65da8ac2a44b37d45a54fe9a162007c3a583eb05ba3fa22c5d22516950dae0eb858b06d549060af9312a3fb05740af91fd18912b8e1d68ae2a46b22e446793a0a4671b54796522d8a4e526a912c7ab16d9488e2959174a43b1ddc2a9521b82be3b62838c39b0e964aa41d383e3065a3c4c8e18b4b009e042c3b483ff105608f44acd07112b14846887828aa3a737d48e98be2a3fb14b4a1650c9851243226f6d115080907a605a81e8861b37b4186494d929a31128fcc0b703c547de8ca87a08beb17d405f4eab86464e6a754c16323ed36567558ea909a613446ca4ea99d52135c6cb4eab9b323ad426a8eaaa3ef24340bd51e982223b12587cb130b1a2c3a7f4c5cf022202c47f48d0100a647da721c58d188530fe624858d187d26fe29689be814f08340534cf599ea390a1e0c3f3078246344174ded9bda2d2c1d08af69bdb0eac6f651e5a3ca2c4a16cc3ed05b1479e13e827901ba01b28eed09d23b947961068ab6a39f13b41af51bfa12e05d419d910e803f3d4400f519f8b96282a8ccc0d901352ece03c8d6a803f2ecc7a8801e904b0f24561401f803e4d9202ec05d10493f5602e8fd4a32b017495d4fc580ba3f127ddc05d1f751bce02e86f29d1f01747474f0780ba3c1a463c05d118d17be02e85ee8fb301743ec4a2d80ba28b20f9c05d03e50fde02e83f6a25b0174896519380ba4a7a8bac05d26b512ce02e84b2851f0174147514580ba45128b7c05d280d403e02e900ea2c30174a47514d80ba4c5a4a0c05d1281452e02e926c8133017404c50eb80ba524a81ec05d207943a602e933c854b017415249d780ba275a872c05d237d42e602e91f89b3701746cd498380ba260a63fc05d18fd3ade02e8eb69d4301747504b1f80ba2c7a816c05d21c9402e02e92109fe301747f84f0580ba479276ac05d22e9382602e914a93db01744f645a580ba1692662c05d21712f7602e90ea939701744e549b180ba3c1210dc05d043502fe02e80be80530174014477780ba3b522c7c6f9053233120c9d05700ee07540c7401f9ea2163c0c98bdd17c6007c51f89b11b8e2bdc0828e0917ae48cca6c8895107648745a58769260641cc2f38bd90fe21ddc54f4e0980ba371c36d876715d217ac7d08b25101a1be485c83cb1e01371e3a6900a93632f4c21c85930202152c44888bf13622f5c93f8bdf0d0249124d8c7f317be47fc7bc85d507fe279c5a5401f803e26c457b918917b214945e98be322de164c54b8bdf11221854340902c9993099c38e4cc595861e7a1a2c5cb07ce4a3c88e8020832745342c79161032604643d58a591626346c0ea8cc50b920d141f28ab7041a45b483c8c44868b1724589933705ba0d1439a8c4921d2179ca4c4cc5a66e163c2308c3513a233246e38e09076e262e1ff9064868b0b7466283b7260640fc2ea815d0689064e02e9161229a163c2e5916f2312007c3d58b1318a231244e881030c2a14942a4888b26522db43b4898b2279007e02e918907ce0b7400f87310e66064c5929073055a2bac05f83d51e7d462602e85e7218e31fa8b7c05d0b961d948ff898b964a) (ReplayFast.packedGroup 6 0x86e7e0824c8163173c0888e5d0162154c298821aa7d3489488553e78dc63cb29f0c5e71ede1e8a911c74b24454f7e90f827aa79f0edc90f8280a79b05c42f253c79556308c1448ba2921b1eac58145e58b8e14b495085bb0bca24329d1c10100054e3e3a486df1db54df60bd85e708ad4dd6a358500a6df16fc433536995d24b6e37f8a2d0e3d2bb696d8aed074a2c0a9add1930ce9121638084850cf54a6e2f6929b03c5341e81e8d0698d71cfc2f38c6b13e14d5ea1c804103714c2e985827aa6ab1d4c3a893518f56302296bc67f25ad4d0e3d587a915514cf633f907325ad4cd6341906d0f3d092612486d91a0e1c14969867f25d14c7e9fa8ff726331c2c262523196c2045a025c04b009e06e286ec61b2462107c86e53178f522c02989cae925f34b4c976c0bf10cb0c7443252eb95d24b4c974cb35017d4b8e29b929ea5bf19fc57492d7945a3f82969c4030e0e0a2a968c459298d426e2f8909aa5871ddc2a848178dc2205a8bcc3ad0206164c8bc52bb844a38d2959c227042e00a2571c0ef257d1936324864d0e7e2b8a957c61f0c42351a955c3ad255544961f58b068aaf005c22f85572249214e07480eb10a5155e33f93050e92191439f87390aad4ab60849450a5570ebc57d52a5955201e45f552a38d061c6294fc76f263d4a0e63a83caa1bf437c15151258cfe1934323845f12810b2622c9125059135be01489410892453a124c67f049235bc3b4907325061404516871f207a4a6e035885ea52f1da47ba8f3707c14a466108bfb180e308c5f68c110a464a3630c91a4a31f30845fd8a4b180e2aac6118ba31fca1864144918f112144166048c2717de2ff45d2910518254a1e7a08b60a08f19fc7ee86811812309c30b8eeb17fa171c542913324c617542f384cd17de304c7ec8527208d3bae30b8aad149a3f94448887911aa2c8c5f787ef00f210e40e784dd2672129c6094b23a9a21b6c5918eeaa50735bc940c67f24ff43ac2f588caa4f71eac5ef4c6d8b1a164c636526da3c2010404d809d12862c5c00d8682a4d74784934c041094531be2c9858d18dd144e28994bca4cb094c24f4d6f9ade2b6a931c6db0b9a4d64226949d286e13cc3dc8942a4c353449ac8b238dca2c8a92aca2d0e4135be34082490f5235ba717cf411c5d4946516827aa493110c6cd52458cfe1b742d28720a4874a842869224a4834fe43655229a062511495052258a5a1704900c86701d616ea89dd13b072947f695f943b094547963bb8744a37f1b4437b8718a3571d2c3a251978e9614b43a2517588aa128c0218554a2cb100c05f515f8f221c6a29dc04905b514e629c853b098e05cc2dc50aba87a42aa852c333214944ee1958381025603a41ad51058ea63d627f8d04d1fe142fe39f86251a8e154a7ecc67f017e3f6438f4d478226351a463c5cf0e7e231c2a950b186664adc852d16505cd41ee33d86750a224e8a241c4e9090613ba838c6db13c2036425a504da8b6154a465d2ad1196182281ac67f0db64bd43ec93c2849309243b8801ea02f1e3c38d45578de6155a7a3c05326ad09267a386ff04912c762c9858d16393f7618c8fdc9fd3172c5ee86109e9f1c0423f867a9e8f091c3b6867f0dfe47fc7bc84030cea19ec3128511090e3a3e58b80be829b14b40a64e1b8dfe3de42018b17048a02fa6fac0eb02f137b623d827c9bcf49047db4d47821600a21f0c33307fe0e64a1e812b07c2008c9144c3f8f5630825f1c33307ce40fc1ff816da87a0e6207dc16d01f52d8e2e7867f16c505363a5814d20512d8e5b188c721f525663b483ff12b220aa386d1931f8911ee122847b048e1db4034806b1d420e441ca840320b5091623f870d04892ed60748394930f261c8bd4b63848e4da2587c3e527992b8e3c7855095670e9c5714a0f8a6a45d24bec0eb022d25367478552927b14949e58fb6926f1b6c77144f18ba213c233ec67d2149243649b8c7487830c9414483c091331be47454875a3060a9a429c2e70731203696083988fe350fc7ea47e98df21b445da82ac8f4b0fcc882458ba3fe37b47bc45019ea2007a271c5f708ad136e2528852878b0a2483d43c38a4e24f21e0c4a70a4e057c97485a2864f221c19343298a221402193c74b0b9e25320c9c521282d056e2f687f0803f007c9b2413b8d7e179c1b4401f803e46dc2e387a50e9653840ad933702763b9c1938be3156e479458981d501fe0d2441b8839117e1ffc0c7944700f230d40c9843324be459c33f8bad18a50c9e3d58bd7153e2bdc2c68753041a03fc1a4883b12021df434083268277056c99b87a5003e04ec5f18b131772075407f91fd1c3504ee09d86dd02b64cdca70801f236e1e943d58bd7172e2bdc2c6875301fe2c3c6df415ba9c2007c8db85c70f4a1d2c031813b07c6371c407911d02b62f8ca2381d51de6314c61a8c4507c605f46248527094e0d940ae903f0652048c5b64365a402168a194c32d07c623640978027099635242578de682b705f40ad83af20e1056e8db85c700c605f46e3913b0e960f8c88e85f90f562f4c5f0807902b614b480b942d015247fc981890d02ba50f404e8bdf1566129478684e31a8e351434089e90cae353412f8d3e82b744ec0ad876907fe4c0c81f91bf0515056e5f08bd917a62f5c4be898116962acc0ad832793062f7a0adc527094e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb422291810e321424827838302ea1e3c1765047a3264792815c21504460d5490e499d87d626724a6c11112993fae3ce910e9fd318440de4db9824636e47b24fc99f922fd27a7c4550886351c3bb8d009e0b12043b5852b0f6643fa775c78f0e8a2d847f54c218482308272ec43309e113662ca84d89c67173c8614e0b864a51fa63cc57514c131be8c9919690230e9c4084c6d825a50ac2988d0098632a548918c3127d2110c2634c3f804a131a610c295040d205e229881697df11342e686e31086032c2988c7909e52e963b88b818f56223a505c45326d5227622a804f0ab10ae676882d281cf039c15c80b724890ae6073867f05721b749bc42b98572039a2abc3190dba0fa46f88ed1043a4c2a227c291017d0b161e585b885731b7433f85a5207a1c6a073c0e705720b142e7867f14161c1c18a871e858b0b1415c80e70aae3c12073c2b901ce0b1433f87ed089e3c123f6d1b7150a4a6c89947bf87064602397c0ff269919c603c815f22ad0ae633f82c50572113e36c93791f824bb221ac619094e0f12166c6d90ade113c3ef89e1059a187c23b42b981ce1fb47829281206a0ae421a8c3f049219fc3d58bfb180e2d5c6118a5f02461864581832d025e19c437286510e3e38cc07e800504c6470a338cbed2312304461184a717f6276c1f392910ce217540ae89cb11b2382c01384ca886b1a04637802085732e046368e5d04920c343d58c2117f64f1c6038b5717da2e8c6118aab0246148c19286192396239c39788ed078a10d441088d50f7e227426a82b90d660ddc7948d5a97031a046378bef0d02092418687ab18122d645d28c2717022ff269fc5f108ad1fb607382c51e0a4a047a78fe924da3bac3d5824917da301c5ab8bfb18422aac52580790246040452f8e3300062c0c32a84ed28560cb41f187ed1a7d3bae07392810cfe1a043d58c09184e3bac5fe4fe98cfe1b6c4f08f93a6f228b27a7cf052502039c7a78c6d0d0231ba7a7cf4f01ce3c1412492810f563e4c6038b5717f63084525918f024604043288e329f270b1407392810d02411c88291f926713d6e7d090651196403a7a7c0e7058a3c1433f86db0b9253449bc90790dca1eac823918e9cbb09241d38e5d0d020ebc5ab4f0581ce1eac3d48adb0d02306a186c7510619155e36c85cf27ba114c2ab873f255a2502764c741065e0cc478287729d2714948d74e5d84920e9c1d78b589a3f1b6c82985cd089a4d642798c6ba86e3d6a5efc33b07c6089446c80eb00092bbe57783a1074a2c12577cb5907562bba5e1c33b1f252ec608f835a96d7173c466497f82220fac4bf8a9386b6254e22a84431d6d23363b584810a561ecc87d47039526088c10a88cc8e0314cc58a895281cf039c5b582c50cfe1c0c7f4870108fe1c7c5c1cec909412e062918617064a47325b5c0e7049211143d84b65804a2c8629a8ac095671d0c1988ac095270fac83f8361021a3ada466c3eb1d763adc1ad40e781ce0b14124867f27b61e444668a930dfe2c5c33f8765164a02fc38f82571e9d2a4e12487b0919b1bfc58b87650f620cb45928f13238602fc798886307051ec6a0e8f788f4f0e9c1d78a288a0f034c28347758a46471a284c76b0902495c46c909d0f4e425c2bc443b8a12233220dc2f70e3d0dd6027802886e716345e142bb865e473a073d46b1642039c1248a9281cf1dd4559864f058a09243b8867f16ca1d541d0832127b63de43c783f1159e2d6c3d587a915b647ec5f58aa9041a4e2c30b80791702455443d8831083610ec40f883d25720aec1b98375050e0b7c07387b096cb09245678b5f8f5652da5add1ff284614ac296847f0bed1dd63ba82490ee22b3c97847758eea2c861248acf25cd1dd6124877515272b3c98e477595660b1412487710cfe1dd41d09427106220f43b293db0dfe3de48ff878f162e0fc41b98233159e3d3c33a867b145a02fc39f862709022664a338401046217dc00b88668eeb2acc1248acf15261dd408287ab16b62d5c5908b4c95271ea45494acf9ef2260ca0e4ab38cfe2b3a378c73f24010b16162867f0a0224bc11286f10e724cf21e2c32507892a3611289d70de21d041174a2b87d21b746f8821d06323b4434dd3df05b50c363a9875517050b2603c93a2858b0b1434d82c90b9e0c341f68bb0861b1dc412482c90d361404186867f0e961b649da930526ea24bc8db83b709161eac54f8be117be2e5c4ec8fc105120a9c1268e9285930b242f2cd2f0a010b263d58be10f5642ec54f850105921794497867f0d36171c51587ab0db2155c04e83a1260a09243b88079151a132c1db94cd17b12a3636c85c70aae19fc4ec930500524f341f7940e94571eac5e945e585921a6c280867f0db24c14124877116d62a345158b5f25ba276403c809d005231ac55980ff000603ac2f28b650996129c1db8d9698d7092481542c98d36140436c867f05912fbe3d58bee944316fc635469b8d361b7433f924e8d370b1434d8a21088a0f9c2e58bb1a38a1402510cbb126ea49ec3b893eb074214043d58a3f1442509c30c88312652148c96f8bd68d371dd4162892f21a209243b8830d17620924280867f206a172c72e83210f562e5c081869b1a3e10cc5ec914f18d71ce463550d197624fac280892f07de435c3d58a3f238a43442df8bd8a7d7092472ec7ab1695) (ReplayFast.packedGroup 6 0x44c04e86a91b5a1ea4952931c8a530bb401f83e9043a14a41cd93871d7e044c18680cc8a531d5401f85290acb46dc56d452981ce1df447e83e906321b749a393d088db1aa42ab430d8e7a2acc23c8eb681631d5407388f30efa23dc41980b1061a1eac5fd8aa327162bea186c0b111e600fc3d580e70eaa1df447b8833061a2c0c8dd80fd23722b6a186c0e70eaa1df447b883311761dc48f984331a460c3498b938b237603fc504430d9a4614ac419945101fa46ec97240b181621eac114d18f17a902c63d580e711e61dc41db803f0162221c52a875511e61df447b883311761dc423691b5041208a4186446d96060e7c525430d94aa23dc45d8771076e46d410480cc84530c6436e8693279e0b6a066c3190dba46ba058c0e7046900fe0589323016211bc236822901ce0bb418680b1074e1df447b888d007e02ec3d582251fca293c5f083eb1d9203341af446f8f56302a114c46d05da0c3405883a7007e08a405d87ab01ce0e9c3be88f7111a309c6058c230c2a3f942918a4f0cce00845d3422988da0874176830d016200fc073877d0f5623d444b88f7111a0c345ff8ab5184e302c61186151fca148c52786670aca2e9c2ea8005045203f47b38c1488db02c401f9323100e23cc073875506421df447b87ab22ad02c63d580b0886f04040818a1a86ef1a8c112856e85eb0bd4126420f97be0a92058c0b1169602c43b891d301622f5c073920b0efa23dc44680b1007e19345ea8f3508661404105c2250cb102c63d4920b007e039c0588b4f16a22d54567918f0d522a2c105877d073623cc1078b570db208941bb856913b215bc78991e10f4e238c5a68e651685083e5ac8b510fe610e42198b4d0db6415c5bf856918d5082e47b888d1e6a3f948f6843314522b841bb87ed16ad02c61d380e70ee202c417686990dd102c6073920b0efa23dc468883311761ea401f80b117ea302460286190d52463c1058afd0ace2f9c1308c0710ca1b641128377123246142b482a511c62f7c5cb420b86424eba058c0e724161df447a8897107a23f446288f711a222ec3d4803f0ee202c410588f7111a3cd421986a9041e0dde36c8ee8841f4e5c47a88970246356c23688f7111a3f9435494d901fa3cd4219852311d2199c18f820f06b60d7c134849c841f0fac1f18a3684172ff4978861908de1aa48c78aa304162fec36c9469054a27643728bdf0d660a245cd420ba31e2a8c3548bfd0c32048c8da91f30416290c5918be524da01e40978d4c8417083c1058123131226143a683eb068a0b745cd8be5064a0a2421b83770d663ca429440b181ce1dc41db86a9016119363b883b70c99204611789d68fdb0fac85f464d825e20422b4c74d2249159e36d8ee3164502c6091812f1c0d00fe07387ab007e2ad45f086a9025e383201fc7a90f56441401f839b11e60e9c5aa8b4b12fe1fb201fc7ab01ce00fc058869f0c9a2d2a058c03f01ce44143d587710ace1b6434f89d90ad2116468f80b1145647849b2880f07c60a9c54f4b97954a2f9c5228e6517392a7e54f8bd3147e2e5c732c0790512363268fc0e7007e1dc434f86e9876e3af22b4c30d0f561df42b3869f0db23ba42b446598d3e4daa2b4c8f710661a7c9b58209267e2bda2b3c6a30c9900fe0739105061a1df447b88bb0f521eac01f8b5516ae47cc21986e9169500fe0739105007e1402294c1231b72159c2b485290a4e07349c485dc807f0c343be803f0cb239943f6c6a90fd91ba6894852f135e41b454246598ee20edc11ac6a91d7900fe47e88c511ee234441988bb0f521eac186877115b630144cb899318361aa48da861723e6048c2378235007e49842198beb086e1ba498e81e7073e4b9432c8aa9041601e49368d6d1a9a07440e9812d01c63e3a374c5cf205e43b4580464d88a6128c32682691d791b9e3548d1e8cb31aa4930855688df1864373846f0cb108d630c86e90469086e10d91e6a35f0b4c16d8ed1286143b647b883311ea43b49945193a1ea4abc9374fad8dba0fa44074a7194e2075497b8c1882b7179c0ad40d381a63eb2627cc4f13ed001e27d8006885b1434216505181a241420efc0d103bd3d3e39e8f4e94171a745054ae38a9a2b8a8c7c6a91fb90e7e1cf91bc93ff0f944ff490b804a242a439c07110e53fbe1e88fee98830e1462047618d3e5372336c7610cd9101e02d840682a7031c0a9468586564f4a00ac047002900360e0800c800f0704003442d885a1a126c3c6d71b0d462606b9460a0a313e482841df8382077a577caef2809455e91d8bfea29f50ac8ee4a7194960774538510585da1dc41db88f301ce1a4c75e50bf91ee42fc47a50d780a24152868c59317a9430e3469370a17f185c29193d527513b7636e880e85db51bc17646798dc6022c76e443188621cec33c50bb8482081a823d225098e047c9214f4f8e864f84a164c839fa62d6e02884688ed71d9482342ed85da08949b642ed8ed60bb24f3c6ff26b51dae19583b10eda091c1ca86930dfe47fc969867b254e144483d8b1720b514267a7912885db2b3c17687b1088a14243b891ff0baa1ea43d5931d25e230144f38b548a131a4c9b442ed85da1a4c073812f0a121ea43d58c0516aa048c70645098eca1a4c3a68fcf16b61ec419693db19061d143c790be85db14ac3b586930e9a1bfc80e87b107c6)) (q (ReplayFast.packedGroup 6 0x2fca590c0b504991f4e24487d3223602f4920495d8da225743634a7794ca2f045638c5718e62d0c03c815f1a7127a601284791641180e3b3870b0c051fbe56f8a7f195a325464387ef18d11ac64f48a770d61126e132885e84db1264136849a9a2f110c23c849e9a0b420c2be4cfb804a4b8a679cfff0af533ae7ff934f025133a64a0874499cb33ac01284ca8273345c0a281391b6933766798ce9030a3372507cd89141e00a2635cdd51b9e373231acd4b0c6a35aa324c64904ea188430f8eba984f25047c84c0989924d2c8374c039a0a33ea5a6d04f08c91416091850482ab3adc5a6413f827e3a0c0a08df8827f055409f8dfa81871bac7e680c31b312fe65fc86530caa3aca5fcce7d0ca23a225f7d0f721552fa676186c897c30144918446780a2119a5efd03d0e3d2f6e72a8d7b056239d25e9c0250036045a5d8d05506c12e5e3a6832d1f892dfe195876d22752d7e8f591b496b300bc0168002969b351c1ad4b4b82462e425a1cc7102462df23e4c7c9188a296461e8c4b16da075c8eb8101145d1d7e1448ac68457443411590d706c11a3e3af83b50d1d2c8e5168c3a956b439c3084ab38bd644f254fc9411d42338a546c5311d5106c69e181b1148d16162c28bfa951716345f345858b0a301a4f8c7690b7e29242f389f11f12143c2638a61004a05ca524c3ff1a39291e25a92f4817714b405d84210b751a6e36e869a8ea31d443a98c089467091c34c8dec8d370c6412386930d3528ae3b4824723fe1bfc349907a94532fac21c8bf8904716542c98bf8812f208c43a403f807e025c499430386061e824edc1050691275e2e6874b10252736299876720d126162c281b2929b1b7469a48f39ece49f407e8e5c91d3424c5d848b18b9241e243ac7671a7d219652a904e90871d2458347ed8b4a1c723dfc6a926c91ef652a940e8f4f2f9493e8be88eab1694a3d80be8e4f4f0c7bd90568dd31cf47458fef0f4119360ad92f48acf28b438e44eb9e9e1d12237d437093511b64ed8fc888331d047c84407816e1aa442f43a7a246210c9ac873b0a5e3c2c51942358a42476a065c38307bd02ee29690d3254102ce2e380cb2246210c226852f150a18447c28f0b09d500ee059803b0b2602ec11a803b0b2a1eac05991b7183908d601d858d08de02ce059803b0b2608d43d58b4e846b00ec2ca858d01661eac5a891b716a902ce3d580b30076164c2ca872717f102ce3d58235007616542c68407074e46dc5eb8453016644a21d3c0e715522f6c602841920a6173c2e08beb1492303c03c84a70d3a4f74574926b25aa36a211ac7ab007616341d3840701ce08d48998a8508da178c26691f903c6331406d91b70e9629145528c6d0bce445c60184c917ce129c03c8d4902823392236d1b715fa2a944e68c06846b00ec280858d0b2a0e9c3a5840701ce2aa456d8c050ece2ba4295905317d622c460784c9094e08d40f389cd1602159c1f1846c8acf2aa45d0887505121aa4751446da0a622c42958ae90ece159c59280bf21fe28b403591e101c108d655484451c6608d49cd8b00880f34bc2368407007614042948ba488db101c7d6864c880f00ec2c9877125e21eac01d85950b1a19342038c0517b6414c36e8d3508d9193601d864d0dd21eac393c77121a214a444746e98f5619342e3803b0b1a129437086e920f22f5a374c69d29a9193601d85930ee24bc401d85950b1a1dc41db88f3080e1eac0738c0517b62fbc5f588b115d2303c26484a70d523ae22f1c5cf1299101e3d5803b0ee2164c2ca8887080d08d6190823488333014a698bda880f223c4a28bf886370d0c393877c860b3c2c1e54285821e04244a0403f8dba02d418d8c5505a500ee142803b007e1eac2948b4a850f1eac5ab428580762d7a107c4170831074e7a092fc80771eac01d41d1844a3e4430f86d90d3e27647748dc7041e4d4c002403b807600fc3b891fb0a522f82058d287022d00ee3d585e3060a02c4112865908663e44697875500761a7c01f80e703a210cc7d086e503a623dc3be839b1e26349a0e9c613111a234459186b11442074c2a5927d0202291a0e9cbe5094e2fda0e8c7550ee24bc498e8101074e1ef42a5403b85da34bc1128f910d3e1b644ec8659007e4b743d49193013a282c30f86d901ce2ba48db8c4f220e079c98e90df15522fac03c89411a8e35dc6b68d8d1b52368c07180030076074c0e88285050e101a2f1c0b10db21a7c54683058ee202c434f80e711e61ba211ac32515e502c60588235060a039c3aa83a70efa23dc44687ab14961ea4a6b8c1921523042182c0b1007e039c3d58755074e0c122b7c5010a5317ac57486a91eb50c160d985010d521ea493f86a915d22fac51689e0846b02c401f8235126e14a45748adb20ca3e842f58305225914a61d3875501ce06cc3d589450f522faa11ac8f30ee20edc07382350a0112968c78500816300fc05885290ade1eac3aa80e70ee22fec55183a70efa23dc45d88d1236a08249788fa10dca4e844f48283051212945cd85e307c60cb4010800507be3b5c2b3456f8f5614a405882ed0eaa039c5fd83a70efa2f5447e821d07d20c646f886dd0d523b449e8827904f61b946c0452981621eac29445678ece1d3419687be8a530e9c2948755007e039c280877d11ee22ec2b28e3320a647cc2198d2321fe) (q (ReplayFast.packedGroup 6 0x2d746158bf3181a305c03c8123094e35226fec69f22111c5e3b3874d0e2e04a419881d2965f3b7c7c187a08a0b35d46d7850489c72cbc2714d99825a1a32691ca511752305c6008dfd183d34565e58b8f10e2323a674d37d2859098630a852504c12f865588a9d1532285c33b8ad08d971b24365862909891c5e29b856d1f621e8a351c07903aa34ea346c1bd1b65153601483f701d215ea0a7c14f047a00ec224c6d721b10bb66c3804905c107c636b8d3f0d9a1b2400d931882f310143d0414f82f2053c34682ec829f05e41058179044a348c1d88771049236642a68f1306561da47cb8117889208941d890f900a20cac3b4919306ee41fc3a68be1022e18f48f386a3044a464c1bb84cf0c5e1f747398ea503e2053c12c921f1d4e33e46d6414f9d7a08941408d1521ce053c729454d82f2153410546a38e7e4a7a2a6cd23065605e495d874d0ed23f4c11283b121f201446cc8f131f2e41fc3c9879104921534231923112fa1a8c2178ce91b6a1c5a674cf93050115363a68051021615346744d9982f208947024d2382f208945f4ce050075123e7e9927482f305e466482ec82f32fa40bc8fad1d2d05e67e48be91f5a05e42478d231ab31734a0a876f0db60cac3a692d315d232f4717904f253a02fc51684ef216e1ee40428447005240b47cd4d2382f21b6c771848f02f23f245f48fad17d71dbc36d832b0e9a2ba471786850f26336c94e84830ce31b6c7638f4a8ad31d34089810b1fc9123e28081791f922fa41958fad0e9a1aa436d9379220a44320bccfad17d2123c0bc8fc9282a32f43a68e2f02e62ba426491b70ee219c49a285688ce33eb45f4848f02f21d347e48e2f282a05cc65e8ae9099246dc3b890f928e215a63d487ab263a47ec5f58ba1155219c4607417997d21d347d6832b1f92443411f87691f2e123ca0a82490ad2088c12a902f0eee1d147a081790e2e348c28047178f561ea43b8931d23f62e845549191181d15a65f4874d1f5a0cac7e4910d047e1da424790f91c6a1e4c6cc448f9f922fa41249125091e3b1407e8d590ad217ac38b4d59a2761dc43d487ab23f64bc46f48beb0c2e398a247d1091f922fa4124848f0e9a449471781730ed2088c10a832b1f5a045c342879320f2356289dc7ab104535663b881e70f524c743d58de9228a28a46ac512597d21da42478223042a3f241958fad0e9a44248928ec5020e44346418d7704a6127a892d1091f922fa42478fad0ed2088c195874d016244347b6824f849e3ea288dc7710f521eac9788de9180a28a43f9c7f3183544363b487e51e82261a247cbe91c6a1e44969848f15d24424974448f8e9a2fa41958fad21f21da4641907f1f92442427680b117a6005c021862d0e8a14f4431848f093f127c28051098d521402883c62d251144163548f4b04b2217a876d0e50aa1435e38e825b21113f2636886f90f0e3eb45f48e9706561d3487c907f21ae044c0858fc8a1af1da437c879f25a61b4427682a120ba14342b34be980761be4368878700761b4437c8fad0e9a3c4c848835d20fe0d643c990d70226042c5f48ec30d8e43b487b84b90acd43de36886f90e3a0c54904802720d143b636886f90226042c76186c70982159a86bc4ed00761be4868906f21a71b4437c8f8f0e3a1ce49048aeaa1a31b4437c91410be6159a85fd093007542ae37c8786a1271be43688786a0df3e24280506992923e7224bc4970aa1366608581130e9a00a47e98d9884871da42018243072141563c990fa9fcb3f94014502f8b8214b48cb902f22124802817d19720623d048a24fe5888e484c85b4fc98ed23b0c3a29475047e1dda4accf1307c60cac3a689589f5b0ec467e803a997b170465e47e98df21d9c63087e89f1f1be43f4c7e90f3d3e2635494d09ecf1be43688ae90acd3d6e3548718949b304c5fe94d7149919ce08681071d860d54196874d0eca1c243d790832592097c3394f4f8b262fea788c6f90da233f47884f298df21b44788c7871e253ba613582631fe933f636886f919fa2eba764c6290eca1c2484192c904aa19ca02ed0c702de01743a24eb984d609445bd41dd83ba07545394d399a7239740ee8a729d671aa438f8d81094218242888a2c9d53040450b45798af21f72751c5c71b453a2e06582051ccb0e0c46c4e5d9a722942719c6db089a504231ac635156138366298c35094e3122130c439259e0982703cbcd172220bc6484c218c4e30826fdc101158d34263c787910aa61d0c1af4cf588a252fa3d7c7af1d7533c62218d468f5f188c3d74c03a236409436347af84821eba4aecc8119322f3453c9393184918d631a8d09056633d209cc139180633c23e9d11b0fa6009c4ae4ded84ca40426eac2251f221d041ae4dcf86ba0cbc17a421b8d3e276410d446797a6119a6e6cab51fd9371e0238b3500d936d60358da383c618426ccc11325851a36112868d256136365e6828915b136267979433245135366a68bbc9aef420c788937e9ab702fc516806b050114165ae8ab10a0a30326a6cbf316e62aec9338c689a971a4c354821d01991d7e643875f17812576314895c886318942184d3fa9820b4a664c693237d0bd614082f504f91e1e664871888d716dc2de878f08d61e1a69cc1d703aa307a691c7770a11347e35483190dba4c3268eca5d16872ef45b98c5b0cee) (ReplayFast.packedGroup 6 0x55c0f58111069a03f41da814f227207441a287dd1d661c1c8cf41d19902318c6488cad1956326425391ad0c32224444588d51eaa1adc543935e835b055c09c81eb02220d546fe92b103a1055e09c81eb06aa0fac0ab8159863206b20abc13903d6044407e83b1076a053c0ac81bd02ae17140ed8a7506e22d746148c0d18022ea423483250eb218543ba43719cbe31f421c854b11161eb441e8d1483b70fac8e24157876a04e40f5811102b206f40a780fd07620e6c0ed8cfd02ad076e09c81eb069a0d546fe86d91021056609c81eb0762056499c85e70322398c22b4159876204e41f585cb03d6044407e8dfd076a0e6c0a78baf238a055c3ee867703c218242f6863110bd055e21a8649177e1514448888b112a235441e8845112e1fac6a686af02ae10347038159105e325464491a9159905665e78bc5178e2f440ed87590246129c6dc815906e24a2c35846af96922e4454c8b8923522e520abc1571696048c64a8c89159a46a45e2464996fa31cc6388c8519022f043248b71064a42f233bc5cb1fd110d65588b5d18522fcc5d4846d182e30ac3ac84348c932df46438ac724ce2f02234cc0d235a30020f5c13907d637f40f5821d000a0d7c181c3190dba37c47fa8fc118a907ae09c83030b8a0fac1d8846923ba0ed4324822504d20d2c07d85e31b3207ac20385008c9304e418185c507d60ec42348dfd06be1cf4197935710c605249284469860604e41f583b108d200141a9835e88d304e418185e71bfa098c4e5871e86a7179c58a87430e7a33a2181c469029e0ed41128209060637f453a8353037a2ebc2848557a62210e497845099a1a4bc44d491fa89c718e48b38615195d11a61da814f060604e41f583b1000a0d7c39e832f066204b42f181bd2122138c15384688a0b1d6430a8523239911a66d9826f0082141222dcd751b5d0c0e09c83eb1bfa172c181832d000a0854131913911c61c7c8b583d886a7178c09c430382720fac2e58dfd06060854112822304d24d840bd80250a1211a4351430382720fac2e58dfd06be0cc40bd8c8b21c6010432486a2827304e4126cdfd0762155a0a4c24d0d5e0c0a09ccdfd027205241aa8353069a19dc22d82bb17a62d6c5d788d912fa010c351c4a30a01116e22d814902720ec46fe8ea7210e053c1d883b528561afc35185008d7f079c5588a5116ba33745f946a383ce367c988942b1b5e1fc40358631a07a360222dc67702920d341a983551bfa116c15d8baf1cc9116e6fe814906aa0d4c1a686770762032c768845b2856053c1da81391d4e2ebc7328027099614048998d4903ba36bc6cf93110d4601e454680790fe235a46b58d3b092618c42b08d668d4729e456c8b4b0d45116e06591f900620f6c4f6845b04f519de1d8814928560d4c1aa814f076a04e46fe8ea70e9a19dc53b8bd30d7e2d6c61f4a778b8214b4912911d208e108453b8c3f94ea4c440f38c3f156229445ae8cdd981a397403c8e66987f367c0ee8daf00f22a366b68d650c66357a53bc11f285919de1d88149285603f409c8dfd1d4e0ed40a78df5175e0f0433b8be11a3a2a3453b8bc3977e10e42a4888b107a3b7c0ea91e2951b053c1d883b51bfa3a9c09c814901fa37d45d783c117c21334537cd1d03ce367c0ee80791a9e34343d6815f179513362e384cd0c211fc60ea80791a7633840a08d6a899b133406d8ea2899b3aa4280414982720ec46fe8ea7076a1d340a483e3065a00145f7826904c63ba409984cd178642a40f38d98899b3cc40ba8ed71e823fcc3a284cd1b66128c3ee44cd899a43341ec87990e3d04ce1f1832d000a3cc410a826904462fbc885815d076a0ec40a78175004a132c6a4850903ce07743f88a8d026601e451a8a6d14e63cf45374a8d98be2dcc62c8f3d18b51fc654c8acd15a23cf456a45098eee171c28487f08293053c1da8139076237f475381490fde1afc0de81e714c30b2472f8d9f03ba35ac6de80791bf51afe35f8539a672179c2df91f90a7229842da8c3f02e51fbe5d787ef14fe2a3453247ef8592075447d87ef18e62b1c62b8bc116e2129c0af807906c92d0e39c8aea951b23ec51a8a7d14ba29e45368a3d14de1d642c38f5891f704040018be100f22d0a0a4c3b1025e053c1d883b51c8233f46fe8ea7029209a488581e707820774103cd9f1b6634f467688fb19b9052688581e7076a05243c9835f0e8615544a98d08829315640a783b1076a33f41e08d9f03ce3cbc684855312a61cec59784550aa61cfc3bb8a8d040e052412e8d3d19bd04ce0018ce1026634ea684ce611a12371c6d94e419d2e3902754c4071d450f065588a5116ba2fcc6068ba9182e0f046154e41827240dc2e387911b9a140209ccdfd044a1b6432c8fc102720d4c8e2854f276638ee9bc92ec82730ec41128f911bfa04bc3a08ea7076a053c002835f0f263b8c9588f910c421b647e082a30cb20b2409c81bd03ce07746de8d6b1c7639043af82b11d5104e636c873920e63e0c7cd92d702713e6e6da8dc69f071f6422b4ee3a4e63e42164cab114a22fcc1648c0096972d2c648467794f230945c88c990cee2f3276fca3514da21c451e4ec7800a2f0c8164ebda91230a2753d34523321ee404d809d04f602d400c824c9d2f171c81541ad80c61b740d682da9cc71ceca164e539a0a34a26a4cab114a2)))) (q (q (ReplayFast.packedGroup 6 0xb4628086a90e9a02c4276822300860bd215ec03f04ba2ba402082bd1eda28b428086a91f510af601f874d0fd2097402085010d521d9c3a682bd04460c340e9902d21062d9215ec35d1b9e01a4186424d807e09745748041236e0934a3881e7057a0cac1218a2d017e140403580e0857b093401f811302160974295876700821404560830d08f240b43548ae906b209d63c89254849b00fc12e8041049a140212ec767008208946ea820b0db21a7c7c88051084a2cd47e089d90bea1532126c52b21f615543c98a9283b70a4c0ccc405055904e63548bae824b155c066c4e311824bc44498f35294d025e6c68cac807f04e43a68097007e0334195876903322f4c27689f103ce010443184c703b6443405880170086093478e812483b7089495d8f910f261bc20ccd0472426489209cc03f012e03343b4832b00821d3487c8f6d042a089411187931f8a10bc7a08172819b010477881990082053c09c81db037a097410e83e9019909760f3942b28e2093e98886bf1b5e367c0ee8bb283b7066401f80970a5a411c08581130b82489401390ec8333010477880411d7e00fc0a7813903ce442c0de8a610f72027400b8d98827300fc04b8538807f01047788139007e1da404b80410656090c3a6819909da2f4c78187450c5a4aec3c8869f166a4de405f4199829e025c01f823d027251c43b4804106563e5c0cc81e70e9a042c08987e5047e35dc6a392131fa6093478e824f1cc2076c0928ab104a609646ba424f8d52250c035825304b240f48af8e34849b1da4095839283b707747308e4d1ca235ac26a8e5e8273010401f832b0ed206640f380970e9a43e4112910d04a604d41c3828b261e1e8a01fc199012e010409c803f1de203f40a781bd03b629d41b8825c83b737d407e8041029e076c126403f8272066404b80411de2044c020814f049e08741f49387065e00fa127cdf501fa0936a3883c114de2f8209cc199012e01041268ef100823afc0a783c11baa04e432481011b3d09360208199012e3bc40208ebf03ce053c1e08daf1b3e077472f8079049a4d148e48d631ac20e8c5ca8289169109361ae83610e86502a0ccc19900823bc20ccc24d0332025c020874d04ea0cac3b4910d047e093c5e99106849f1d3413a832b0082025c0cc910d21f23db412a824e84eb053c1268199012e010413a80fd027208741f48bb1054b012416a413982720f045f08d1d1786192213ac14f033209340208ebf0a021aa493687ee849b0664266422b8f2e1c72100cea900d63a8a0ccc041044a066434f8dd50db219647a693b30f2637320edc3e90455066611280411baa4abc7c84159a63e10847fb4097812e0cac020815906a20d3c0cc80cd9a3e03320ccd091012d056604b80411d7e424204bd093012e01041ac879321a1025e02093870e9a025c0ac84ed21a5056684980970216044c7618041270e0d643c886f915d643dc3634157a6321b3209ccc9112ba161c64040978082424c1ae40418e9a0ec409c8767008208741f48157065a00147ff8097057a056475d83f71a0905663b3829507be0f640cc840105a2095c18b85a5245617d42c04157808237f41818097008208741f4815906bd025e1268041876204e43b3874d00820f8c19680970be214cc0ab9181213a3c6a0abc13918c2025e020832d07c604e43a6809702ae25bc0e8ce8b25de06b62768e6482af37f45d7409780820cb41f181390e9a001411281571e62074c04b8175205a3e8483285eb12124d741a0860c82af01047748004812f111479881d302e901061d881390ece1d340d68041069a043408380970be214cc756870125fa3b0c4cc40978e9a0ec409c876700820d340e881db1906055c6fe83b5029e2ba43f48b2f0992097404b820124d238e212ecc2516ba30a45f98c011752305c60f84390c2a1d6419285250b22472a100c13907622ba43a687e9035a0104083817b0ece076c38b834d03a204341aa81571bfa097439f8d051d7628b4100827b287251743904097812e1eb499d425d8fd21d9c5978c8325fa0fdc915825d0d45025e9888d0d25e247ec6f487ad0aae129c56b8617194e2e3c5e58e99077a34ca020c1ad076204e404b81db076204e43b3874d0fd21c5c020834b03a640b40f5c5351a09074e29b81d280830ec43a681390fd2076c38b81ad07d61d9c6fe835f0e860cbc198814902f607ac020827b062a0c748a841eb835e322c22b878f0fb1076e0d683b11bfa04e411281db020e043461341db87d609d41af87410662191c3c7809710d507462f181ad82ae0ec409c87671bfa0ed40a7874d1d4e07440d68ae90fd221d40ed835509da02c40a4804324a1076e16492f10f5a23ec53941ad83a20ec46fe81390ece1d342958ae9175e1c5c0d68355069a042c08992fd03b634140148a2d040209ec0358bde83b714ac97e87671ca506b60e881390e9a37f45d7852b035a0854134834b25fa18b468b8500835b074409c81ad0a02254c87f41d19bfa04e40e883b10db208947c88fc10cb21cfc36c8ae903b604a41528fe283b74bb479941d1844a3e443a0873f0cb20ec43b38a0b189e1ecc11281ada0aa0d7a0abc3b11a4e04e609c83eb03d60d540ac81ad0272055c6fe8baf088906b60ab81390e9a172c773813902ae06b42f3840f218e41cc55e41ad835a1d3409c83eb0b96) (q (ReplayFast.packedGroup 6 0x23a42dd4041808200fc0d68a2b23fe09142fb41ad8082162c01f4041808200fc3b6832b0136091c07dc3911bde2dfa058c70928fa4d8c14984048137026c49b80b0819b402443840b1876200fc0d6809b07d600fc1d880b1043a081c1af40b1819a026c1f5803f07621d943a680b10b8a453c105835f01f60854111870c8163053c066809b07d600fc1d8876503ba06f405881f114ea082c1af82091d7214240d884391cbd082e1d8809b007e081e259811e83e30fac01f874d044a4c2430d90c3045e3bac24741dd8bc6026a0d8cb5d17e630345d48c171856223c600875b1eb106b63a0811f8eca1a4c7bc86ff09be19d208bc04d2531026e01f83b10eca053c06681e70d2647fc7bc86ff09be19d433d840516f641ec39f862508fe02d418a894d1f1231d42fb809b202e4fa408f823d059103361d88041959e00fe7ab803f008252742f24041807e01041f1874d0db61e542e1904f277e0cb406681ad0db6470c002826b142103367888040816331f46004041807e24dc01f80410db602c49c38df106321cf4197918b142902c601f8041019a06c40588ae902aa07745f58041019a02c43b4832b007e2ba40aa811683bb00fc5748155209e0d5c8c98d5882ab1b6c37c8566816306c402080cd0ed200fc3a6815503ba081c61b886303e21da436d80b100a2012423b4207808203343b481b1007e05540ee832b0e9a07c45e984ed220d07c602080cd0ed206c401f81550656045e7cb803f0db61a7c59a820b1a0e045a0eec32b007e413c085917b047e15a20aac32b0ed21b6c37c81551c6a435c9e0839483630104066832b0ed200fc3a690f91baa085411181b122ba07c20d8c0cd008243e47b687931baa1da4195803f0e9a05542808f89272219c20aac6db2155033602081b10e9a00fc36d80cd03ba09340aa8767040e0b42126c767007e1b6c37c94950331077602081b1007e2ba40ee8f4b1f121aa418e86f919ea025411d830d06b507760208dd50a0106c601f86db0082053c3a68207049a36c40aa81bd04a645742e1879503ba13b41ab81b1054e35d418e825d207a3e2212ec6db08ce13ca0eec253008200fc12e8f4b1f121aa40ee87050935097602082070a01094e0aa8041040e00fc2808f4b1f121aa418e86f90e0a217c67a809504ca08ec5d841558082081c0aa803e849b00fc2e48ef30e9a00fc2e486db222e368c37c821b863a1c72103c03f0db608941bb845d043507c661b862d1f89077601f8c370b860d743a183311d6e219c034845108dd06c63dc8ab9009209dc5908094808300fc020821d07d21b8c6f88319209e0aec44c871c80830104131826b13c200fa020c03f0e9a07c436d8041019b170c66d879480830ec40f88d270362053c691814f007e0ec402081b103e2349c3b381e70e9a07740668e391e963e24354826f063a1be467a8717016202541034243965e456c0cc40cd819a343497887ad14e64e4c5e541f1808200fc0f88500847b06f463e81dd10d2367a0f8cf4b1f121aa4137870510bd06c601f804102ab1b9c2804041808200fc36f837707623e44105869f15d23f043108dc7145a1d82066ca51175239746008f63182d010601f86df06ee0ec47c8820b0d3e3f0439c86211b8e1d840208863145901060a7837723260ec436f8e05073606c43e4403f8082033419693871e26470c01f83eb02aa241c7988445033618420aac0cd00823ca2092c9e510bd033601f804102aa010477881f1007e0fac020874d019a0cac3b4824325763b148f48e35190604340838215024a1aa411e8ae90e0602fc23c893e847b1da48868d7724c9049601f83eb019a4aec28040cd8082093411280cd007e14043b389e90e0503361268225041208f40a781f1007e010453a80cd12fe06f409240cd807e053c73085e313a20332126c23d007e0fac020836106b20434129824d061a1402129c14f008200fc4ce83eb06b20c7c1b080fd037a093453a837116ba30a45f98c0d0a0a3002126c03f00820fac20c8358847b07c401f83eb00821d342e5823d06561da495d8ec523d238d4641810d020e085483c8769221a35dc1298255093d08f63a6803f03e201040a7823d042a0894111824d0222041c1a8894501fa472410485cb04ba1aa430485ed10be099438f8797190635dc4d7425d88c21f744e88e9b0ebe025c1e384e2849b172c1f5835b26c20cc41a9817a847b010401f85cb07d61d341ac873d065e052467591c50a021aa413c85e11df61e820f8c03f00820554848909320fd05561f5823d270e352c181403f82aa010401f832d270e3c4c11191c307c607c44be8f3083e30104794803e82ab07c4020803f1e26088c10a832d07c61d342e081551eae09343b3921521350936020803f23860cb49c38f130446042c4ac8fff042a07c49a2814f049a1afc12e81dd03ce398472483a30f5a2d9a12eccf11529093684381f183e21e3c01f80411e260854196938723860f8c8558e6483e31d3401f832d00823c4c10a938723860f8c88e8e64823f480463a811f0b6d076e6c4943f26dd00fe01f824d047a21d4020824d270e0cbc0ed86e91be1076e020824d270e1d041f4821d047a00fc3b381db03e109363a6803f0fd22ba4020825d049a0af47178a2d05ea1aa47d4868485eb00fc12e8500857b0af4126803f0e9a1fa412e87670082) (ReplayFast.packedGroup 6 0x28221b7caf315360dbc51b40b1a10202c210ec21d15d5103e18c8ff4874b52b457e83a515cd0fde01d86d106b61dc437c8f5b003d0fae33f8baf01cd0fa610683ad01fe198c1a488f7106e1df445f93d887c7083403c8d7087c3040c8b640bb8b8202ea1eec73f08590f1e36e8bb68783171c5bc43bd93164a5a1dac98b07c10ec637b8abe87570014a3343a395d202fa1cad05324c50e4e002902887230bc421d40d181a21bb21c3c33b10a50dfe3b48be286ef2d8c5b5437380920dfa052d0b301490056221801486e3095c1cc41b9a41e06e2176c29907ba25e2153cd87054e0bb400b801b20620aec3a0817521e10aee0568fa50989076e2968c310576076c181403f8b2a00fa1b7c10524bd0d86746847086bb0cf4909435ba6da050a1acc3e71ee90d5e1d68806869f1b84421414397d20d3c0a14355a5a602fa12ed24b2329050e36c814304ba0d54142864a86ab09740a186d90d3e2764225845f1b3509761aa800517d21da412e86590ee238e43a48a830d3e4bc497281031bc10d565f4814306a74b4c8cf422fa6aa1df20b6c33302da0f6a0acc0c91f71050e1178353000a2fa411781430db20d543a4912b02b234bc1f74159a5a61da41ff83e1214a095c61d414397d21da411787490286187422f844b1d421d148cb877702b20a7c14b8f8e86ab08bc8db83538ee2282c9b242a580920a921a6c7a926f50d2e65e85f106d10ac62e081710175093657c8df326be2bfa119c52327ad08be6978353000a1dc41178233163a0eac4474233800a19648f0869f123238145f4825d25a60a8c158422f86a6001412e8771045e06f41a6422f86a61dc45c0825d000a381436c835317d21eac3a8876925a627c43be846d11ee23f444688c5149a0d2c34e8473049a1c6430984330dca196c117823307c10d2e236834a86a72fa436c869f25d50d3e36c869d26f24be21a6d2e5263a0b84978434b97aa151457b8105147d0cc683086c6850b1cfc14294508653117c2258a9e861b173c00b810f19150ac608c8ea51ce636b46f082b114090c0e15d903085eb14ac87d904d03fa4a7c08a42e1820a0b4639292bd0ef90b3608293cb284d0b2606e82da857b1be49fa42bb83fa411a153cd87009a0b82152cd3f06de02d4154429b901a489a148d04b0b261c8c0d9425d8cfe4ac4073425398ae01e4563424f8da21bdc43b424d8d3a4daa122cc91193232b4a2c8c6284833f4c0a7423d92823f12117c88d1142150c3d38bf71736290c90d8bfe844b170c80942238dfe47fc33a92c90d220ca2031c0632431087631486f920d2417210ac4af0c21082e76b92c10af5081e26b84d11ae507c6311867c83bb318c64c84a71959074691a91b483631b743cd879d176d06b614c8b430b1d05ae5f98c2b094e305a02cd22700b21e8a0a7cf0f2115042e3ad810a82671b743aa411fa3062852089c6dd06261c72088c59506e50436348871e81f7165407d410ba01a3cea07dc58d14cd02a63d58b548137026c5c287571725026e3ac875b1925018e2ca858d1595017637c86d120ba1b1c39c824280831b6434e9379059900fe2c68c8c800b00fc02080050762295a002c03f0d1e0104196803f0e9a0174667809b00c602a410e8c211d760012054c74d007e0104196805d199e026c03180a9000a1ebc2598ebb088a42ec14d85eb0aea44b2054c0410e060cb41f1803f205a3ae4995409b8e9a00fc020832d00ba333c1f185f101360f7ca658e2122fa504a04dc05d0e9a0104196853325fa17c484e8efe80c71d3401f8041065a017466783e301363ffc06580a9043a30841488d47023e03ec77f85f50cf2174c031410798f610e462f40fb9842333c3b282a5229502a6020832d07c61d3401f8ccf0eca0744311870916c21d144f180a90ad6417a054d2c904be269204dc74d007e0104196805d199e1d941f191c3000a09ac1288215043a0894111902d1d723cc45078537213a3bfc7f5867b0902140202ec03f0eca010419683e30e9a03ec04d84b3021a02a49f2816f0b8a01747e28401042a3084222854718f102a63a68041007e1d9419680fb013612cc3a28107022214f4a3780a90082047c22240a980820cb401f874d0ce63b24789409b807e51bc07d803f0eca026c05484ed00820cb41f181130446042c4be88d88227053c01f876501f6026c05490a9285606f40f384ed00820cb41f1810b11b225f4024804313e6218c51682a308b618d2085c14f007e1d9407d809b015242a40de81e709da50ac02086230e122e5c1838049049d02a6020832d007e02a40858c6e813703ec01f876500820cb41f1874d01362f4c2768f030e8a188ca378e64813703ec01f876500820cb43a6810b02261dac120809a81f700fc3b28041065a0f8c3a691c3000a2fbc10a821d1d7209ac1288f31026603ec0b5902d228a420c9098430826701040028223042a00fc5cb86251d8d03ee0208005238609a45f780fb023e079c346411f8082260c01f40fb80820f8c002821d065a470c01f8eb91e623b5c8208041000a089410e91c3268a04ca020c0fb008200fc195874d0762091c6328a13024e37bc4f140fb8f6200fa020c03f0d1e010204dc69313cd010604d8041065600fc123876501f5010601f809b00821c0c312811e808300fc3b280410136047c431946d0e7e18943c78791247a))) (q (ReplayFast.packedGroup 6 0x57449d430387361da41ff82ad09a10a060ed8005011e146c29c839b06060e5429992e525a62ba451680bf0b22040c99b86a91e9601ac7c0889b05010e567b3830383b60014181808f0a3612142a386150a72152c3ab852325ca4f5c445922e811f0014317839b0e96023c199876907fe0ebc19382ad05ce13441a583e8811f1d2c002862f0736023c3b7852b25a62ba405f8a2d266e1aa40358721050245d436e8392860734845d4408f83b6001424285470c2a14e4317839b0a961d5c3b492d309164cdc3548baf06061734719844d209e0e5404781ab1fa90c0e00292e50f5a2ea419183031a1a05ac76743038e96001429685650606340c05d456590c61aa40028887029a356a2a5cb2d075230322a3cc2907522cfa29acb310752305a242c535048e1a4c24292da8a73307c1d48b368a6b386c5154533900e0ea4615451b98020ea45934509a08211942aa4431866e03a42184121841a0482282c6ff0ce913b68fa92f089d718a469443af8ed20eba271d1831a7d133619983ff21a9123e3b48e311f1d10c61238c6486af013c1184201897249020edc0050f5208040ed85292551076e3b887a904021da48398a2d20d60d5c30b848f0f560924317839b099a339c26883ef03b64aac8258f811e9614020edc3570ee218bc3a582dd003e3e040ed820908624ee2268c76907fe42c2266c7a906a6080225ac6db011212d225ec78f1a6912ce29b8d2c893714d4014430d811a0c32247c3190dba1c843548306875f0ffc95b4201875e0802245c023066a08fc8bd4481a4920262121c73b0e7e090a12dc3c30076096c8358315233d096e01d825b08b63d9c7e7425b8076120436a906b0df23d9c25e87190f0e51b4138825a8903116c01d447f8daa3c0436390630112465223cc6d50ba20f9c996846688ef17cc9a04473a59605ea237c1f3200511a67558b2a88cf12fc531445fa13a04a419d93e288b71be47c4424384862baa22bc2831b25044e37c831102261012183c62f0a01029637c86cf060e1cfc39c80a505590f0e1e1845180761be4317906e84b7122c0f7c25b03dd112e37c94d0885b08347b5440f90b2146a1fbc4bf015a27fc39f80a4824304848da43c3a17e007a168c04f2066045200fc35b003e0b443d58bec85a3001400f835b15b61eac00f835b16060fdc78a824905a20d6c00f8c070ea6292c2258769085a30442c683c30efa2e8c47b83ff2606228415685d528b2308a1fbc35b003e292c58182d1180e00ec57684511556103c22583c307ed0cc639f833088a30d6c00f82d114962bb4155807900761dc452586d10df245645ab8b03180e0edc07f8123000650ac6a2444b97f61614170440f8cfe103a168c7ab05a20d6c00f856487ef0a9c5d142d1800a0d6c00f8a4b16060fdc0738f1517f604147a782d087ef0d6c00f87711bd20a9637c8fa0814f0a9494c401f800a007c05387711f01007e00287ab014e007c3d48201875a2c0200fc01f014e0e6c1fb8771000a46dc99b8a33040110c67aa83ad15fa2bfc6f9919c87f31da4147879f051617b48b2401f8f56029c00283f70ed24aac21c824906b61de48398a2d003e41ac1ab89f108da2dda00fc7710a52007a126c4390a91029e00280a7049a0d321f4c3ff1ef238bc0ba41f18ed21c2461782470d3207c2126c24d0e96029c1fb82490b8e1eac5208af9236e2a2c5f383e901fe1d4c5508dbf1dce2e62126c0a707ee09243d58a4117ca001457c859305c1029e00283f706b61dc405383330ed20ffc126874b0f561ea4981828b0a2a0fe421892e5263a3de422585f7143a074c0ba8d8a88971d2c2e0852d232e3b9c2178aa902ba01e410693a50ff610d6116818c88630fdc3b483ff05161d2c199842d086234043a283831b1510c61ff8769066614c4802823905ce0bfc1da43f987ee0dbe1ff8769055901661ff8769066641dc1b7805921fd0dbe3a583ff0ed20ccc29590770f264842126c0a707ee0ffc3b4824906b61dc412687ab0f524c0c14585d50dca3de4156836f25e247ec88d87c10be2303a1b7c24913162924236875106de0fe45fe8bff29da2fda1fcc105130a0fe4605436f94862614522424d814e0fdc1ff82490ee21eac9728afb13163de457e87511309029e3d5836f07ee093405382490f52112c2188ba106464e6c9a186dd06320d6c7f6850088630fdc225861704920d6c2188323273610d422891f3118620ec07f8fb688a346dc2198501152244a407e85211f6e20c49eb8753231e2a92218d1b704921dc451b8b9d0b1a0fa42188a9a889709243b891fb149e2e9c8db8c0b078703fc2c687531b7d0dbe3d5824d014e0fdc124835b0ee20dbc19183c32736112c8f988c31076177c7db444b887241f421dd18f154510d63b88a090863463c00f43c3a3f62ffc52789f10872041449e8c1486df12941b7424d8f56029c403861707ee1dc450c8af30ed2093457d83c315024b948db842d20e6169436e8afd15fe4d1c70a43c395e61dc497291b7085a2bf457f8df3078509364038249296a1ea445c8b011eaa27c412640a78f56029a216c74b0a5a2884275436f973610e41b740a78892029a20cc769078f1be41e340a787ee0fbc05387690e961b44a078f8e85231b4440740a7814e2e6c57d8aa3064608342858cc917f9029e1fb824908720dbc1488a19014e) (q (ReplayFast.packedGroup 6 0x2cfc07f8c291d7a001459f8179179e01dc64291b70276324c64d8527031e08243db8cab1f22178c3098b9301362da20c7cc29000a01dc6428b3f15ba094c53e8347069220dc41c88bf10421ffc0c78c671d7a171c0028b3f15ba099c3938558831f01e48248413031d099e2198459206a491c655407798523af40028b3f15ba094c53e834704ce0d2441b882100ee073c20990492786319a03bc25314fa0d1c1a4883911261ffca6d818f18ce01dc82b8433259a4bd42f38c9a84cf3af40028b3f04a629f41a382090f6e32ac2f18659172610cc16685252152326a129cebd02f22f3c129873d2499094e0028b3f02f22f3c1f385cb1852471465583ad15ba08341b3867f04a60a3c133835917264e748358cae84a730a40bc8bcf06ce19fc0028b3f07ce172c8e28cab075a2b74106834704a60edc5c98cd5273a44746574367800a2cfc0bc8bcf07ce172c8e28cab075a2b7410682bd07b60f641478baf04a60edc84e8f3706ce2e4a15ec401233d094e1ff876913160d641bf82ad1e6d05e61d68005167e0d1c0bc8cab0f6e3ecc418884515ba0af42308caf0512151c12944618272314215ec005167e0d1c0bc8cab0f6e3ecc4188845106e22fc56e83b918522e4c7699267050632bc57586d10c261ce431b81990cfe3f020bcc6d91d7a2b740028b3f07720d1c61485e30d3e2e4c7e089d905420af4657828924ce2124425883511aa3ecc1048f910c261ce435986e502f110de3ce824c875b463c6284347811e0014577426181fe0e7c0eb853484a72b741448b3f0f6e4e849028fb2849b0014110c6090b961e3c97a860f0bf2088400f8ded0b66093412983ad000609846ef8dd11bb633bc01c84fb09ae396a130c6f9075a098438a8253049a183c97a86090b96088400f85b30d9e16fc3c78a85219e31ac1a343ad8c12172c542811884c3232c81e4253849a183c97a86090b96088400f85b30f1e1b3c6f687710b7e2a142fc8d2508c2014c6ce84630006190420f8fc11196094c13080e71bb2377426983478b2630b2130c6fb20b615e2129c0031bbe376c6778dd71d822d64572424d950a18242e586cf04a5088613082210d4e0932129c253143604045864253886e03fc529424d8c121e3c2c1422184c2082436786090b7e172c54292f5044218bc4e88253049a297462d8c570a4a04142a4889510763e041a4424d84a62a1497a86cf044218bc4e88261041218242e58d1b068e30f41268729260e18e21a3c891112a22fc41d911284a71b3c58942218d9e2c4c542826104121b3c30485bf0b964bd41a38d1b04c2082430485cb150a4bd430781cf04a64bd430486cf04c208242e5860f039e30d452c83ad069220e43ff94db04422ada129ca65095e0d2441c87ff031e088412944af811e258a1a3c9d114f232646408525020a152444a883b06920d1c047832117210f8e082856484c31b3c30485bf0b961e4c3c78a8525ea1b94130869f22224ac49b586472612246469790251e661922130c2610e2a496430485cb25ea183c1308319095e1b3c542846107c5098636792f5150a18242df85cb0f1e1c8433f86a70d262c4c6268c3514b230f46248c51020a0982324c6130e824b143248c45186a29646248c531c2a2ee21f1c6591626313461a8a59156e27441f146cf8c12172c3c7860f21ce3fb21d2c08f074a2cb45c2839d18191b362d889488b17149c2c543ad875a4cba35fc0ff03ae4d32357cbd7060e310c3d58a3118891a8e144912f1f6d15d62ba870f017d1a6627c851c86e31ce43a0837125b11a3e09590b902511a368b9871a8d0b1be499945b381ae16ca282ccc900761db4282411780a6045a282ccc90076231c34982470a090a3e34286a9051d1276951849c8d131a7436c8bac8d0b0a3c34f85008cfb15ac776447f811e263a147c1f70d0a172c23f83e7238a119c02581e111c61b4488e867d051e436a342cbaf088a472233ec6d10d861c6223fc1f7054245cc98a91c888cf07dc0028230815b43c43a080ac875712fc23389b90e7e11fa15cc2b9075519ee36f92768cef083433b4679841a416233bc00515e119d62b685731e1d19ce0638eb08ce30f4c8a3465ba1064cd2325d213098919260ba88d88c6b1ddc2aa463183fa04547508bb48c4b0cdc7a2414382861164a2a40698e9601a490e823f0aa60a0639d82808c1b008c00b8230811f001404745e583fa1fd21f4c76f07d1174e3a38ee48b17175c8d2408f8ba6162c04785e31e2912ce19b84b28ba7174c2c585e38ed241cc59145d3811e0e6c2e993950b03160459d45d3811e47d4626458b8ba61aa4969858b0db238ea2e9d3f126c916ee36c869f13b211746b745958eda2cf434485948b174fc42c54595848e43722c7cae91645162e0478de88b030ea461242858c7a0a122b4c3e5207d1596983863a8a9721142a3c6e5256a411229cd40d15d514d67a1818e8a6729fc0828c8683b7076c899451b93161342242c0ff142d101e0af8b3087d30cdc98d43af8902043c22a945085031cfc3a18986811f023c3b18bc8811f001404782810a524cda1cad3c504990a06002808f05021da49699073017e4cdc181c06b080d0a0604785750e1e1bfc7478a2a83b71f64542408f800a076c1cd8539011e146c140833306061dbc972930307fe0ebc15685d50be20b9c2c881030a6a) (ReplayFast.packedGroup 6 0x15c4068811d027e342a08ec41f09263de48b140d19d02003c27e80d0801f3a0c0078009023a342c09f814b070a0a3a08ec0090e7a1d0c74080dd01b639dc71e8605023a15f420f849322c6193c3ce85071d110476004873d0e860e140798571158103960be80050239003e00480b7016a39e42308d7b001e38f406d8ed51a1639dc1718e83018a07140e48e191bf2052c84e8dc30666423a062cd0b005a01bc0608fcc801f39e41cb8d0b008e3a0c1cb8d0b01ba39dc17184611af601bc2ad80091d02051c09e8dc31bf215c47ff8e7d1d42016c20a836080133a0c0048d0b001e35ec06b81511c79003e0048d0b1d06003c74080c51cf604fc0a5885b1b8639f42b893c0818b039405b800f016a031471e8ed50012342c7418e8119b204fc0a58dc3278203a42b9856d1fa61bcc0e540e5801e3a0426784d309ae39fc73d84212866512c0048d0b1d06336409f814b1b86014407280e91d85039602880e90d1d03161a380099d06003c74080c101aa036c6bd8e3d0c0a002473d84d7018a05f40c281811b8638641d683831cfe165c27b840f1269031606a8d7b1d02002473d84d71d06036c71e86050182288c3eb88890a3d00260048e7d01ba003c05b8cd9083e124c8b184870cfa15ac335871e801303546bd80db1c7a3a0c0078e8119b207b473d80470012133c2698e7f0842169ca19944b0d9a165c70c8181037603140b280e301ca429c6fc8573025503163fb88891871002674084f901b638f406a8d7b1d06003c828888311023e8c43687cf018a370c078800908e2156c2b093c11bf103c606a8d7b01b638f40628dc3018201f4078817d0302165c146c3831c3107b606d8e3d01aa35ec74080c109ae00e4828888311023e8c42e87cf27fe10f49fb807d1bf214fc6e1817d1ded072e73b8e5507f63efc6bc40f18182031403e84ff082503463ce8e88801f3a04742800f00bf17ec741400f9d0a017c73e800f1af6034471e80db000e056473f400781b6342c01680071d0213ec72d80df1cee036c685806f00b63a0427d80c1016e336426784d701a6483473d8e75084216bc16f84c70d5a072c40c8f9f10361f1c3ed921707f6071c6fc80531c3203c434741cb855e0b7c02d828d227e07b472a916f091219cc0e381cb1c3203c46fc40d180de016c74080d1000e3a0427d83971a16037473b82e305be39e473a8401110622047d1886d0f9e0d6473f841d09a64fec21484ab0ac638642cb8df907aa3dfa1acce81018202d436180d31af239540fb90cd015e0aac1ea84790101034e26784d71f2a108473d40079d12034c73b80dd1a16037c71e8e81120a21fc45580070dde05142ad835881a701bc02d8e8109f6030405b8cd905ca034c0688883110221fc71e87c70f9e22dc00e8f7d01b60fec0e58e791c32342c0ac8df9005a39fc0788367099e135c094943d1cf60e2ca318f0f22dd003e02f8e7d1d0a003c73f80d51a163a04742845906ea39ea22cc4fb006628021bace7f083a035c71e81c101b239dc02d8e8109f603041ba8e751d623e8c238855d1d050dd602680d901aa3a041ba83fb058e408c23343fb9a16545c72a400f801e0dd63e5888906e9003e74084fb0182003c28e43759d0213ec060851c801f035c71e80d500b63a0427d80c1110621fc7d18375001a3df400786ef1c3211c42ad943c86eb036473b80b719b20b8c17282df1cf23a2473a86c306ea131c3cc921286eb035468584591d01017e7408e8509f6118c02f8e7f084e0dd46bd80d501b2342c73b82e505be0fec7448e7511063e543e3845989c212b21bace851d0213ec1ba87d7111210061fd845886eb3a14231805f1cfe109c2008d0b01ba036c73b8e3d05ca0b7c7448e751f2a1b0c2678f231af203142e18e551b86514c0fb837488033a0427d85351cee037c200453587f6220c244c7c7165111e60c08e1880bf3a0427d8479110622043e3886d0f9e017c22cce7701be037422c4347872e342a02fce8119b20b8c17282df1cf23a2473a805f1af6134c6bc8e5503ee14d473d80531652342c06d8489068e38f229ac9351446165c2cc817d1ea63862244c0b7083e124c01484891e3219945b0405f9cea3a0466c80d501ae342c71e9517028a1bbc72a8dc3058e017a256c0611cf511e674080c10a2e134c6bd80d92a1239da231c00b1af6118606a80d708b3342c200c3971c790feea848e8080173a0474284fb018201bc0058df900ae072c45b87e310fe22d428b84cf09a639fc2bf85970bb601962af8e8280173a0474284fb018202dc05a800b1c7a036c1fd8d0b1cee00b40328f270f950566685802d1d0213ec572400b80de3a0474284fb016a10042ad845910b2003402a80010016342c06e8e7708c239fc2698159095a0aac15982af0d5a39548668e7488c30154685806b1e19116674080c110fe145c26b84d31cf639fc7868e830926054468544019d0a07040378e8109f6030422c88b7277a21fc2cb8517099e134c2004459839e0154685806b0c1e26b2209cdc3075a39fa200c57f1cfd0eb60be818124f238621cbc1511d050d9e03f807d055e05f48bb8e7486b34f046e14347818a370a166ce3d1a161bbc0a2828f9ffe370a138c3fd1c11099e3a3866883df11e4222418f9c1247da0bccea1072d04ee13881ee813714940828b6880ef0eb41298a7d000a))))) (q (q (q (ReplayFast.packedGroup 6 0x39f4a548f20802b002c73d805107d200346bd80091c7a000474382490026009c2118425084223e473f8f21257e134c3c28481088e30d2009c05102f2004617b8d83233e078a006ce77001639ec0048e3d00020034942899f04f200446fc81e3001238f40058e7b1d0604dc6e184931cfa158427c805b000a35ec66c817d032238640e181531cea07dc00a92e1003a3cac26788f1002500760d281a30c8500460058e7b001a00049428fe1001238f400081e31af633640058e7b000a00340009285133e09e40088dc3006a124c73e84f902fa004c267801d0256008c00a8ff2803b35ec0058e7b00020034942899f092639f427c8dc3006a004c2678279001238f42ad90af1cfe1084a7488eb21f5004e0648b8b00f900462498047278203a4790811b15c6256c33a8014801b002c73d80051af6032466c8d0b04ee09fc016950700a619043e287cf1d0604fc0a58dc327823ffc7908ae30ede05f49f68392801735ec005800d1a16135c06480091c7a003c7e58060801b002c6858e771af6122426b87d110de220c3888d791b1e0aac1578e551d1239d40fb88dd05fe0a8c73f86ad0615002e6bd84d70072002c00d8045008639546e1800d1d0e18cc0088e771af233e43e88013087d004626b8039001238f4007801110ba11042a08e828023135c06480091c7a1f444418a230a2e05f42fc8ef8801b135c00882731cee35e43eb88891b1e3a2432f800c801735ec000806d0016004624a800d9d06216c73e400b9af6135c01c80c91d0e002c1328e550c6600347448fc71106217446484410d0e164c741400d801238f4743800100da002c0078d7b04ca39540068633000a135c01c8cd921d20044404885d2526406422084150026105c73f853f0422084c73e8bdb020638846e18da523f9004626b80c911061462007c4fd09f63a248748e84801b003427a8a2c801b002471e8e870c66135c01c80c9001a037451185f90fa23f6c404885d03224a4c2208dc30026040c109400d801238f40028433000205f40f285f90782145c82188831b8621740808440801700146bd84d7007210cc0648e7704f2002c70c800d0a3222043e7807f05560abc73a8c3b08cd00360048e3d000213f427c84f709f63a2473e8e7f1d0a109c3668f1f11de1aec279400b89ae03240048e3d0002002c7c38d8f0a3e146473f8e890bf213d427d900f1d0a39e40f981e905fe05f40088e748017135c01c80c91106220442e87cf144601fc0be818305560abc6e18e750232119c29f862f0881002606880091b86051c7414009872e342c0008cd9008603a4002806d287604542e78009001604a409586ab0ada4e9c24b84431d0e09241bb817900ee26c45fc400b99b20e5c6858001008601b400280e9287604540048e7d039e3a14005928515c63a047438e830c1e18042ae8015252a04b424586ab04923bf2005c0e9072e342c0218005022a50ec9d393c08013173c2498551274e0a049b3400780de0a8405782ab1d1201ec17887cc8003002439e800b1c7a00046bd80d51a16001c0be8145059a370c19580490c61001e000801d1af500060078e85001638f4740860109f6030403780330a2e220443f88850f9e201400381df00fa000401b802d001a395468582651cee0c24040400780be370c0058e3d000e05f40c0828c80673a0426b80331cf5017e740800f1d0a002c71e860109f6030401a818501ba39ec0198fa700f900ce0038e81016e133c26985af1cfd002e0058dc301b600c6685814b1d05002e003800f1d0a00c470c81c70012002c0fc80b5016e33146bd806f01b6342c01680df1cee3a040078e8509f62ca406187c505c60b9416f87cf1cf23a2473a8fef07a20a8436182ab1ba639fa005c0b5016e33146bd806f01b6342c01680df1cee3a040078e8509f6030472a8b2901860acc3e282e505be1f3c7448e751ba601fc0698e7e800f165c003800b1c3200cc6bd8181030638f46e180db01be017c027827680bf00242cb8007001638640198d7b0306370c076800f25420392019c00f00121d0c2cb800b0b6e170c3c9878f254216f470c800702fa035c71e817f1b8603b4024947129ce0d441968eb7065e130c053400b800e05f400480f702e60ccc0058d7b01aa035c166400b8012001c0be80f702e60f5c73a80731ede39e4174800f1d0a07340058d0b01b638f40c28dc300864262005ce81001e3a1427d802d0dd5001e740800f1d0a017c0198e3d01b600746bd800f1d0a0194055800b02b239f40038e7e80cb3a040078e8509f600746bd80331c7a036c68580df1cee03c400485db0ab601946fc8c411cf20b8c06240f1891222ba019c009006639e407880d080cb003c0328e8481bb135c7d38a228067003c7428e810066077c2048e7701ba0d1a019c00f1d0a0704740860109f6200c45585dc803b3a040078e850012030406a80d901ae342c73b8e3d00aa180401980f11cf2102417181df10060074307899681e303cc1c281288067035c06a86ee801f3a0c0198e3d001e00243a0873d19b204f41b68df88067003c00487410e7a336406d8d0b06da04fa007c03301b638f40078e7d0ae20346741813d1bf1003e0078e7b01aa35ec01c8e8109ae156c5c3886110da1f3c07840338ab6003c73d8e811a16034473e8033041d03462b8813e801f3a0400784f91cfa) (q (ReplayFast.packedGroup 6 0x14e0298392815302a45c74167900e039c8da416592160fba0acc7211eb64e547bb826f024a09320a9c005076d0546574835482971ea403280a4800f001c2ac414596220d6a09fc6d103b504ce104835a8137026c941412d87da0c32095c62309d5047600a915c81eb0934a5e40f1869a4c42077c5c308ed03a6047881481cb00141e040e38eca088a06fc769076903761f6813281af1b443e940d38db6291a068c1050a4a057c6f3919b29e500be01792b0819f4b9c7a88b36818b023c18740c38a560eba060c3ff0666443c84b903e807b083430b832305123ecc74f9155106e20c401e882111aa211495c923f0d661adc82280c7030613541788503038a202a05bc289011e3edc351854b106102d619e9168815f46c48ea91ee81571a7436940a59a6e3d445e5405f80be2a6204fd0f506b5026e00a830481031724409407f8eb6026a03dca69143e28ec67f8a6a80cb019403d860e80fb0e745ca407b987617b4516406986660a6a032c69f0db21f6436c824d0e31015e36c868480ab181c110402f8da21a349fa4015802a1b6c017805700a901863a487b480af170c0f7816f07ce0eac02b4055814a0194884805480af1e5439b8f3080ab01ec034802f002a170c36d806100ca006c470807d00ae01543ca407d83ee437a034c0150b8601a403d801500ca00bc2e186db00c2006c354807d029a1b6c3cb878680fb1b6c54784e880f7170c36d806107960b142da87350e76327a032c02f042e089c7dd869f0b8647142dd8171216a015625b8274805f00bc3a48f9108ba1cfc3a087390c4208f40b890b5096e2c8a017c02f05f600bc00a86db0b860154032910900d31b6c765406582de015c9da405f8cee2e4202ac5c30db600bc03083cb0b62015402bc78d0e6e0f7a02ac5c30db601841e584b70f2a09d42f386a70f7d00be36d85c3005e12fc25d805f00ae0154a8180650f1a0f3434980690e8a460c3164069805e12fc25b85c30db6017c02a8a2d0455019601784bf0b861b6c02f8055096e1e5439b83db0f3a159a030c74d2471015602a85b680bf0f3c2d887950e9a0f2a02bc6db002a00bc25f90df040a080c25d85c300ae540c36d87190f3a1e5c1ed805b8f1a1d1202bc46b00ab0f2c39a9238805f1b6c93885c30db600bc3ca83cf0b720f2402a9195013e42d202ac6db005e170c3ca83cf216a14b439d83cd01b23ea43548482805f1b6c938873514c61d2c3a690b502e2539c00a87b907aa170c36d8597099e27bc27480b50182036406b80850e3a1c8407a80570d5a0a7c0148415005e016c02a81451986332c6638ccd05c601d427b81bf1fa1016e65d8cb3196a32e465b807509ee016c3bd402f998232c46688cd3005e541c84284b080af1d2c15180271f19005636d83e500be0c6400a82db05a6022c8ca871c802b005436d85c307ca1e5402f8057058e49c202bc3190e6e0f9436d82d71fbe022c4d8871c802b017c1f286db0b8616c425b80150f2a0f9439b8319244e0f7c704808b00ad005602f84bb096e16c42e183e50db6008c00b833b229a0f7c70485a501160b6c66b80170b8647147a5801480bf017c2e183e50db64cb42da405f87ee033c1e5405787ca1b6c16b82db19ae0a548b740478dba171477387370632215c7b993e4808b1dc4021c00508fd00e6698835a806f1b940e840358e960b72019c3ff066608e2018c6db0e3900b67f082650db21dcc9c0842b0939007629288f28017518c005401b804e006c1184015969a2a3a009c3ff02d900467a892f0801f21c48c69266801b001408a400b8afe15da004c0e700ed00060008e80800f046408a80ef0aa1000600a8001001238f40d08dc3006200040048e3d0342370c0038df9026e3a0a003c001001238f4a1c81a920f2000490f812f025600943548001001238f40d4921f034201a40038cd90932069c0d487952312139c79540078002002471e8007243e001474183731b8604dc6fc8f09035250e47e1812f02560094304847b20d9001e00080091c7a00c47c28dc28003001c6fc800d001639ec6bd80091c7a0004741813f026e342c6e192851e2e3a1c249800f002239e2007ce7d0ac2003c02b80c900de07240098e8521d23a245fc8fe71f4611d2009ce7d019201bc2fd8013077639fc2698eee80273a245fc8390800f00340058e7b000e4f046e18031001238f4095802319b204bc140943d2782000494282651d064764a1c81e30b9634040db8d2b02ce2f6c2464007801639ec000801302523ffc00b8dc3000e3a0c0a58d0b092601b2003cd7b001238f40098fff1b8600d484e8e1903060034007855b019239f402d8007215e39fa003c0091c7a3ffc6e18035213a38640c1812901c6008c000801d1cf2071471b8e7505e6001c22f81e2803b0bdc4f6876708dd004e2ad800d001639ec6bd80091c7a1dbc1f480131b8600d400a817d003a3a1c124803313da360c8c380371cfa00b492b90af04a639fc2878bf8806f17a42894033803a35ec0058e7b001a004c00a817d1b8600d41f4855b071e0cd4016841f02f23a0c023814b1a1500b674380011cfa42bc73f90e5008e342c1bc8bf905f2143c82d401d801639ec0098dc300024a140184015801238f400081e28027002471e800d001639ec6bd8001002a4a140098d0b005a01442ad8423084a108420f88f91cfe) (ReplayFast.packedGroup 6 0x37a44439053270a018403d804d08a6295436e800d02a6010c22a84430a561d2c0f38d391c9201642a78dbb01221d9c089811f1a7e04dc78782411bca03cc01440918dba29548058767035a045c97e407b94aa0e22030ca550dba414c006874b078600ec2e780c3052e3e6437e80490bc22b142f7404da0ee013418c878f04da52bc35484a2809b0c6452a90770f1e4e9c829800d1e0a0b4c16d8ed1213e09dc9c281528093009c36b862b052e0512006c00d009a0244030804900f61dbc295874b1e1e09047d78127228901ee87f93a7009e338c084852b02423eba006c07b0092018429585cf01721d2c3b780911e1e01340068241013101ee006804900c20244026876f0a561d2c0a78241000a1792006c049043e29549f3800d00b31d2c52a925a801b14ac048874b2286018423280490b9e0164006843104c6028a02cc52b01221d2c8a1806108ca43fa024c887009201ec29580590aa2413405d4059809201ec829804d0ede2954295874b0f1e153c02c80a6821300142ec407ba0a60184048804d0ede2954295874b21f604a487f8ce30b121e3c22a807b2446045a024c04914aa1a6a024ca55012201241af8061009a1dbc295874b0dba0c641698e2f110e0d2c08f81750ad1012636e81090122338c52a8061009a012434d862c809301240488ce30212189c6944109812201243b7874b03d5012603080910ede14ac3a58127009201447e984650052460c16c80bb800a02ea053c109014d01269d38a55009a2a541c18121003201242b492988243049c0064061902e4b740488ce30c3e14ac0308cfb153d02ee05d8114822f18b40a781098032138a048c1170212043c19a80910131045e084832b066e0cd4199804d14aa045479280491265042687f809181220cd419b802908860ca42804091866a0ccc026810914aa14ac37180910496013c94c410994aa14ac826878f0b9e045c87f8f25014d013636b8005009a0cdc084812128f20452090c1090092295416a41098dae2954a078121009a04243a0852b04961b5c2bf90ff08aa20a460141218212087c090414582ae1b22090c52b0212092c026816d003e05cc0a291b9000a43fc199808f08aa04820b9c6d70f7905b636b9478828b1dbc295837d0f0504ae90f82c900d904a622190fe8213013419a8635009a0cd419b87410dae439433740fb8686033a026c0fb19c618a43158a5521fe04240938029009a0b52084c0fb0a56162487f8ce30ede1d2c095807b08aa429a07dc76f000a042418c8a550a561d2c853810f01f504866248b131772312c35f8a588213049c671852b23e2042405d876f2812144430e80a306e20bdc18b80be81f71b5c0fe86f30a760452051c127066e14ac3b794090aa2338c05180fb19f6199480b40fb81460cdc295855119c6049c3b791f114aa1d2c7d78e2f202e1e743608b532035028e295812723e21dbca048511004a028a03dc76f024e4c4c29b857b017612cc01280170046502403d849101f61e243a5878b1fe6048447084ef025252144f741298f161e24259802511c213bc3c681270ede022c05f89cd141a05da090c127017612cc09089cd099a05da090d31301f61d2c7f98733024e1dbc0118537017612cc2bd8337024244d43ce914882431e243b783992202095c7f6411181821e8207dc12726261dbca04849101f502ee05d81270ede502424880050232114c3a580fb8ede049c29b8faf175e189205dc0bb024e1dbca048cfb002e401c00281190a6e0cdc030839310ca50fa05dc537024e0cdc3b7800502321d2c2a7940905ea10c43358d81066e001408c874b05ea049c3b794090a6e009400b80230a9a1444123866124a102ce9cc8fb3014901ee23e9409093615f2031c4851511011684b904d1c26154a01fc04521fe00fc059943f2076018a022c07b008900fe2958ac10afa03cc01f406380c61f5201fc537004a005c01f90fe816714ac72790fe80f707f408c91630a5633ca031c017025101160b68118807f46ac31e8508805b27b47834007800e2e9401f8fcf09b205142298b3d0d3a00b201fc00702e62e942e38005000e1d2c05d8065008a00fc3d5888722663b9c0e78a4b160630443978ba2807f01945d280b3007e007c1a9803a807f00142e3874b113a08c40fc81f503f62a1407185ed060628b481e8910800f1634031800502f200fc5d280b30b8e00ec1a988070ee2010c073801f14d6082444e80ff000e0d24219925c80c72e9407d888701f601ec3b8804301ce11140318111000a11a207dc07b0ee200ec05d80e701f600143b48b2b0302018c090811107fe449a0c0c00516563f3c3b8804302fe044419191df0412527400f417f8ed20f941ff8f75260609743d0407b82f200ec3d58ba50b8e02cc1a9817f00f62ad437f810c82ff00142c68afc80f700ec3b4862f174a1d2c0028771008602ec073801f041222748ef8007063e10cc221865b1632053c76b817f0ad2163407f807a82ff1da40028231091609a413584a0817705fc3b88181152a114c05d90a909b102ee54a910b030602ec075843301fa0614073877123e6010c461883b215200141778b2b02de3edc0884185a15200fa0c1c77102fe448c0c0d0a91cc105fe3b890a9037905e62c686ae82e7019472140ed804604240768e6482e340f405f87a105ee1c720b6c52b0f65))) (q (ReplayFast.packedGroup 6 0xac008808980e201d4860889f204d011e3d689de804b001400187470049008e0018747004626440028025810642b2011c997000600144a58083005604a44c4400380461d7401293210006011c8468a07271a024404483fd201d02463618b2e811302fc047807100e62abc70f8cc501aa0e0467b404780060094011875d0e8e01c4039804701223d8415680bd000a0d745578c75011240f205ec08f0766387a048c003004600940238aaf26421d740028747012202f42f89327253a3c2c0449165067902f60018023004a011c55780910f3a4c843ae80050bee171405e842f011213940b840bd87ba1d1c03880730e8a02f4047837b1c3d02f603980711c560cf426f8e170d2a0adca1b86571c45024601280230006011c3ce807300e238ac3ae8005012202f404186c8817b01c403986230c560adca1b8e230cae194470b8e290292097c0478e1e8123011c5579321000a1d1c03880730be2020c7eb86cb1c1e17447fe81ab1b6e051c7134047a6421d743a3807100de0b3c59786c50d863d84a248e090b4e16b404485f71aa235742b592fb0bfe355a001c0250eba008c3a38003165e1b0c5038f6105d65122001c02501224c843ae874700de01cc02385b11efe05ec8a384730c96350407585d11ffa000c0ca81311ac1011e0378073211a4e34202808f076635fa012c00500461d1c0128047017a008c3ae800500e201d40398e25165e0bf407c8083248103e603a807100e63894011875d0df22cba05ec0230eba01c403a8073017a38941568b2e817b008c0128091800a1d1c023c19d033e05ca012c75d0e8e01d403780731b0a21cc5978025211a3d840b18ee106824002012c06f00ea01cc6c2887302ae44da011c74700ea01bc0398047023e048401280911b0a21cc8468a07271a05ec338802301f245fc1544091a642009408f80470e8e0244557875d0ba64234338864a81230094090811f258e281a012c11f0eba0484023874700e201bc03985d3017a14349a589490bee0094909809102f6023c6a98d55258e0dec7b040bd8eba1d1c439914702c61d1405e85f7007e00140a740bd80de01d40398d85017a145428887e11b56368415b90a10ca235f46d48ed104be044a090c267023e011c3a381210eba4c84993864b053205dc1e98aae82ef240c587850f0b490486023806f0242000c43983ed0e8e01d4037800501061e540cb8d6900ea01bc6d34121808e0484439819b10a105ce041879482af0ecc0894121823e011c99084c90b4a240a08fc3ed0241044e0478d96808f0fb43a380050226011c002811f01260fb43a3807100ea01cc0a785cf28f22ce416593271c49053e0388075029e277c0528011273243047ae8d90829f055c0a781698f5a26420a7c07100ea053c86041578f5a26220a7c14f0f5a252a0a7c8a9109e3644043c7ad12e1011e08f8087012601c403a8073008e1b740d693271c4a0b048b0411f833e0fb43a3811f0f2903d607a83ed000a053a07ac0050106055c2e586a50c221f6407a4157929e053c1f3809902ae040c093897282af4bcc1f3809902ae05a41f3897282d3049c07e86a71365055e03880731312270c49c89750752364474f8849041a21044e4887118ba259a0a7c08316e9051685489ea826b01bc03989ba825b3644095c00512c104a6081859113f9049e8798d9082431d1c91b811f800a020a08bc20d1d3d044e041923682132644854899681e71cfc298852d0a5e012415d812d0051030e18380b504b602b43b887ab018603cc3d4934325e228a44a687f281e70f0c05688872685030e06187ab2971030e05a825b007602e405d86f915d2318418886cb035a09c205dc0ad268502e6368803a816b1dc400287a9018902b63d480a3800a033c1068771018a028c01d86ad01520c8428580b881470014067820d0ee2031405187690f564c7405682ad0da20dbc1f880a51f660c8c418850b108a306c22b83be815b264c4cb8005019e0aac2228c1d014a185c01e80b6814705f41e187a9000a033c106808f0492198c47b80a70556028c05680b5069220dc45f91b5226202e63d487ab0ee2306c66491fa816b05f41e187690f520014067862f01fa0414008874b029a380487f848f000d02b63d48005019e05f41e18249011e10cc07f925e814705f41e187a9000a033c106808f0492198c47b80a70f561dc400f80a308660f8c92f801101fa113492988e4814f0924047877d06361c8c8e040a382fa007c1e1913b000a033c124808f0f86380429580fd000e0d2436a883703e222fc8988c1a81330e6c778804280f73c542c040178086054c0f38e4b1a720f0c538400d802e003403d81128123001405a407b802e295491980170dae51e43a587670a56005c1538f0f00f61704a128ff1213501ee00b805985321b5c3b38a550c060bb4365879d0416002c056403f94aa005c91986d728f200340268a31007d005e026800d14aa005c92c93e700b2173c350803fa4b21d9c0028697007d016652a93e7009a05a43364017801a00ec44391b7009a003452a815303ce016484e80170dba2ba403d80eb0b4a04d4808812a802f005c03dca550dba503c0ba4061880e2bd202cc74b0a5650948db800d0ece013452a80590b9a404a02ccd3903ce054c0218ce51c1a391a026c00d009a12f4466404d94aa3b749c2804d08a6) (q (ReplayFast.packedGroup 6 0x14598873b0ed215442a98b89086603f41908fbc8113010403a850116de326404481db1a1902266398d0d0a5200145988c89231e2b4460b820d07c1021e0a8831d1fd901d60328dc100ca2dbc6864041808201d4041859c805f1be4017408381061eac6088065010d020e3b8800501d20fac3d58aff173e0c8c8c78aa72736083460a850b0fce304a03ac041000a01d428080830111021e3d48c0e8107020c3d58b9e81071b6c3b8800501d20c8c3d58c111a6a304c285820d293a2a9a03ac6df011a1744045869d0fbe22cc9bc844b25a9010603a808307ca021c74e938f0082311a043c08300ea140422d8087007502465168f4a811b022c020c0ab0081022e032892e80eb01d4041c59d0106022c1ff86d900ca1a742c7930126f217da045c0830d1200ea041c083027200ea041c0830f563042041c005010602263d58afe81070dbc1248771000a03a43d58aa7015a198c4c588f7000e08da03ac0750106021e1ff86dd05161c142d28fec810706b401d40758a0201940d6803b0b1e05fa039c7ad014901c6050877680df19ec1ad4059a152328a023c6dd0116481a01fd0a90ed24c0c969851b01be41cc05f825f20e100de96983bc80573ecc90291a8804b2c6c51380791511008e61a8c4918a6162c625400380061eac0118003005601944cd80051296009401d8965006e1124498403780de01cc95c8ff92715009601280051296008c0158065133601c4039836f083225c408b8930804b00144a5802b00ca266c2fc8025123601c403a89a1026a432c49888d7110e229c4c490c10211008e01b8022805700fc001402580e201cc002894b006e01640128e9f12e200ac1b789a0805700ac49880051296000c09a8046805700ac002894b00e600dc03880251d3e25c400a8991010e275c4c44025800a252c012899700ca266c1068931231e260202cc17d00060f0c023c99b00ca00fe3d48996806f000c04783a112c900ae011800302fa00944cb806513360f0c124808f003e082403880731d3e25c41ff836f0ed21e8401b89a0804b1ea40014023800a252a001c02b000a02640128931129601cc037800301fe4e7c4cd8023007e1fec41a839f18ba259201fc02b000a252c037800301fe01c40c6402b804a00ac01f8005125100fe01580250006008c038806f03aa03fc0c387fb106a0e7c8fa892a805700ac002803f0f5a033a01fc00303aa00ac011807100de03fc0c387fb106a0e7c3d691f512d500ae0158003004601c4037807303aa026407f939f030e1fec41a839f23ea01944b6402b800a254401186a711be05644a74003800600ac48a91f5004500ae00180051226246c012890f00de01cc0158ffb14b500ae106892500ca0232012c00300b2020c02c802501120164011802b007e01c40378047132e26342eb852703ae480a023c059004600ac01f807100ea01bc3d689d50a4e07541b2402b80b20014012800300e201d4037804712ae252c48980cf005614940ec8364808f016401280470022021c044c16913bd021e038807500de1ad2023c0590006011a041c08d123501660118005004a1d1c001807100ea01bc04180590b8e43bc30485d5010e22a42d0892112ae25dc6c8884d0ffe0222043c0050106016401187470b8e43bc001807100de20044278087017a36440488912817b01c40378917011343140c5405980460094001807100ea01cc04487fb0ffa1fe441a88d51eaa211405e90c10b42168c01585d50e52149c6c88a07138625d437288b100b21ae44e740bd804600140128003124226444ab89c51b2204144bb922107ca25a41d9882a81130014012800300e201bc05e80891242255c87089c4817b000c038806f1236252c87089888113000c038806f011202460ea818a81130014489891d01320224081891513fa049c2c389171316247a043c94b1b2225c2012c025000a42a49cc402580de0244012826121520094048859700e201bc084808710721ffc87084350021021e1ce90a92442509c1168010804b009401187472152021c052896b07ca024c7734087804a021c19f808300461d1c1f290ef01261eb44b24093a07e16a49814091800642a4023c92300061eb448d40258006009402390a9011b1eb44914047804a011c0468071000a42a4067822d024e37ac047896a811b011c038806f000a42a406792ff0021011e3d68024805700144aa4025800601c4037891b000a252c6c8884d0ffe438421a89888047269c01181450006249c038806f004a22a4400818b039e44cc4e990e102550096038807521821684a0c89d2800701c403a8003004a172c015881d1eaa21144678047025a27ac4bd90c107ce274c3a58065223a27ec8658a028057000c0158947004a01bc039806513f64ae4095402b8056011e85480248057000c04889c1008e01d403789eb0056229443c88d5017a280c4e38299009227ec049808d09ba10e44da848113a502f6001817d1bc60094865834f13f5024e012806f00e602f2048c047000605f46f1802500de01cc0498e9d13f602444f5802b114a23548658a03053202f665f928e8123024c0b78f3f10e62abc25b844e808f000c4bd8003004a04b442688a7028a00ae001807100ea43044e9800d15922772012c003134e008e3d689f4800703d40118025008e000c8fa800500461eb44b593990106) (ReplayFast.packedGroup 6 0x1be4037c7ab0121016e854801d13160ffc02d87a0807b007c02390a9003a01bc01e898b07fe1e84032805b86660074002860d003600cc0ba853d0682016c81f403d811203ac03283c30f5600f205ec3c3050d0226152803a80df02f400f804721520074002806520e6006c262806f0076001c05187ab11ee03a4236888d152d01be7c786f90da2436a023c6dd01124b4c00e90730832019405188f7106622ec124808f215200142d280bf0e3a011c37286ff003e1c841048255086e1e8c83280690baa03543d580e901224a447d98a7b00dd02460b38b02811300741e3803a80bf1b1c01884b9145900f65ab8a5f180d00760088065011200f40088731012200743718edb2992140200ec01101221d743b38769007600f4398801d00be00ec854800515e22cb44038b091626463c5449117277e003c57a40918eba1da401d876500ee00f409a8767002242a45c6801d000a1d3c0488af1165a2cec59894ab100e2c6c2538b13231e2a241e28af52072161c448888b004221e499881268123024401e84a481231d743b4803b007a00743b3805f81222e1402f83e116b902463ae876900760044854876500ee00f409a8767171a00749948831276100f60328010803b0044032875d01d600748c78c3c803b1d743b280eb00ee00448548c730ed22df43b38c71000a2c9c6408615299e20c456384af271500463b4801101861d746f480110ed2015c01d4011803a1cec00880ef0eba02449b240118eba1da40088b8f0eba1da4a4340118eba1d9c01e8c8f00221d9403b8739020e328c63b8057086632a430c812c820f1d7401e8767191e004409583210eca01dc0948615020e4dda01ec03d0eba4bc201ec03d02561d743b2807702521ce40858c7700ae3e4421982091e6a225441d8a5b025a1864615410b807a042c3ae876500ee18542ab812d8a4604ac19081290e9e472a085c75d1bd100f63ae876729450076095875d0eca01dc09487690ece1d3c39c8b8d003a00f46388b850642042c8e586150c32324402b8c9482173164219843918ee324201ec01d0eba1d9c5c681290ed21ce401e8b7d171e2e245b985d716da042c2a1888b1eaa3a4c09c8b94821710cc21c8c77172100f6016875d0eca01dc01e86150c5e042c0958321003a1d9c5c6874f0bae41d4280875d02721eb40b5403d8eba04b401e8c80825b00b43ae8de90eba04ac0858321003a1d9c5c6876500ee04a43a78057025a04c430c8c528263175c7069074825b1b643ae87390eca01dc3a791030866472c30c91fa821704ac00e875d0ece2e343b2807702521d3c39c801118be042c30a86191946015c654410b8642472c219843918ee328a00ec75d0ece2e34095876500ee04a400287690e9e04c409681350286042c0088b8f1946325c00e8ad512be307a0a1cb8d18e22e146448c9106424ca447691cb1062222c45384330a8a03f40828a6d09e20e949c58acc82171d743b28077026204b409a87690216521a09ac6150c3232b2085c12b0eba1d9c5c68321021600b2096c75d02621d9c5c6812b0eca01dc3b487390c5e1b7c9a486af18a600b40968c4b0c320c84085413180ae116c280412d97224d245b6401d971e4eb49e488a31126151400e948c825700143ae92e4805f1a7c01741298ece1d740de412794f2289c536922d146903ee3d480fa8243171c6e29128823f00141ae84ca822f06e40da4113a23e1e8a084d0a31f662d12081c757046503e6443802281eb3d449a88076813f050c142809e8083163c02040eb8f5603a605b84ed01562fec05b80c301d102de114809900ca2fec551800515f603ac60080b717fa18548fa86a7169e237c9c58bf51062533c8548bf681d700145fd80b717fa1a043b88aa315f612bc3318a2511ee028a05bc0051e923004008806517f62bec2578bd5049e00ec07380a311ee198c21d4003800602da074cf511801036e9bc80bf207a1c6c17b87a0819f4d0c6d840ab8db21a7c053d37924a9008e2c7869f00461b6498280a70d16114c50593352701029e03293652232008e34f80570e724f7436c92d1014e1c643b2875d0ed200ec03b876700ca1b943578c530c32008a053c7390db24c14323864525a2015c002940f25660ac40b2406f97760b8451c40138b2a029c30d80a311ee20cc04780ab002601bc1048fb3069203f487e8d42802702ac3458791002502ae053861b00de1eac0558209014623dc419808f00260f9c2ef834880271db412380128157023c05188f7106608247d9814a814f001403292e68147092404787ab0f5202ac00292d3019e036c2c78ae91832028c554800d002203a405382e10412037498e40e98f521eac2c78c1901462aa4006882281b71ea40558249011e1eac60287530efa001c09c8ecc81571eac124808f00ca02f400280d50efa08bc3a98f7923fe301c57e81b101562a9206ac0070df21b4410d83f8817b01942b740ab841a029a050c7530b1a1df2029c74b1e1e014c1ab8554807b01949784003800600f2046c003276d022e6348abb05122ef203ac5ed031d010603283e5238a024c0bf402d808200b403a808982721402016c04100ea1404354804100ea14040448b6f0dba1b6c3c780051662327464c8ad1041a3434294808d22662a1404585ed005a1c7c37f903d01b6217a046cc5b18e62e3408183948117)))) (q (q (ReplayFast.packedGroup 6 0x9243408fb3168d01ee05d807b0b9200fc00283ef026501ee01f800507de0f0c05188f7106622ec124808f003e08248da86370e560d0c4038291004100fe05d802100f60f9c09491b7007e02e203dc62f0051016632e8166809704a401fcf7507fe0dfc79b86bd051500de612807b006e29e4025803f19221eb46f48059236e262c016811f179900fe0258769000a2cec01b8a7901fe30940ea807b0f5a37a402c802d269a149c5e6836f07fe00fc65680d518c5012e0028b3b006e29e461281d500f62e440a98321073e20c441e804b192202f409181011eca32042e3812f08162ad46ff404b800a2cec01b8a7917220e7c41c87ff106e235407f8c2503aa1eb465180591f4246dc2f5802d03121b9437c86ff01b216643588cac806f012c5e680a100fa11141f38085006e054a042c005020e012c5e680a1195a021410c807d088a251464881dd00f613445c8812f136d01f602580f51799012e6f481171bd20ee403e80471a4e37a403e804717222b641dc8c251922003c0258cac808f1da489e92d320e6011c05f407d95b237a40028b3b06460ee40838c2500fa1da489e8ab302864b4c59790730baa4d2c656809703ba2f741228e3f1152103442791ee80fb0ee403d8b9102a605446488767054a2cbc04b81dd00fa3a520a8cc2507e62b641dc80051676003c4388cad107e04c442387390a71012e37c8031062a012c0aa414f8242408208fc0051676320400e80d0820304048eb8587145d041e61287ad00b103d61f28de9215200cc76e81ad005a318c640801d195a149406a81b101d309343cf40d59ef21e8c3d080770baa1b9494640a18da2041c6f4409f841a0d2204cc2c3057e035201ccf51000f001c6064013815a0082003c0210026001c60340138072028c47b883301420264002801315fa00842e7809f04123ecc6508b9c807303a4603800500722bf2074c05b24161dc404c825b023e2f9c00380e9111e06ca003c771000e03d201cc05b007600e4104901f166603a4219917881eb03d40028afc81eb3034a5c8c0d014202642828117023203d43a88aa5173a1a04216400780b604e4003411f81ce1a0412780f481431dc40218a450f523014002806515fa028401480ff16a22e747b880a280fb01f408f406f80fa01ba0a6c07d1615052e03e8224818301f4060414780fa196a0a2c07d0c49050e03e848e81c701f4071413380fa404a098c07d1f1d04b603e87e8825701f491b412980fa2c1a093c07d222d046e03e88ac823301f41a2411780fa4a3a088c07d05b9042e03e944e820f01f474840ef80fa3b9a075c07d03fd037603e874481b3046468d804302a6372a06ac07d0f2902f659d8b91194632441b58a78815b04e41d340a58df21e7a042c07d277d0206199882c806701f4040402980fa001401080a506de0ffc980833305161da47bc87050052007c04280ad0bee074c50e800d068200ca056c07d0b823b9c0a64085a5a60dbc4c580df04a21342014c07d0ed20dbc1ff9301051640f43828f7906661b6c00a8f2d04764e4404290b7088e00a401f85f6805301f419981d3143a00cc1028028814b02f4050c00506c61eac1e18a4b16060e7c1b187ab078602940568c07007620ec4808baf0cfe0282056c36307861eac01d87a9054a3062052c77100f7001403d4091892627da004c655001101f602d807d293d020e0108c7080fb016c3548a2d0f124de2037c3ff26061da4088405b81561402020c08f00f900863b88021008247ec010804100b603ac317803b014623dc45d80e70ee252d49b2803d293a0d3202dc02100af02ac56d404180b60dbc02080570105016e0208057004201bc0208021000a016c969906b0632012c51640838786008456d406f87862b6a02dc01f0412028c47b8833011e1dc4972931d13b64bc2020c0210082030c01d805715b501060108771003a001405188f7108e010496982ad06de0fc402d8ef50106087414192e50f5201ba041c6d10df2218c3f6406fa08a029202dc04106de00bc010803c80971b5438582008083012c05188f71176092401087710f521eac8fd804115b647cc219892d145101063d480a311ee20cc047800500823a7409980b280970084055803da68602b456d4021803a00f403780a311ee012c3d580e911fe224c47a8f5511fa2354969824920e601942e590a9156631fc5ee80bf01aa11b42ea8545008e016c07e80210106209c2cf879102ba06bc06c871d0dca1bfc9488a7b17322a848d88bf08107020c5ec402180420f9c4138c1080974b4c00e90730b9642a400283ed01ba106463f8bdd017e2c7c0d8804b29de0e1c08d406fa0e6172c854803b0df20ab436880890f3e1b2c89b818f03c20ff438e83e71755016e1b7906b091e03643c68116808f42a40aa84b4807b03ac032806f014623dc124805b008e001401e87ab149628243318a18807b01bc01e801d20e64b4c04886db0b9242a4152860b198a481a048c7ab00de028c47b888d215203542368d0e81131b5437c8031063a05c2037c065078600ec02d800521521eac0748b571606292c60882a5020a16148d1405b800a023c1e180651e2900f601e805b00ca0f0c002890c80b700f400f8047003a019402d90a9000a007c10480a311ee019445d8089080645c410e806e8113001400f8065014623dc45d82090f42) (q (ReplayFast.packedGroup 6 0x452023d2d30ed2007c016804701aa149c8cf803a808f007c1a980290b8e0ffc3b4907325a6023c023860906461e740d88fd927360212043c7690a4e03541f88617010e0c8c70a89951ebd021e2e383ff011e18242ea81b101fe516402b88a3106a027a022c005003e185c00580bd1f02028405a80a30b8e01c405d92d30c12467c022809301fe387402c83ff06660b9c06f40718a4e001405a93ad12be212405c888701de024c6fb805880a7002c00a802d003e01340518005016a02847c0853f003a149430b80530f4201c40498117233e02e4969895f017501c600280b5020a387403f805907fe02ea029c00b0dfe40f4181805a809b14fc00e852501aa013402985d501d1014e29286170f82469433f86e52975013629f801d20e618242ea879d0f823f6433f841a802b4bd408893c301a6056c0d390148017002c02d400d8f5a01c2005c0870a520014972810d00ee1854005802d18c240742f889bf003e1b941f8801500e60c8c1c68289019e1b740068a5525e2052c09580f118664c9200ac01f000a4b9408d801506d2047c992400b8a52002c02686db0d52278418e80da809b14a400592f1021a01dc30a8767010e03c407d86391172233c0268139003d013609489952365002e2cb810d00ee14a400292e50ece2ba4043862f009a14ac0568053019e03c409780a50f3e002c00f86e5094e049c8d98e6b1cda19fc46985fd106a22f406280b322ea39a433c8327013a081a097c1390a52175405680f10ece14ac002804d0c5e014c2cb810d00ee18549728ae9010e007c60484a7026604bc3728a2d234a46cc7f6872d11a61e3c43d41338d5239ba097c7670a560014026862f00a6021c7389095021a01dc3298e59162e0c041d1410d95d21bfc516810c825338449c18e92810f14a4104800525ca0834067894d14aa1b74354808706320ae2081c20d0c2a040c3ab855b0646010c1a188310f7642a407c41038eae1854106832325e20074291810311ce236c7c588b911aa212433f8639015e03ec225801e80e701cc06140db8022036a01bc319006d049e5af8121894e03c208fc0fb0b564bc201bc6dd086e1c72009c013006d035600980d48117004c045402580260092031c01300c501860098060820f004c69c4077802601da080c013168103ee009855681f3004c5c640f580261d7a079c0131bc5039e0098b7081cb004c4d140e380262f1206cc0131659030e0098ba8817b004c62b40bb80262dca05cc013157502d60098b1a8147004c62c40a180262fca04bc0131379024e0098a5c810b004c50b408180262c2203ec01315e901ee0098af080e3004c5ae406f80262df2034c013158d01760098ab080b3004c5de405780262a7202ac0131691013e0098a988097004c5284047802628f2020c013159900fe0098a888077004c5364035802628d2014c01314c9007e0098c2b003e3292010c76907fe4c047bc833307ca489c69780ef212e024c0a28174803f00144038029004200d41ff8769003e42a41458081022600ec07780690b4a015412f8e56807700144038029004200d41ff87690226007c037879100b628b47f640358026001440380290042007c53f8b95006a321c29994271072224c3d68ca9215200b496680132152007c0328037087231a40198126806b47ec0098005100e2e540148021215246dc2e3802d192a149c03280ef006e2b7c4af8135130601da014c013008100860098005100e2f4400f8a7f0f5a32a4854802d01fe387200fd1fb00ca004c010801f17a200144038043022e2b7c01b820d1f6620c441e883b0052004c0108005100e045c56f8037041a172c0f0860b192a0f848998c868053004c854802d000a201c5e8832321d6325429388710b362e542ba80768043004c615401fa3f6172c07791fb057a0084009801f005a47ec8328c950a4e2b7c6158005100e00dc7bc8077026a257c0238b94804301948fd401fa152046a009c021007e00ec00f8b1100262b6c01f803b003e00140108049005200d201dc03b00b500a601483ee8077012c01d80050092019400d80210b8e00fc3548a85113a0394118863f1b6a08fc19a84a119c6038c836403b8042016c01d86a9027d012e00980568093463c02d403f807e016a023c3e7009500fe09c803b007e004c3b883531bd100fe07c8020807b1b5c14986fd0d95004e01e8013011e02d401f803a802700f43b880130042011c3a180590492028c47b88bb1066017400f82090c7618dc219872b00f601240388777009e0d0c54892e480f7016412480a311ee22ec009805d003e082431b872b106600141a1816680bb00f436e803d28f2008202cc021008e004c01e803b01e60f0a024ca950091011e0108013008e007c443803c808f0824023803d004205b410480210786092405188f7117618ec21991290786092405188f7117618dc3958833000a03ea023c00501ce00ec05188f7117620cc02c403f829a0f0a009c01300b500f603d803f0c5e0174023803c80bb001401f8249011e0214317803d0f5601f4550866315f100fe01f805c810b00fc47b80a300bb00ec0618451004242a402e8243024101f601f877111a2001401090a9236e1414021802d00721d44293807d15e62a0458291a90c2a201c333814315c101f601f807d15362ab419193aa80fb20cc331820d2716) (ReplayFast.packedGroup 6 0x5482006c003001200443b3873d0e762ebc222800f0122008454a85550f1e1e4c7328719004e1a0a004c0a70efe002419c86d9001e00ac3a1800d002e1c7c81e8015001e001413d801b283e127c2519120802f2ebc00f86db0006003c03b831d0e2628b401785f30a1a144401681211a2500265d7800911c600ac0078149164a000c2228005002e029c3c7879111b20f6400e8863145a02fc38f879d079616d484d8fbb028e019c7a3849e802f1b647c98c3a8013002436c89d8801300640018baf088a0024390871f0db6027481e801503ce038200ac06b00b50026592802b00062ebc222800f063a00bc2fa81470062005412c826f0f0200060218107002e079c00080091c89005600a849e806300640018baf088a0254002802701361b6c27785cd01b500be81e879e8057000c5d784450ed20ffc981828b022609d4060402990be016a010c73b0aa2004200ec1751dae03dc7a080dc801b03ac0a440079ea2001c00f800d003a008439c8863145a41aa010caeb0042482483540218da21be436384c1023a00bc0018021055a00445168fed08210086575829d0da21be4363811d00421e6c2d3810a8043000c05280110b82450200ec00d000e007c37c86d1003a04b4098873915d61b1c010802712921c7483388548043000c1508f39222a215200ec00d000e007c007845b01ae1be43688003175e1c743c38f670086398409d400d800e112400f400b841a3ecc41b883111aa211419180ae800f000c006801d004a0084024800f00ee000c067801300520394015800b0206001a015c013041a1d641918619005600b40188835117a236c37a867901fa08d2018c029041a0a24191881f1092234c95c923f1c1647bc9d090c9018e05841fa8faa80570834191852d0b8221ec42488d31c16136c86440299ed2499a012c00500064b92010c01d00920014001869f25ca008c36c8003001a033c00780770eb20c8c001861905124bc438c86e50f4a0e3435983f111a6236c2928523005a26fc01c401d800601ca006c00d01510056250903a801f1bfca21805b0d221bfc8ff8a2d0a222e0a001c0032152009400a4003803a3d440328013004a007c30b800f215200b40028097016a02e401091b7014600a402c808b0056023c001402b80b20c8c293820d012e185c05d875b275a4f5c1e2881f109220c425482b5257247bca408109018e07140464029a15200b47a8800f004246dc0518527003a02e400280b500ca004c012801f0c2e02844af80bb25a6037c26883bd04be095c7d440219ea20194009800f004a3d448548053017900767a880650026009400f8617001e42a40168005022e193405a8f810142024c01485eb014600ac00e80bd01a201fc02c8021017500ae854802d1ea2193400780650026009429f8044805300dc7a890a90c9a003c05080650026009400f8617005a1e8c8329301003a028c05d85c700e1009637c8025005200c4019815b06263e72014cf5100ca004c0128419016201dc30a814d000a0a9400790a9005a02d405181ad0142024c05d852700b20c849d6815f07e64742012c6f90da242a4012880f005200ac83982ad02620f24365402ba15200aa014c6f90da200a439c805e805341cc0444025803a41cc04486d1003a2eb433f90a9054a3d4407c800f00ca004c00280b50146050c05c80bb041a1d6c19083b11f1601da007c0291ea2007c0328013215200940074029899e00a437c86d1099e42a401a801d014a2b0c10d8074806b1be436884cf2152203c01a80a50f42209409840358da2133c85486f900570cc40a74029a1521b4437c833100521ce400e8aeb0d8e171c8948099234100a685481ad08320664839803c804b0194009800b215200b40158025003a03e401b80d4804b00ac01480650026002c85486ad005a013402386170b8e03bc012402b805205f40328013001642a4356802d009a011c2538617099e001401585c7004a085410c80350082013c02e85270eb6018c5b440358b8e05f4032820d00f22b4c6b9843305a21562015c065002603e404180b700de257c034402980ca004c00590a90d5a00b402680470c2e00ac07c8083016e01bc014895f022e01a2015c0650026002c85486ad005a013402384a70c2e133c2fc8005007e00d40218c6d02a600ac1dc82190232380c09b813d028237247238d11021e06447bd81e100da38b46cb91531d6a36543fb80c90926222434c8eae8057185c005809f0a4e00ac02b804f00ba0c8c3ad80cc8057149c30b820d0056030c4af8054806b012c01d80352776021201fc0f31db90096002803f00720e940718e1d0326009201fc4a70a4e0094061805506421d6ca628b6920ea1b9407e85d51a323402012c32302be3b6445188a911b6213c3a78fb507e20352007c00b00a600b400a8045008e007c25380050c2e26ac03d80d90eb6149c007887d004a01f4030832526e50096005801f005a014c00a8045094e011c00289ab001e171c10c80ef042a00940a980431b2d003e00280d900f6020400a801f022e010c6368153007e003c091807d0432380a023c005005a4b4c0288047233e21f2028c62f02fa01441ff8769011e001400f861701d217540d8809f28b2229446a91a70202021c07a409f81b2038c020820d005501463b48005003e3de406a852101ce05148948d0100a2))) (q (ReplayFast.packedGroup 2 0x2ebc2229089003e008c0028013001e1cf409283690706032c7988f3704fa0e6c97289f9019d003600787050051000600a800d175e00243ae800f00060044011873b005611143c78553002e1c7c13782590001005e3c880030012004439e8baf088a00143cb879906d20f6c0768174802b3f0438c87210e0a) (q (ReplayFast.packedGroup 1 0x47d45d78001000e1da40478003003e02ac0098fdd004a01cc00580ce80033f7402d80090e76000c00887670002003438c878f0aa603f401084330eba) (ReplayFast.packedGroup 0 0x6fe8001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38568 : (runProg 6 (evenMask 217) (s38568,get4 s38568 0) p38568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h36 h64 h69 h79 h84 h96 h104 h108 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z4714,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1594 127),(R Z5615 u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2463,(R Z7244 u108 108),Z2463,Z2463⟩⟩,⟨⟨Z271,Z3690,Z271,Z271⟩,⟨(R u84 Z1022 84),(R Z5195 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1799,Z5777,Z1799,Z1799⟩,⟨Z2668,(R Z7592 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u12 Z453 12),Z3864,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u71 Z1172 71),(R Z5345 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z6783,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 Z2857 120)⟩,⟨⟨Z654,(R (R Z4423 u36 36) u96 96),Z654,Z654⟩,⟨Z1373,Z5474,Z1373,Z1373⟩,⟨Z2241,Z6974,Z2241,Z2241⟩,(R Z3119 u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3531,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),Z4945,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1692 65),(R Z5638 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z7335,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3735,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1070 u69 69),(R Z5236 u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5839,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u84 Z2707 84),Z7675,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z493,Z4091,Z493,Z493⟩,⟨(R u57 Z1239 57),Z5375,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,(R (R u120 (R Z2930 u104 104) 120) u128 128)⟩,⟨⟨Z689,(R Z4455 u96 96),Z689,Z689⟩,⟨Z1398,(R Z5514 u96 96),Z1398,Z1398⟩,⟨(R (R Z2319 u46 46) u61 61),Z7016,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R Z4980 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1738 u36 36),(R Z5673 u36 36),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2602,(R Z7430 u108 108),Z2602,Z2602⟩⟩,⟨⟨Z334,Z3782,Z334,Z334⟩,⟨Z1105,Z5271,Z1105,Z1105⟩,⟨Z1911,Z6110,Z1911,Z1911⟩,⟨Z2758,(R Z7818 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u12 Z555 12),Z4235,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1302,Z5413,Z1302,Z1302⟩,⟨Z2151,Z6905,Z2151,Z2151⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z714 7),Z4547,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5549,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z7089,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3644,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1006 84),Z5016,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1759,Z5738,Z1759,Z1759⟩,⟨Z2647,(R Z7518 u108 108),Z2647,Z2647⟩⟩,⟨⟨(R Z386 u104 104),Z3824,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1135 7),(R Z5314 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,Z6716,Z1957,Z1957⟩,(R u126 Z2816 126)⟩,⟨⟨Z615,Z4307,Z615,Z615⟩,⟨Z1340,(R Z5444 u36 36),Z1340,Z1340⟩,⟨Z2198,Z6934,Z2198,Z2198⟩,(R u121 Z3047 121)⟩,⟨⟨Z799,Z4627,Z799,Z799⟩,⟨(R Z1499 u125 125),(R (R Z5594 u36 36) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2427 u63 63),(R Z7168 u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z4924 u96 96),Z864,Z864⟩,⟨Z1614,(R Z5620 u96 96),Z1614,Z1614⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z7268 u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩⟩,⟨⟨Z288,Z3696,Z288,Z288⟩,⟨Z1032,Z5206,Z1032,Z1032⟩,⟨Z1814,Z5794,Z1814,Z1814⟩,⟨(R u120 Z2693 120),Z7596,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z473,Z3881,Z473,Z473⟩,⟨Z1184,(R Z5350 u96 96),Z1184,Z1184⟩,⟨(R u7 Z1997 7),(R Z6802 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 Z2862 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4431 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1385,Z5486,Z1385,Z1385⟩,⟨Z2248,(R Z6978 u108 108),Z2248,Z2248⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3546,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,(R Z4953 u96 96),Z907,Z907⟩,⟨(R u65 Z1700 65),(R Z5645 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z7341,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3741,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1075 u69 69),(R Z5240 u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1885,Z5848,Z1885,Z1885⟩,⟨(R u120 (R u84 Z2711 84) 120),Z7742,(R u120 (R u84 Z2711 84) 120),(R u120 (R u84 Z2711 84) 120)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4191,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u57 Z1251 57),Z5382,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2099 57),Z6893,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2945 57)⟩,⟨⟨Z693,(R Z4470 u36 36),Z693,Z693⟩,⟨(R u12 Z1406 12),(R Z5519 u96 96),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2325,Z7025,Z2325,Z2325⟩,(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R Z4984 u96 96),Z958,Z958⟩,⟨Z1744,(R Z5685 u36 36),Z1744,Z1744⟩,⟨Z2610,(R Z7449 u108 108),Z2610,Z2610⟩⟩,⟨⟨(R u7 Z338 7),Z3795,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1110,Z5277,Z1110,Z1110⟩,⟨(R Z1921 u69 69),Z6138,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2767 u125 125),(R Z7834 u104 104),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u12 Z560 12),(R Z4262 u96 96),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5429,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6911,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z722 7),Z4567,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1475,Z5568,Z1475,Z1475⟩,⟨(R u126 Z2388 126),Z7131,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3357⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3651,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1010 84),Z5023,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1763,Z5748,Z1763,Z1763⟩,⟨Z2655,(R Z7552 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z415 65),Z3835,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5319,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1971 u104 104),Z6731,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2838⟩,⟨⟨Z625,Z4339,Z625,Z625⟩,⟨Z1349,(R Z5448 u36 36),Z1349,Z1349⟩,⟨Z2214,Z6940,Z2214,Z2214⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4642,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u126 Z1544 126),(R Z5600 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2432,(R Z7198 u108 108),Z2432,Z2432⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),Z4930,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u64 Z1625 64),(R Z5626 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z7303 u108 108),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩⟩,⟨⟨Z292,Z3712,Z292,Z292⟩,⟨Z1051,Z5213,Z1051,Z1051⟩,⟨Z1847,Z5805,Z1847,Z1847⟩,⟨(R u120 Z2698 120),(R Z7639 u108 108),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z485,Z4058,Z485,Z485⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5356 u36 36),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2021 71),Z6842,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u120 Z2905 120)⟩,⟨⟨Z679,(R Z4439 u96 96),Z679,Z679⟩,⟨Z1389,Z5497,Z1389,Z1389⟩,⟨(R u12 Z2255 12),Z6986,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,Z4960,Z915,Z915⟩,⟨Z1706,(R Z5658 u36 36),Z1706,Z1706⟩,⟨Z2563,Z7375,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z317 7),Z3754,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z5245 u96 96),Z1082,Z1082⟩,⟨Z1896,Z5970,Z1896,Z1896⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7750 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4203 u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u121 Z1271 121),Z5395,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),(R Z6897 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2949 121)⟩,⟨⟨Z700,(R Z4498 u36 36),Z700,Z700⟩,⟨(R u84 Z1422 84),(R Z5525 u36 36),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2336,Z7043,Z2336,Z2336⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3609,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z998 84),(R Z4989 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1751,(R Z5700 u36 36),Z1751,Z1751⟩,⟨Z2619,(R Z7475 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z343 7),Z3803,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1123,Z5290,Z1123,Z1123⟩,⟨Z1925,Z6326,Z1925,Z1925⟩,(R u126 (R u120 Z2800 120) 126)⟩,⟨⟨(R u12 Z564 12),Z4271,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1322,(R Z5434 u96 96),Z1322,Z1322⟩,⟨(R Z2183 u108 108),Z6919,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u12 Z759 12),Z4582,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1484,Z5582,Z1484,Z1484⟩,⟨(R u126 Z2394 126),(R Z7148 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3670,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1014 84),Z5036,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1787 u36 36),Z5759,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2659,Z7556,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z424 65),Z3841,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z5325,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1975,Z6746,Z1975,Z1975⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨Z644,(R Z4371 u96 96),Z644,Z644⟩,⟨Z1362,Z5460,Z1362,Z1362⟩,⟨Z2233,Z6951,Z2233,Z2233⟩,Z3071⟩,⟨⟨(R u1 Z817 1),Z4659,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1553,(R Z5604 u96 96),Z1553,Z1553⟩,⟨(R u127 Z2439 127),Z7204,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R Z4939 u96 96),Z897,Z897⟩,⟨(R u1 Z1666 1),(R Z5632 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z7322,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z296 u69 69),Z3718,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1058,Z5220,Z1058,Z1058⟩,⟨(R (R Z1865 u104 104) u108 108),Z5826,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u84 Z2702 84),Z7661,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4070 u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5369,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6885,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R (R u120 (R Z2925 u104 104) 120) u128 128)⟩,⟨⟨Z683,(R Z4446 u96 96),Z683,Z683⟩,⟨Z1393,(R Z5510 u96 96),Z1393,Z1393⟩,⟨Z2310,(R Z6996 u104 104),Z2310,Z2310⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),Z4968,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1729,(R Z5664 u36 36),Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),Z7405,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z3775,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5261,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1900,Z6006,Z1900,Z1900⟩,⟨(R Z2745 u61 61),Z7757,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u12 Z551 12),Z4215,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1279 121),Z5404,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6901,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z704,Z4531,Z704,Z704⟩,⟨Z1447,(R Z5530 u36 36),Z1447,Z1447⟩,⟨(R Z2345 u125 125),(R Z7064 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5000 u36 36),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1755,Z5723,Z1755,Z1755⟩,⟨Z2634,Z7495,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z363 71),Z3809,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1127,Z5301,Z1127,Z1127⟩,⟨(R (R Z1945 u46 46) u54 54),Z6410,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 (R u120 Z2809 120) 126)⟩,⟨⟨(R u12 Z570 12),Z4286,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1336,(R Z5438 u96 96),Z1336,Z1336⟩,⟨(R Z2188 u108 108),Z6926,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u57 Z3033 57)⟩,⟨⟨Z774,Z4607,Z774,Z774⟩,⟨(R Z1495 u125 125),(R (R Z5590 u36 36) u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2405,Z7161,Z2405,Z2405⟩,Z3382⟩⟩,⟨⟨⟨Z267,Z3675,Z267,Z267⟩,⟨(R u84 Z1018 84),Z5045,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1793,Z5770,Z1793,Z1793⟩,⟨Z2663,Z7588,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z431 65),Z3860,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R Z5341 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R Z6760 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R u120 Z2853 120) 127)⟩,⟨⟨(R Z650 u69 69),Z4399,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1366,Z5467,Z1366,Z1366⟩,⟨(R Z2237 u108 108),Z6959,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u64 Z3090 64)⟩,⟨⟨(R u65 Z845 65),Z4679,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1577 u63 63),(R Z5610 u96 96),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,Z7217,Z2454,Z2454⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z4715,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1597 127),(R Z5617 u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u64 Z2471 64),Z7251,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z284,Z3691,Z284,Z284⟩,⟨Z1023,Z5198,Z1023,Z1023⟩,⟨Z1803,Z5779,Z1803,Z1803⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z7593 u108 108),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u12 Z456 12),Z3866,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u71 Z1174 71),(R Z5346 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R Z6789 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 Z2858 120)⟩,⟨⟨Z657,(R Z4426 u96 96),Z657,Z657⟩,⟨Z1375,Z5476,Z1375,Z1375⟩,⟨Z2243,Z6975,Z2243,Z2243⟩,(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3533,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),Z4946,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1694 65),(R Z5639 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z7336,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3737,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1072 u69 69),(R Z5237 u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5841,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u84 Z2708 84),Z7676,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u12 Z503 12),Z4095,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u57 Z1242 57),Z5376,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z6890,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2939 57)⟩,⟨⟨Z690,(R Z4461 u96 96),Z690,Z690⟩,⟨(R u12 Z1400 12),(R Z5515 u96 96),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7020,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R Z4981 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1740,(R Z5674 u36 36),Z1740,Z1740⟩,⟨Z2605,(R Z7440 u108 108),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z335 7),Z3783,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1106,Z5272,Z1106,Z1106⟩,⟨Z1914,Z6126,Z1914,Z1914⟩,⟨Z2761,Z7820,Z2761,Z2761⟩⟩,⟨⟨(R u12 Z556 12),Z4239,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5418 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6906,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z716 7),Z4555,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5552,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z7097,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3645,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1007 84),Z5017,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1760,Z5741,Z1760,Z1760⟩,⟨Z2649,Z7522,Z2649,Z2649⟩⟩,⟨⟨Z387,Z3825,Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z5315 u36 36),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1959,Z6719,Z1959,Z1959⟩,(R u126 Z2818 126)⟩,⟨⟨Z620,(R Z4318 u96 96),Z620,Z620⟩,⟨Z1341,(R Z5445 u36 36),Z1341,Z1341⟩,⟨Z2207,Z6936,Z2207,Z2207⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z4631,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R u126 Z1533 126),(R (R Z5596 u36 36) u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2428,Z7176,Z2428,Z2428⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z871,Z4926,Z871,Z871⟩,⟨(R u64 Z1615 64),(R Z5621 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7282,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨Z289,Z3707,Z289,Z289⟩,⟨Z1044,(R Z5209 u96 96),Z1044,Z1044⟩,⟨Z1815,Z5796,Z1815,Z1815⟩,⟨Z2695,Z7612,Z2695,Z2695⟩⟩,⟨⟨Z476,(R Z3927 u36 36),Z476,Z476⟩,⟨(R Z1203 u20 20),(R Z5352 u36 36),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2016 71),Z6808,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 Z2865 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4434 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1386,Z5488,Z1386,Z1386⟩,⟨(R u12 Z2249 12),Z6979,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨Z35,Z3547,Z35,Z35⟩,⟨Z908,(R Z4954 u36 36),Z908,Z908⟩,⟨(R u65 Z1701 65),(R Z5648 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z7342,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3750,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R Z5241 u96 96),Z1076,Z1076⟩,⟨Z1893,Z5855,Z1893,Z1893⟩,⟨(R u84 Z2712 84),(R Z7743 u104 104),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4195,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u121 Z1265 121),Z5383,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2112 121),Z6894,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2946 57)⟩,⟨⟨Z695,(R Z4474 u36 36),Z695,Z695⟩,⟨Z1407,(R Z5522 u36 36),Z1407,Z1407⟩,⟨Z2326,Z7026,Z2326,Z2326⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R Z4985 u96 96),Z961,Z961⟩,⟨Z1746,(R Z5691 u36 36),Z1746,Z1746⟩,⟨Z2611,Z7451,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z340 7),Z3799,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1112,Z5278,Z1112,Z1112⟩,⟨(R Z1922 u69 69),Z6146,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2769 u125 125),Z7842,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4263 u96 96),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1316,(R (R Z5431 u36 36) u96 96),Z1316,Z1316⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6913 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z723 7),Z4571,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1476,Z5570,Z1476,Z1476⟩,⟨(R u126 Z2390 126),Z7134,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3359⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3661,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1011 84),Z5025,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1764,Z5754,Z1764,Z1764⟩,⟨Z2656,(R Z7553 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z418 65),Z3837,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5320,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1972 u104 104),Z6732,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2846 u56 56) u63 63)⟩,⟨⟨Z631,Z4343,Z631,Z631⟩,⟨Z1352,(R Z5450 u36 36),Z1352,Z1352⟩,⟨Z2226,(R Z6942 u108 108),Z2226,Z2226⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z4643,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R u126 Z1545 126),(R Z5601 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u127 Z2433 127),Z7200,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z888 u20 20),Z4932,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u64 Z1626 64),(R Z5627 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2507,Z7308,Z2507,Z2507⟩⟩,⟨⟨Z293,Z3713,Z293,Z293⟩,⟨Z1053,Z5215,Z1053,Z1053⟩,⟨Z1848,Z5809,Z1848,Z1848⟩,⟨(R u120 (R u84 Z2699 84) 120),Z7645,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,⟨(R u120 Z1212 120),(R Z5361 u36 36),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2022 71),(R Z6844 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u120 Z2908 120)⟩,⟨⟨Z680,(R Z4441 u96 96),Z680,Z680⟩,⟨Z1390,Z5501,Z1390,Z1390⟩,⟨(R u12 Z2258 12),(R Z6988 u108 108),(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z4962,Z917,Z917⟩,⟨Z1712,(R Z5659 u36 36),Z1712,Z1712⟩,⟨Z2576,Z7377,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z319 71),Z3756,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R Z5247 u36 36),Z1088,Z1088⟩,⟨Z1897,Z5986,Z1897,Z1897⟩,⟨(R (R Z2741 u54 54) u61 61),Z7753,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4206 u36 36),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u121 Z1274 121),Z5397,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),Z6898,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2951 121)⟩,⟨⟨Z701,(R Z4506 u36 36),Z701,Z701⟩,⟨(R u84 Z1429 84),(R Z5526 u36 36),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2339,(R Z7049 u108 108),Z2339,Z2339⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3610,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),(R Z4992 u36 36),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1752,(R Z5703 u36 36),Z1752,Z1752⟩,⟨Z2620,(R Z7484 u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z344 7),Z3805,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1124,Z5294,Z1124,Z1124⟩,⟨Z1928,(R Z6330 u104 104),Z1928,Z1928⟩,(R u126 Z2803 126)⟩,⟨⟨(R u12 Z565 12),Z4274,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1326,(R Z5435 u96 96),Z1326,Z1326⟩,⟨(R Z2185 u108 108),Z6920,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u12 Z769 12),Z4583,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1485,(R (R Z5587 u36 36) u96 96),Z1485,Z1485⟩,⟨Z2396,Z7150,Z2396,Z2396⟩,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3671,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1015 84),Z5040,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1788 u36 36),Z5766,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2660,(R Z7562 u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z427 65),Z3854,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R Z5327 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1976 u104 104),Z6749,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4375 u36 36),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1363,Z5462,Z1363,Z1363⟩,⟨Z2234,Z6953,Z2234,Z2234⟩,(R u64 Z3077 64)⟩,⟨⟨(R u1 Z823 1),Z4666,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1554,(R Z5606 u96 96),Z1554,Z1554⟩,⟨(R u127 Z2441 127),Z7205,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,(R Z4940 u36 36),Z899,Z899⟩,⟨(R u1 Z1668 1),(R Z5633 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2535 121),Z7326,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3719,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1060,(R Z5222 u96 96),Z1060,Z1060⟩,⟨(R (R Z1866 u104 104) u108 108),Z5830,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 Z2703 120),(R Z7663 u108 108),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4071 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u120 Z1224 120),Z5371,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2054 u56 56),Z6886,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R u120 Z2926 120) u128 128)⟩,⟨⟨Z685,(R Z4447 u96 96),Z685,Z685⟩,⟨Z1394,(R Z5511 u96 96),Z1394,Z1394⟩,⟨Z2313,(R Z6997 u108 108),Z2313,Z2313⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),Z4970,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1731,(R Z5665 u36 36),Z1731,Z1731⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7407 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z3776,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5266,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1902,(R Z6010 u104 104),Z1902,Z1902⟩,⟨Z2748,(R (R Z7759 u104 104) u108 108),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z552 12),Z4222,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u121 Z1280 121),Z5406,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6902,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z707 7),Z4539,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1461,Z5532,Z1461,Z1461⟩,⟨(R Z2346 u125 125),Z7072,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3633,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1003 84),Z5008,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1756,Z5730,Z1756,Z1756⟩,⟨Z2635,(R Z7507 u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z365 71),Z3818,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1128,Z5303,Z1128,Z1128⟩,⟨(R (R Z1948 u46 46) u54 54),Z6713,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 (R u120 Z2812 120) 126)⟩,⟨⟨(R u12 Z571 12),Z4291,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨Z1337,(R Z5439 u96 96),Z1337,Z1337⟩,⟨Z2189,(R Z6928 u108 108),Z2189,Z2189⟩,(R u57 Z3034 57)⟩,⟨⟨(R u12 Z775 12),Z4614,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1496 u125 125),(R (R Z5591 u36 36) u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2423,(R (R Z7163 u104 104) u108 108),Z2423,Z2423⟩,Z3384⟩⟩,⟨⟨⟨Z268,Z3677,Z268,Z268⟩,⟨(R u84 Z1019 84),Z5047,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1794,Z5772,Z1794,Z1794⟩,⟨Z2664,Z7589,Z2664,Z2664⟩⟩,⟨⟨Z436,Z3861,Z436,Z436⟩,⟨(R u71 Z1167 71),(R Z5342 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z6762,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 Z2854 120)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4415,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1368,Z5469,Z1368,Z1368⟩,⟨(R Z2238 u108 108),Z6961,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3091⟩,⟨⟨(R u65 Z847 65),Z4687,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1578 u63 63),(R Z5611 u96 96),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2459,(R Z7223 u108 108),Z2459,Z2459⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z4921,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5618 u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2472,(R Z7253 u108 108),Z2472,Z2472⟩⟩,⟨⟨Z286,Z3692,Z286,Z286⟩,⟨Z1027,Z5201,Z1027,Z1027⟩,⟨Z1808,Z5781,Z1808,Z1808⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z7594,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨(R u71 Z1175 71),(R Z5347 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),Z6791,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R u120 Z2859 120) 127)⟩,⟨⟨Z663,(R Z4429 u96 96),Z663,Z663⟩,⟨Z1379,Z5479,Z1379,Z1379⟩,⟨Z2245,Z6976,Z2245,Z2245⟩,(R Z3121 u108 108)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),Z4948,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1695 65),(R Z5641 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z7337,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3738,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1073 u69 69),(R Z5238 u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1871,Z5843,Z1871,Z1871⟩,⟨(R u120 Z2709 120),(R Z7683 u108 108),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z519,Z4099,Z519,Z519⟩,⟨(R u57 Z1248 57),Z5378,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),Z6891,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2940 57)⟩,⟨⟨Z691,(R Z4462 u96 96),Z691,Z691⟩,⟨Z1401,(R Z5516 u96 96),Z1401,Z1401⟩,⟨(R Z2321 u61 61),(R Z7022 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),(R Z4982 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1741,(R Z5678 u36 36),Z1741,Z1741⟩,⟨Z2607,Z7446,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z336 7),Z3789,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1107,Z5273,Z1107,Z1107⟩,⟨(R Z1919 u69 69),Z6130,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2764,Z7821,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z557 12),Z4246,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5420,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6907,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z719 7),Z4559,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5557,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z7112,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3647,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1008 84),Z5019,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1761,Z5743,Z1761,Z1761⟩,⟨Z2651,(R Z7527 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z398 1),Z3830,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),Z5317,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1960,Z6725,Z1960,Z1960⟩,Z2825⟩,⟨⟨Z621,(R Z4319 u96 96),Z621,Z621⟩,⟨Z1346,(R Z5446 u36 36),Z1346,Z1346⟩,⟨Z2212,Z6938,Z2212,Z2212⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4634,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u126 Z1535 126),(R Z5598 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2429,Z7192,Z2429,Z2429⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,Z4927,Z882,Z882⟩,⟨(R u64 Z1616 64),(R Z5623 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7288 u108 108),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨Z290,Z3708,Z290,Z290⟩,⟨Z1046,(R Z5210 u36 36),Z1046,Z1046⟩,⟨Z1816,Z5798,Z1816,Z1816⟩,⟨(R u84 Z2696 84),Z7621,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z483,Z3955,Z483,Z483⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5353 u36 36),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2018 71),Z6823,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z2868 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4435 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1387,Z5490,Z1387,Z1387⟩,⟨(R u12 Z2252 12),Z6980,(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,Z4955,Z909,Z909⟩,⟨(R u65 Z1703 65),(R Z5653 u36 36),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,Z7356,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z315 7),Z3752,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z5242 u96 96),Z1077,Z1077⟩,⟨Z1894,Z5858,Z1894,Z1894⟩,⟨Z2719,(R Z7744 u108 108),Z2719,Z2719⟩⟩,⟨⟨(R Z543 u76 76),Z4199,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1268 121),Z5388,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),Z6895,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z696,(R Z4485 u36 36),Z696,Z696⟩,⟨(R u12 Z1410 12),(R Z5523 u36 36),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2332,(R Z7032 u108 108),Z2332,Z2332⟩,(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R Z4986 u96 96),Z969,Z969⟩,⟨Z1749,(R Z5696 u36 36),Z1749,Z1749⟩,⟨Z2612,(R Z7464 u108 108),Z2612,Z2612⟩⟩,⟨⟨(R u7 Z341 7),Z3800,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,Z5283,Z1114,Z1114⟩,⟨(R Z1923 u69 69),(R Z6150 u104 104),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u12 Z562 12),(R Z4266 u36 36),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1317,(R Z5432 u96 96),Z1317,Z1317⟩,⟨Z2171,Z6915,Z2171,Z2171⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z725 7),Z4574,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1478,Z5575,Z1478,Z1478⟩,⟨(R u126 Z2391 126),Z7146,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3372⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3663,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1012 84),Z5027,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1765,Z5755,Z1765,Z1765⟩,⟨Z2657,Z7554,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z421 65),Z3839,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z5321,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1973 u104 104),Z6733,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z2847 u56 56) u63 63)⟩,⟨⟨Z632,Z4347,Z632,Z632⟩,⟨Z1358,(R Z5452 u36 36),Z1358,Z1358⟩,⟨Z2228,Z6944,Z2228,Z2228⟩,(R u121 Z3059 121)⟩,⟨⟨Z811,Z4651,Z811,Z811⟩,⟨(R u126 Z1546 126),(R Z5602 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2435 127),Z7202,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),Z4933,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1659,(R Z5628 u96 96),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z7314,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z294 u69 69),Z3715,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1054,Z5216,Z1054,Z1054⟩,⟨Z1854,Z5812,Z1854,Z1854⟩,⟨Z2700,Z7646,Z2700,Z2700⟩⟩,⟨⟨(R Z487 u76 76),Z4063,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5365,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2023 71),(R Z6879 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u120 Z2911 120)⟩,⟨⟨Z681,(R Z4442 u96 96),Z681,Z681⟩,⟨Z1391,Z5504,Z1391,Z1391⟩,⟨(R u12 Z2261 12),Z6993,(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,Z4964,Z935,Z935⟩,⟨Z1717,(R Z5661 u36 36),Z1717,Z1717⟩,⟨(R (R Z2581 u54 54) u58 58),Z7387,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3757,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5251 u36 36),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1898,Z5994,Z1898,Z1898⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7754 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4207 u36 36),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u121 Z1276 121),Z5399,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z6899,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2952 121)⟩,⟨⟨Z702,(R Z4507 u36 36),Z702,Z702⟩,⟨(R u84 Z1435 84),(R Z5527 u36 36),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2342 u125 125),Z7051,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3611,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1000 84),(R Z4995 u36 36),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1753,Z5713,Z1753,Z1753⟩,⟨Z2623,Z7491,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z361 71),Z3806,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1125,Z5296,Z1125,Z1125⟩,⟨Z1931,Z6362,Z1931,Z1931⟩,(R u126 Z2806 126)⟩,⟨⟨(R u12 Z566 12),Z4275,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1328,(R Z5436 u96 96),Z1328,Z1328⟩,⟨(R Z2186 u108 108),Z6922,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u12 Z770 12),Z4595,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1487,(R (R Z5588 u36 36) u96 96),Z1487,Z1487⟩,⟨Z2401,(R Z7158 u104 104),Z2401,Z2401⟩,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3672,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1016 84),Z5042,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1790 u36 36),Z5768,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2661,Z7568,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z428 65),Z3858,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z5338,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z6753,Z1977,Z1977⟩,(R Z2851 u63 63)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4383,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1364,Z5464,Z1364,Z1364⟩,⟨Z2235,(R Z6955 u108 108),Z2235,Z2235⟩,(R u64 Z3088 64)⟩,⟨⟨(R u65 Z840 65),Z4667,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1564,(R Z5608 u96 96),Z1564,Z1564⟩,⟨(R u127 Z2444 127),Z7206,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),Z4942,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1672 1),(R Z5634 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),Z7332,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3722,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1062,Z5233,Z1062,Z1062⟩,⟨(R Z1867 u104 104),Z5833,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2704 120),(R Z7673 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z491,Z4083,Z491,Z491⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5373,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6887,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨⟨Z686,(R Z4451 u96 96),Z686,Z686⟩,⟨Z1395,(R Z5512 u96 96),Z1395,Z1395⟩,⟨(R (R Z2316 u46 46) u61 61),Z7003,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),Z4977,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1734 u36 36),(R Z5670 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2589,Z7413,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z332 71),Z3778,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,Z5268,Z1103,Z1103⟩,⟨Z1903,Z6030,Z1903,Z1903⟩,⟨Z2749,(R Z7764 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z553 12),Z4226,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1282,Z5408,Z1282,Z1282⟩,⟨Z2131,Z6903,Z2131,Z2131⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z710 7),Z4545,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1464,Z5540,Z1464,Z1464⟩,⟨(R Z2347 u125 125),(R Z7078 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3635,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),Z5010,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1757,Z5734,Z1757,Z1757⟩,⟨Z2642,(R Z7508 u108 108),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z366 71),Z3821,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,Z5305,Z1129,Z1129⟩,⟨(R (R Z1949 u46 46) u54 54),Z6714,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨Z599,Z4299,Z599,Z599⟩,⟨Z1338,(R Z5441 u96 96),Z1338,Z1338⟩,⟨Z2194,Z6931,Z2194,Z2194⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u12 Z777 12),Z4615,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1497 u125 125),(R (R Z5592 u36 36) u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2425 u63 63),(R Z7165 u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3385⟩⟩,⟨⟨⟨Z269,Z3679,Z269,Z269⟩,⟨(R u84 Z1020 84),Z5049,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1796,Z5774,Z1796,Z1796⟩,⟨Z2665,Z7590,Z2665,Z2665⟩⟩,⟨⟨Z440,Z3862,Z440,Z440⟩,⟨(R u71 Z1169 71),(R Z5343 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z6764,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 Z2855 120)⟩,⟨⟨Z652,(R (R Z4421 u36 36) u96 96),Z652,Z652⟩,⟨Z1370,Z5471,Z1370,Z1370⟩,⟨(R Z2239 u108 108),Z6965,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u65 Z849 65),Z4695,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1579 u63 63),(R Z5612 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u64 Z2460 64),Z7227,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,Z4922,Z859,Z859⟩,⟨Z1611,(R Z5619 u96 96),Z1611,Z1611⟩,⟨Z2484,Z7255,Z2484,Z2484⟩⟩,⟨⟨Z287,Z3694,Z287,Z287⟩,⟨Z1030,Z5204,Z1030,Z1030⟩,⟨Z1813,Z5784,Z1813,Z1813⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z7595,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,⟨Z1182,(R Z5348 u96 96),Z1182,Z1182⟩,⟨(R u7 Z1996 7),Z6800,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R u120 Z2860 120) 127)⟩,⟨⟨(R Z673 u30 30),(R Z4430 u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1384,Z5484,Z1384,Z1384⟩,⟨(R u12 Z2246 12),(R Z6977 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),Z4950,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1698 65),(R Z5643 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R Z7339 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3739,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1074 u69 69),(R Z5239 u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1879,Z5845,Z1879,Z1879⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z7728 u108 108),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z535,Z4115,Z535,Z535⟩,⟨(R u57 Z1250 57),Z5380,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2095 57),Z6892,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2941 57)⟩,⟨⟨Z692,(R Z4463 u96 96),Z692,Z692⟩,⟨(R u12 Z1404 12),(R Z5517 u96 96),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2323,(R Z7023 u108 108),Z2323,Z2323⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R Z4983 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1743,(R Z5680 u36 36),Z1743,Z1743⟩,⟨Z2608,Z7447,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z337 7),Z3793,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,Z5275,Z1108,Z1108⟩,⟨(R Z1920 u69 69),Z6134,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2766 u125 125),Z7822,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u12 Z559 12),Z4247,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5426,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2160 u58 58),Z6910,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z720 7),Z4563,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1474,Z5564,Z1474,Z1474⟩,⟨(R u126 Z2386 126),Z7129,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3353⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3649,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1009 84),Z5022,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1762,Z5745,Z1762,Z1762⟩,⟨Z2652,Z7528,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z402 1),Z3833,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1141 7),Z5318,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1969,(R Z6727 u108 108),Z1969,Z1969⟩,Z2837⟩,⟨⟨Z624,Z4331,Z624,Z624⟩,⟨Z1347,(R Z5447 u36 36),Z1347,Z1347⟩,⟨Z2213,Z6939,Z2213,Z2213⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z4635,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨(R u126 Z1536 126),(R Z5599 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2430 127),Z7196,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z883,Z4928,Z883,Z883⟩,⟨Z1623,(R Z5625 u96 96),Z1623,Z1623⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z7295,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩⟩,⟨⟨Z291,Z3710,Z291,Z291⟩,⟨Z1049,Z5212,Z1049,Z1049⟩,⟨Z1817,Z5800,Z1817,Z1817⟩,⟨(R u120 Z2697 120),Z7622,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z484,Z4055,Z484,Z484⟩,⟨(R Z1206 u56 56),(R Z5354 u36 36),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2019 71),(R Z6835 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z2869 127)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4438 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1388,Z5492,Z1388,Z1388⟩,⟨Z2254,Z6981,Z2254,Z2254⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3551,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,Z4956,Z910,Z910⟩,⟨(R u65 Z1704 65),(R Z5655 u36 36),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z7358 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z316 7),Z3753,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R Z5243 u96 96),Z1079,Z1079⟩,⟨Z1895,Z5864,Z1895,Z1895⟩,⟨Z2735,Z7748,Z2735,Z2735⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4202 u96 96),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u121 Z1270 121),Z5393,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),(R Z6896 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z699,(R Z4491 u36 36),Z699,Z699⟩,⟨(R u12 Z1413 12),(R Z5524 u36 36),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2334,Z7038,Z2334,Z2334⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),(R Z4987 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1750,(R Z5698 u36 36),Z1750,Z1750⟩,⟨Z2613,Z7466,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z342 7),Z3801,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1118,Z5288,Z1118,Z1118⟩,⟨Z1924,(R Z6154 u108 108),Z1924,Z1924⟩,(R Z2771 u125 125)⟩,⟨⟨(R u12 Z563 12),(R Z4267 u36 36),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1320,(R Z5433 u96 96),Z1320,Z1320⟩,⟨Z2180,Z6917,Z2180,Z2180⟩,Z3018⟩,⟨⟨Z758,Z4575,Z758,Z758⟩,⟨Z1481,Z5579,Z1481,Z1481⟩,⟨(R u126 Z2393 126),(R Z7147 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3665,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),Z5034,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1782,Z5756,Z1782,Z1782⟩,⟨Z2658,Z7555,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),Z3840,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5322,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1974 u104 104),(R Z6744 u108 108),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2848 u56 56)⟩,⟨⟨Z635,Z4362,Z635,Z635⟩,⟨Z1359,Z5458,Z1359,Z1359⟩,⟨Z2232,Z6947,Z2232,Z2232⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z814 1),Z4655,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1547 u96 96),(R Z5603 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2438,Z7203,Z2438,Z2438⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z4935,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1663 1),(R Z5630 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z7320,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z295 u69 69),Z3716,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1056,Z5218,Z1056,Z1056⟩,⟨Z1860,Z5821,Z1860,Z1860⟩,⟨(R u84 Z2701 84),(R Z7648 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z488 u76 76),Z4067,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1220 84),Z5366,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2052 u36 36),Z6884,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u120 Z2917 120)⟩,⟨⟨Z682,(R Z4443 u96 96),Z682,Z682⟩,⟨Z1392,(R (R Z5509 u36 36) u96 96),Z1392,Z1392⟩,⟨Z2295,Z6995,Z2295,Z2295⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3568,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z4966 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1718,(R Z5663 u36 36),Z1718,Z1718⟩,⟨(R (R Z2582 u54 54) u58 58),Z7399,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3763,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5256 u36 36),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1899,Z6002,Z1899,Z1899⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7755 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z550 12),Z4211,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u121 Z1277 121),Z5401,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z6900,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2953 121)⟩,⟨⟨Z703,Z4514,Z703,Z703⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5528 u36 36),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R Z2344 u125 125),Z7056,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3613,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4998 u36 36),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1754,Z5715,Z1754,Z1754⟩,⟨Z2632,Z7492,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),Z3808,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1126,Z5298,Z1126,Z1126⟩,⟨Z1937,(R Z6386 u108 108),Z1937,Z1937⟩,(R u126 Z2807 126)⟩,⟨⟨(R u12 Z569 12),Z4283,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1331,(R Z5437 u96 96),Z1331,Z1331⟩,⟨Z2187,Z6925,Z2187,Z2187⟩,(R u57 Z3032 57)⟩,⟨⟨(R u12 Z771 12),Z4603,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1490,(R (R Z5589 u36 36) u96 96),Z1490,Z1490⟩,⟨Z2402,(R Z7159 u108 108),Z2402,Z2402⟩,Z3380⟩⟩,⟨⟨⟨Z247,Z3674,Z247,Z247⟩,⟨(R u84 Z1017 84),Z5043,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1791,Z5769,Z1791,Z1791⟩,⟨Z2662,Z7578,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z430 65),Z3859,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R (R Z5340 u36 36) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),Z6754,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 Z2852 120)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4391,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1365,Z5466,Z1365,Z1365⟩,⟨(R Z2236 u108 108),Z6957,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u64 Z3089 64)⟩,⟨⟨(R u65 Z843 65),Z4675,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1574,(R Z5609 u96 96),Z1574,Z1574⟩,⟨(R Z2449 u79 79),(R Z7211 u108 108),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3530,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),Z4943,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1689 65),(R Z5636 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z7333,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3733,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1067,(R (R Z5235 u36 36) u96 96),Z1067,Z1067⟩,⟨(R Z1868 u108 108),Z5838,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z7674 u108 108),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R Z492 u76 76),Z4087,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1235,Z5374,Z1235,Z1235⟩,⟨(R (R Z2056 u36 36) u56 56),Z6888,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨⟨Z687,(R Z4454 u96 96),Z687,Z687⟩,⟨(R u12 Z1397 12),(R Z5513 u96 96),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7010,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),(R (R Z4979 u36 36) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1735 u36 36),(R Z5672 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2596,Z7428,Z2596,Z2596⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3780,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1104,Z5270,Z1104,Z1104⟩,⟨Z1905,Z6054,Z1905,Z1905⟩,⟨Z2757,(R Z7765 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z554 12),Z4227,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1288,Z5410,Z1288,Z1288⟩,⟨Z2136,Z6904,Z2136,Z2136⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z713 7),Z4546,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5544,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z7080,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3642,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1005 84),Z5015,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1758,Z5736,Z1758,Z1758⟩,⟨Z2645,Z7509,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z368 71),Z3823,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z5308,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1955,Z6715,Z1955,Z1955⟩,(R u126 Z2815 126)⟩,⟨⟨Z609,Z4306,Z609,Z609⟩,⟨Z1339,(R Z5443 u36 36),Z1339,Z1339⟩,⟨Z2196,Z6932,Z2196,Z2196⟩,(R u121 Z3046 121)⟩,⟨⟨Z782,Z4623,Z782,Z782⟩,⟨(R Z1498 u125 125),(R (R Z5593 u36 36) u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2426 u63 63),(R Z7167 u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3386⟩⟩,⟨⟨⟨Z270,Z3689,Z270,Z270⟩,⟨(R u84 Z1021 84),Z5052,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1797,Z5775,Z1797,Z1797⟩,⟨Z2666,Z7591,Z2666,Z2666⟩⟩,⟨⟨(R u12 Z452 12),Z3863,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u71 Z1171 71),(R Z5344 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),Z6767,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 (R u120 Z2856 120) 127)⟩,⟨⟨Z653,(R (R Z4422 u36 36) u96 96),Z653,Z653⟩,⟨Z1372,Z5473,Z1372,Z1372⟩,⟨(R Z2240 u108 108),Z6972,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨(R u65 Z851 65),Z4703,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1592 127),(R Z5613 u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u64 Z2462 64),Z7238,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38568 ok38568)
